"""Match synchronous Lean #time commands to RowNN source declarations.

The module record contains the profiler's cumulative kernel and import
times and the complete build wall time. Command records give elapsed time
of elaborating that exact declaration. Unlabeled type-checking trace events
remain on the module record. Failed and stale builds supply no timings.
"""
from collections import defaultdict
from decimal import Decimal
import json
import re

from cost_jobs import HERE, read_tsv
from cost_rows import write_tsv


ROOT = HERE.parents[3]
LOGS = ROOT/"logs"
CACHE = ROOT/"lean/.lake/build/lib/lean/LegendreP2/Proofs/H25"
NUM = r"([0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)"
UNIT = r"(ns|us|µs|μs|ms|s)"
MS = {"s":Decimal(1000), "ms":Decimal(1), "us":Decimal(".001"),
      "µs":Decimal(".001"), "μs":Decimal(".001"), "ns":Decimal(".000001")}
ELAPSED = re.compile(r"^(?:info:\s*)?(?:(.*?)([\w.]+)\.lean:(\d+):\d+:\s*)?"
                     r"(?:info:\s*)?time:\s*([0-9]+)ms\s*$")
EVENTS = re.compile(r"^type checking took "+NUM+UNIT+r"\s*$",re.M)
PLACED_EVENT = re.compile(r"^(?:info:\s*)?(?:.*?)([\w.]+)\.lean:(\d+):\d+:\s*"
                          r"(?:info:\s*)?type checking took "+NUM+UNIT+r"\s*$",re.M)
TOTAL = re.compile(r"^\s*(type checking|import) "+NUM+UNIT+r"\s*$",re.M)
DECL = re.compile(r"^(?P<private>private )?theorem (?P<name>\w+)\b")
KINDS = {"trees_checked":"wheel_unsplit_or_subdivisions","wide_checked":"wheel_2310",
         "sieve_checked":"prime_prefix","slabs_checked":"prime_prefix_slabs","count":"index_union"}
STAGES = {
    "trees_checked":{"replay_unsplit","replay_subdivisions"},
    "wide_checked":{"replay_2310"},
    "sieve_checked":{"replay_prefix_wheel","replay_prefix_square"},
    "slabs_checked":{"replay_prefix_slab_wheel","replay_prefix_slab_square"},
}


def milliseconds(value,unit):
    return format((Decimal(value)*MS[unit]).normalize(),"f")


def declarations(source):
    result=[]
    lines=source.splitlines()
    for n,line in enumerate(lines):
        m=DECL.match(line.strip())
        if not m or m["name"] not in KINDS:
            continue
        marked=n>0 and lines[n-1].strip()=="#time"
        result.append((m["name"],n+1,marked))
    return result


def parse_profile(text,module):
    text=re.sub(r"\x1b\[[0-9;]*m","",text)
    before,marker,summary=text.partition("cumulative profiling times:")
    totals={k:milliseconds(n,u) for k,n,u in TOTAL.findall(summary)} if marker else {}
    events=[milliseconds(n,u) for n,u in EVENTS.findall(before)]
    placed=defaultdict(list)
    for target,line,v,unit in PLACED_EVENT.findall(before):
        if target==module:
            placed[int(line)].append(milliseconds(v,unit))
    elapsed=[]
    # A direct Lean invocation emits plain messages. Lake adds source locations.
    for line in text.splitlines():
        m=ELAPSED.match(line.strip())
        if m and (m[2] is None or m[2]==module):
            elapsed.append((int(m[3]) if m[3] else None,int(m[4])))
    return elapsed,totals,events,placed


def aligned_times(commands,elapsed):
    if not commands or len(elapsed)!=len(commands):
        return {}
    if all(n is not None for n,_ in elapsed):
        indexed=dict(elapsed)
        if set(indexed)==set(commands.values()):
            return {key:indexed[line] for key,line in commands.items()}
        return {}
    if all(n is None or n==line for line,(n,_) in zip(commands.values(),elapsed)):
        return {key:value for key,(_,value) in zip(commands,elapsed,strict=True)}
    return {}


def trace_text(module,started,wall):
    path=CACHE/(module+".trace")
    # A later incremental run may have overwritten the trace of an earlier one.
    end=started+int(Decimal(wall)*10**9)+2_000_000
    if not path.is_file() or not started<=path.stat().st_mtime_ns<=end:
        return ""
    doc=json.loads(path.read_text("utf8"))
    return "\n".join(entry["message"] for entry in doc.get("log",[]) if entry["level"]!="trace")


def attempts():
    found=defaultdict(list)
    path=LOGS/"timings.tsv"
    if path.exists():
        for line in path.read_text("utf8").splitlines():
            name,seconds,code,log=line.split("\t")
            if re.fullmatch(r"Row\d+",name):
                found[name].append((seconds,code,log))
    return found


def choose(module,source,commands,runs):
    result=CACHE/(module+".olean")
    if not source.exists():
        return "source_pending",None
    submitted=runs.get(module,[])
    if not submitted:
        return "build_pending",None
    if not result.exists():
        return "no_successful_current_build",None
    mtime=source.stat().st_mtime_ns
    candidates=[]
    for wall,code,name in submitted:
        path=LOGS/name
        started=int(path.stem.rsplit("_",1)[1])
        if code!="0" or not path.is_file() or mtime>min(started,result.stat().st_mtime_ns):
            continue
        content=path.read_text("utf8",errors="replace")
        # One module per direct log. Repeated summaries from multi-target Lake
        # runs cannot be assigned to this row without a module-level delimiter.
        if "Build completed successfully" in content and not re.search(
                rf"\bBuilt LegendreP2\.Proofs\.H25\.{module}\b",content):
            continue
        sources=[("log",content)]
        trace=trace_text(module,started,wall)
        if trace:
            sources.append(("trace",trace))
        times,totals,events,per_kernel={}, {}, [], {}
        origin=[]
        for label,body in sources:
            if body.count("cumulative profiling times:")>1:
                continue
            values,summary,unnamed,placed=parse_profile(body,module)
            attributed=aligned_times(commands,values)
            named={key:placed[line][0] for key,line in commands.items() if len(placed.get(line,[]))==1}
            if ((attributed and not times) or (summary and not totals) or (unnamed and not events)
                    or (named and not per_kernel)):
                origin.append(label)
            times=times or attributed
            totals=totals or summary
            events=events or unnamed
            per_kernel=per_kernel or named
        quality=(bool(times), "type checking" in totals, "import" in totals, len(per_kernel))
        candidates.append((quality,(wall,name,times,totals,events,per_kernel,"+".join(origin) or "log")))
    if not candidates:
        return "no_successful_current_build",None
    data=max(candidates,key=lambda item:item[0])[1]
    if not commands:
        status="profile_only" if data[3] else "wall_only"
    else:
        status="timed" if data[2] else "unmatched_commands"
    return status,data


def input_counts(row,module,src,packets):
    stages=defaultdict(int)
    for packet in packets[row]:
        if packet["module"]==module:
            stages[packet["stage"]]+=int(packet["count"])
    counts={k:sum(stages[s] for s in ss) for k,ss in STAGES.items()}
    count=re.search(r"^theorem count : known\.indices\.card = (\d+) :=",src,re.M)
    if count:
        counts["count"]=int(count[1])
    return counts


def main():
    runs=attempts()
    packets=defaultdict(list)
    for p in read_tsv(HERE/"cost_jobs.tsv"):
        packets[int(p["row1"])].append(p)
    output=[]
    for i in range(38,16,-1):
        module=f"Row{i}"
        file=HERE/(module+".lean")
        src=file.read_text("utf8") if file.exists() else ""
        declared=declarations(src)
        marked={name:line-1 for name,line,yes in declared if yes}
        # With async elaboration a timing record can describe a task launch.
        # Refuse to attribute durations unless the generated source is synchronous.
        if marked and (not re.search(r"^set_option Elab\.async false$",src,re.M)
                       or len(marked)!=len(re.findall(r"^#time\s*$",src,re.M))):
            raise ValueError(f"unrecognized timing instrumentation in {module}")
        status,data=choose(module,file,marked,runs)
        counts=input_counts(i,module,src,packets)
        base=dict(row1=i,lo=packets[i][0]["lo"],hi=packets[i][0]["hi"],module=module,
                  kind="module",declaration="",source_line="",inputs="",command_ms="",
                  type_checking_ms="",import_ms="",module_wall_ms="",unlabeled_kernel_events_ms="",
                  status=status,log="",timing_source="")
        command_times={}
        per_kernel={}
        if data:
            wall,name,command_times,totals,events,per_kernel,origin=data
            base.update(type_checking_ms=totals.get("type checking",""),
                        import_ms=totals.get("import",""),module_wall_ms=milliseconds(wall,"s"),
                        unlabeled_kernel_events_ms=",".join(events),log=name,timing_source=origin)
        output.append(base)
        for name,line,yes in declared:
            output.append(dict(base,kind=KINDS[name],declaration=name,source_line=line,
                               inputs=counts[name],command_ms=command_times.get(name,""),
                               type_checking_ms=per_kernel.get(name,""),import_ms="",module_wall_ms="",
                               unlabeled_kernel_events_ms=""))
    write_tsv("cost_kernel.tsv",output)
    modules=[r for r in output if r["kind"]=="module"]
    print(f"{len(modules)} row modules, {sum(bool(r['module_wall_ms']) for r in modules)} current successes, "
          f"{sum(r['command_ms']!='' for r in output)} declaration times")


if __name__=="__main__":
    main()
