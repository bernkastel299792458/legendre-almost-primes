#!/bin/bash
# usage: run_job.sh <name> <cwd> <command...>
# Runs the command with stdout+stderr captured to <name>.log next to this script,
# and writes <name>.meta with start/end time, wall seconds and exit code.
R="$(cd "$(dirname "$0")" && pwd)"
name="$1"; cwd="$2"; shift 2
cd "$cwd" || exit 99
s=$(date +%s.%N)
echo "start_utc=$(date -u +%Y-%m-%dT%H:%M:%SZ)" > "$R/$name.meta"
echo "cwd=$cwd" >> "$R/$name.meta"
echo "command=$*" >> "$R/$name.meta"
"$@" > "$R/$name.log" 2>&1
rc=$?
e=$(date +%s.%N)
echo "end_utc=$(date -u +%Y-%m-%dT%H:%M:%SZ)" >> "$R/$name.meta"
echo "wall_seconds=$(awk "BEGIN{printf \"%.1f\", $e-$s}")" >> "$R/$name.meta"
echo "exit_code=$rc" >> "$R/$name.meta"
exit $rc
