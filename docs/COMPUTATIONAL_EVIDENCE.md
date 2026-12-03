# Computational evidence: what the certificates check, and the re-run of 2026-11-30

This document covers the *informal* (Python) numerical certificates behind the claim

> for every integer n ≥ 1 the open interval (n², (n+1)²) contains an integer a with Ω(a) ≤ 2.

The final Lean entry points and a separate finite-interval check of their analytic inputs are documented in the [release audit](lean-audit/README.md).

Paths are relative to the repository root. `tasks/...` paths refer to the original working tree and are not all shipped; the reports themselves are shipped as `docs/task_reports/<TASK>.md` and `reviews/<REVIEW>/REPORT.md` (Chinese).

## Summary of the re-run

All four sieve stages and the built-in finite prefix were re-run end to end on 2026-11-30. Every slab passed, every script exited with code 0, and every margin printed today is character-for-character identical to the recorded one.

| Stage | Range of L = log(n²) | Slabs re-run / total | Result | Tightest slab | Margin reproduced (lower bound of the Arb ball) | Wall time today |
|---|---|---:|---|---|---:|---:|
| Finite prefix | 1 ≤ n ≤ 2³² (needed: n ≤ 11789) | all of it (n < 4096, then 20 / 20 dyadic blocks) | PASS | — | — | inside the S9 run |
| S9 | [18.75, 130] | 38 / 38 | PASS | [46, 50] | 0.00701830333416 | 278.0 s |
| S8 | [130, 339] | 54 / 54 | PASS | [226, 228] | 0.00120339317916 | 569.4 s |
| S7 | [339, 468] | 17 / 17 | PASS | [339, 340] | 0.0000600829829966 | 602.6 s |
| S5 | [468, ∞) | 9 / 9 | PASS | [468, 469] | 0.000122431114047 | 22.6 s |

Margins are in each stage's own normalised unit (Section 1); they are not comparable across stages.

Raw logs, exit codes, hashes and the per-slab table are in `certificates/rerun_2026-11-30/` (Section 2).

---

## 1. What each certificate checks

### Common structure

Write `x = n²`, `L = log x`, `h = 2n`, `D = x^τ`. On a closed slab `[L₋, L₊]` each script fixes rational sieve parameters, computes a certified **lower** bound for the positive part of a weighted sieve sum and a certified **upper** bound for the negative part, and asserts that the difference (the "margin") is a ball strictly above zero. The bounds are proved on paper to hold for every real `L` in the slab, and the scripts evaluate them with the worst-case endpoint for each term.

- **Arithmetic.** Slab endpoints, sieve levels and all frozen parameters are exact rationals (`fractions.Fraction`). Real quantities are Arb balls from python-flint with outward rounding; prime-reciprocal prefixes and some Gram sums use integer fixed-point prefixes with an explicit rounding direction for numerator and denominator. S5 runs at 160 bits (`ctx.prec = 160`).
- **Rounding direction.** Positive part down, negative part up. Inside a slab: prime-sum errors, bad-square charges and monotone positive costs are taken at the left endpoint; a positive Gram intercept is frozen at the right endpoint; on the infinite S5 slab the intercept gain is discarded. Oscillating terms of the form `L^k e^{−ΔL}` are controlled by a derivative check (`ΔL₋ ≥ k`). Source: `certificates/S5_greaves_end_to_end/REPORT.md` §2, `reviews/V5_review_greaves/REPORT.md` §2.
- **Floating point** is used only to rank candidate weights during the search. Every selected candidate is re-priced in ball or rational arithmetic before it enters a sign comparison.
- **Units.** S5 and S7 normalise by `h / log D`; S8 and S9 by `(1−δ)h / log D`, where `δ` is the slab's trapezoid-shift parameter.
- **PASS criterion used in this document.** The script exits with code 0 (its own `assert`s include `margin > 0` in Arb's strict sense), *and* the lower end of the printed margin ball is positive.

### Literature inputs trusted by the certificates

Itemised in `docs/EXTERNAL_INPUT.md` §2, which also gives the use sites in the code:

| Label | Statement used | Source |
|---|---|---|
| A | One-sided prime-reciprocal sums: with `u = log t ≥ 7, 11, 23`, `\|Σ_{p<t} 1/p − log log t − M\| ≤ c/u³`, `c = 2.5, 1, 0.21` | Vanlalngaia, *Integers* 17 (2017) A11, Corollaries 1 and 20 |
| B | Mertens product: `e^γ log t · Π_{p<t}(1−1/p)` within `1 ± 1/(2 log² t)` (lower bound for `t ≥ 285`) | Rosser–Schoenfeld, *Illinois J. Math.* 6 (1962), Thm 7 (3.25)–(3.26) |
| C | Local product ratio constant `K = 1.00027` for sieve ends `≥ 463181` (rows using the original tags) | the preprint cited in the project as "JSTW" (arXiv:2601.15564v2), Lemma 3.4, whose proof rests on Dudek–Johnston, *J. Number Theory* 278 (2026), Prop. A.2 |
| D | `π(x) < 1.25506 x / log x` (used as `1.26`) | Rosser–Schoenfeld 1962, Cor. 1 (3.6) |

Vaaler's lemma, used in S5/S7, has a project-internal proof (`docs/task_reports/R4_vaaler_sources.md`). The finite prefix trusts no external input. The computations *inside* these papers were not rebuilt. `docs/EXTERNAL_INPUT.md` records that the literal statement of input C omits a condition (`u ≤ v`), that the constant cannot be used for small sub-endpoints, and how the certificates stay inside the proved range; this is the project's reading and has not been confirmed by the authors.

### 1.1 Finite stage

- **Script.** The `prefix9.py` member embedded in `certificates/S9_below_130/certificate_s9.py`; it runs as the last step of the default S9 command.
- **What it checks.** For every `1 ≤ n ≤ 2³² = 4294967296`, the window contains an integer with Ω ≤ 2. For `n < 4096` it finds a prime in each window by a sieve of Eratosthenes. For 20 dyadic blocks from 4096 to 2³² it sieves two prime tables on the spot and uses the actual adjacent-prime gaps of both tables to prove that each window contains a product `p·q` with `0 < pq − n² ≤ 2n` (proof: `certificates/S9_below_130/PREFIX9_PROOF.md`).
- **Arithmetic.** Exact integers (Python `int` and NumPy 64-bit arrays, with an in-script assertion that products stay below 2⁶²). No rounding.
- **Needed range.** The sieve stages start at `n₀ = ⌈e^{75/8}⌉ = 11790`, so only `n ≤ 11789` is logically required; the overlap up to 2³² is redundancy.
- **Outcome line.** `VERIFIED elementary prime-product prefix 1 <= n <= 4294967296`.
- **Other finite evidence, not re-run today.** (i) `tasks/C1_finite_replay/verify_finite.py` replays prime-chain certificates up to `n ≤ 2⁷²` (inputs: two published computations) and up to `n ≤ 3.2·10²⁴` (additionally trusting the completeness of a public prime-gap survey); the original replay took about two hours. It writes its outputs into its own task directory, which was read-only for this exercise, and it is not on the critical path of the theorem. (ii) The Lean kernel proof of the finite range `n < 214643579785917` (`docs/task_reports/F2b_extend_seam.md`), which is independent of all Python code.

### 1.2 Stage S9, 18.75 ≤ L ≤ 130

- **Script.** `certificates/S9_below_130/certificate_s9.py`, a single file embedding the S8 release sources, weight tables, the S9 code and the rational slab plan (`slabs9.json`). It unpacks into a unique temporary sub-directory of the current directory, runs `s9_replay.py` in an isolated interpreter, and removes the sub-directory.
- **What it checks, per slab.** Endpoint adjacency of the 38 rational slabs and `[lo, hi] ⊂ [75/4, 130]`; domain conditions (sizes of the two sieve ends, the degree-slack inequality `2e^{−L₋/2} < εL₋`, and `Z > 463181` on original-tag slabs); then the positive lower-bound sieve, the per-outer-prime negative charges (Selberg square or fully paid wheel, whichever the frozen plan selected) and the bad-square charge; finally `margin > 0` and `margin >` the 12-digit truncation it prints. It then converts `L₀ = 75/4` to `n₀ = 11790` and runs the finite prefix.
- **Three families.** 16 "small" slabs on `[18.75, 40]` and 15 "finite" slabs on `[40, 105]` enumerate all actual odd primes below the sieve end (exact Euler products, signed Abel identity on fixed-point reciprocal prefixes, L sub-cells of length ≤ 1/32). 7 slabs on `[105, 130]` use the original S8 tags and inputs B, C.
- **Trusted inputs.** A in every slab; B and C on the seven `[105,130]` slabs.
- **Command.** `python -I -B -X utf8 certificate_s9.py` (options: `--slab LO HI`, `--plan`, `--full-ray`).
- **Runtime.** 213.3 s recorded; 278.0 s today with three other certificate jobs running concurrently.
- **Certified margins.**

| Sub-range | Slabs | Tightest slab | Margin > |
|---|---:|---|---:|
| [18.75, 40] | 16 | [18.75, 19] | 0.010499039981 |
| [40, 105] | 15 | [46, 50] | 0.007018303334 |
| [105, 130] | 7 | [125, 130] | 0.027707093153 |

### 1.3 Stage S8, 130 ≤ L ≤ 339

- **Script.** `certificates/S8_close_seam/certificate_s8.py`, a single file whose embedded archive has 93 entries, including 8 finite Selberg-square tables and the frozen plan (`cert_build_plan.json`).
- **What it checks.** 54 closed slabs covering `[130, 339]` (two parameter families overlap on `[200, 203]` / `[200, 204]`). The window is a trapezoid: a window of length `(1−δ)h` is averaged over shifts in `[0, δh]`, so each modulus `d` pays `min(1, d/(4δh))` instead of 1. Per slab the script rebuilds, from rational parameters and integer tables, the positive part (tagged Rosser lower sieve with smooth-support counting), the negative part per outer-prime cell (finite upper-sieve LP on a wheel, Selberg square with first-moment charging, or a Fourier bilinear bound) and block oscillation fees, and asserts a positive margin. It also checks that the union of slabs is the single component `[130, 339]`.
- **Trusted inputs.** A, B, C; the Fourier candidates on the higher slabs reuse the S7 prime-support bounds (`docs/EXTERNAL_INPUT.md` §1).
- **Command.** `python -B -X utf8 certificate_s8.py [--jobs N]` (`--full-ray` additionally re-runs the embedded S7 and S5 certificates).
- **Runtime.** not stated in the stage report; 569.4 s today with `--jobs 8` (other jobs running concurrently).
- **Certified margins.**

| Sub-range | Slabs | Tightest slab | Margin > |
|---|---:|---|---:|
| [130, 203] | 23 | [200, 203] | 0.00162258133069 |
| [200, 210] | 3 | [200, 204] | 0.01002766893391 |
| [210, 236] | 13 | [226, 228] | 0.00120339317916 |
| [236, 265] | 8 | [258, 265] | 0.00323968520126 |
| [265, 339] | 7 | [265, 268] | 0.00574206117674 |

### 1.4 Stage S7, 339 ≤ L ≤ 468

- **Scripts.** `certificates/S7_close_to_130/certificate_s7.py` is a 41-line driver. In one child process it runs `certificate_s5.py` and requires the line `VERIFIED full ray L >= 468`; in a second child process it runs `extension_certificate.py --verify extension_plan.json`, which imports sibling modules of the S7 directory and the S5 certificate as a library.
- **What it checks.** 17 closed slabs on `[339, 468]` in two parameter families (`(τ, a, b) = (0.520, 0.070, 0.185)` up to 365 and `(0.520, 0.085, 0.200)` from 365): adjacency, the seam at 468, and per slab `positive net − cost > 0`, where the cost is the sum over outer-prime cells of the frozen method (finite Fourier Rosser, free-level Rosser, three Selberg layouts, absolute charging, wheel).
- **Trusted inputs.** A, B, C, D and Vaaler's lemma with a fixed integer truncation.
- **Command.** `python -B -X utf8 certificate_s7.py`.
- **Runtime.** not stated in the stage report; 602.6 s today, of which the embedded S5 replay is under a minute (other jobs running concurrently).
- **Certified margins.** Tightest slab `[339, 340]`: positive net `3.029523537721`, cost `3.029463454738`, margin `> 0.0000600829829966`. The first slab of the second family, `[365, 368]`, has margin `> 0.0119925782`. Margins increase to `> 0.0452` on `[440, 468]`.

### 1.5 Stage S5, L ≥ 468

- **Script.** `certificates/S5_greaves_end_to_end/certificate_s5.py`, a single file needing only the standard library and python-flint. The embedded record holds only the slab list and rational parameters; tag records, envelopes, Selberg constants, prime sums and every ledger line are rebuilt at run time.
- **What it checks.** Nine slabs `[468,469], [469,472], [472,479], [479,495], [495,515], [515,565], [565,625], [625,950], [950,∞)`. For each: net main term (root lower sieve, positive marked-prime sieve, joint upper sieve, unpaid two-prime upper sieve, bad squares) minus all sawtooth remainders, in units of `h / log D`. It also evaluates the same ledger on `[467, 468]` and at the single point 467, where it is *negative*; this is a recorded diagnostic showing where this particular certificate stops, and is not part of the cover.
- **Trusted inputs.** A, B, C, D; Vaaler; the project's own bilinear spacing lemmas (`docs/task_reports/S2_bilinear_upgrade.md`, `S3_ledger_engineering.md`).
- **Commands.** `python -I -B -X utf8 certificate_s5.py --rows q_ledger.csv --pairs pair_ledger.csv.gz --positive-rows positive_ledger.csv` (full ray plus three per-cell ledgers) and `... certificate_s5.py --adjacent` (the negative diagnostic only).
- **Runtime.** 22.6 s and 6.3 s today.
- **Certified margins.**

| Slab | Margin > | Slab | Margin > | Slab | Margin > |
|---|---:|---|---:|---|---:|
| [468,469] | 0.00012243111 | [479,495] | 0.00437329842 | [565,625] | 0.02718745036 |
| [469,472] | 0.00052624423 | [495,515] | 0.00957716726 | [625,950] | 0.05780387755 |
| [472,479] | 0.00180773272 | [515,565] | 0.01517388733 | [950,∞) | 0.12588862867 |

### Per-slab table

No per-slab TSV existed in `certificates/` before this re-run. One was generated from today's logs: `certificates/rerun_2026-11-30/slab_results.tsv` (columns: stage, slab endpoints, margin ball printed today, its lower bound, PASS/FAIL, margin ball in the recorded log, identical or not).

---

## 2. Fresh re-run of 2026-11-30

### 2.1 Environment

| Item | Value |
|---|---|
| Date | 2026-11-30 (start 11:12 UTC) |
| Machine | Windows 11 (10.0.26100), AMD64 Family 26 Model 68, 32 logical CPUs |
| Python | 3.13.17 (MSC v.1944, 64-bit) |
| python-flint | 0.9.0 |
| FLINT | 3.6.0 |
| NumPy / SciPy / mpmath | 2.5.5 / 1.18.1 / 1.4.1 (SciPy and mpmath are installed but the certificates do not need them) |

Recorded in `certificates/rerun_2026-11-30/TOOL_VERSIONS.txt`.

### 2.2 How the jobs were run

The certificate scripts were executed in place and unmodified. The working directory of every job was a sub-directory of `certificates/rerun_2026-11-30/`, so that the temporary unpack directories of S8/S9 and the S5 ledgers landed there. The S7 driver sets the working directory of its children to the S7 certificate directory itself; neither child writes files, and `-B` suppresses bytecode. The four jobs ran concurrently, so wall times are upper estimates of stand-alone times.

`certificates/rerun_2026-11-30/run_job.sh` is the wrapper: it captures stdout+stderr to `<job>.log` and writes `<job>.meta` with the command line, UTC start/end, wall seconds and exit code.

| Job | Command (script path abbreviated) | Exit code | Wall time | Log |
|---|---|---:|---:|---|
| S9 + finite prefix | `python -I -B -X utf8 S9_below_130/certificate_s9.py` | 0 | 278.0 s | `S9_certificate.log` |
| S8 | `python -B -X utf8 S8_close_seam/certificate_s8.py --jobs 8` | 0 | 569.4 s | `S8_certificate.log` |
| S7 (also re-runs S5 in a child process) | `python -B -X utf8 S7_close_to_130/certificate_s7.py` | 0 | 602.6 s | `S7_certificate.log` |
| S5 full ray | `python -I -B -X utf8 S5_greaves_end_to_end/certificate_s5.py --rows … --pairs … --positive-rows …` | 0 | 22.6 s | `S5_certificate.log` |
| S5 adjacent diagnostic | `python -I -B -X utf8 S5_greaves_end_to_end/certificate_s5.py --adjacent` | 0 | 6.3 s | `S5_adjacent.log` |

`--jobs 8` for S8 is the only departure from the commands in the stage reports (the default is 4); it changes the number of worker processes, not the computation.

### 2.3 Hashes

`certificates/rerun_2026-11-30/SHA256SUMS.txt` lists the SHA-256 of every script and data file involved. The single-file certificates:

| File | SHA-256 | Matches the hash recorded earlier? |
|---|---|---|
| `S9_below_130/certificate_s9.py` | `75901cc238e8490f896a32cb427a0f467f4e574c59acebb7e86ce687da4469a3` | yes (S9 report §2; V8 report) |
| `S8_close_seam/certificate_s8.py` | `ab99374822be24aa6d96c8cfd6fb2090fe253f52ed22f745a98ee05e4b5dc074` | yes (S8 report §2) |
| `S5_greaves_end_to_end/certificate_s5.py` | `4708896a005d4794610cafb6e7eafe9acadd165e80101137858d2caa5413c91a` | no earlier hash on record |
| `S7_close_to_130/certificate_s7.py` | `70209cb962fcea52058940756aaccdfc84d8c9146fb8bc2f7c1e5d6ab2bd8c7b` | no earlier hash on record |
| `S7_close_to_130/extension_certificate.py` | `2a12e104b22e2b4c185145c82091e8a1bf5c84d27332e95d5c452d7c0670f757` | no earlier hash on record |
| `S7_close_to_130/extension_plan.json` | `751000f3b9684e958b546a198038007d3bd6c9b113188861dde7566f6a2456eb` | no earlier hash on record |

The four certificate scripts in `certificates/` are byte-identical to the originals in the working tree (`tasks/S5…`, `S7…`, `S8…`, `S9…`). For S7 the manifest lists every `.py` and `.json` in the S7 and S5 directories; this is a superset of the modules actually imported.

### 2.4 Results per slab

Source: `certificates/rerun_2026-11-30/slab_results.tsv`, extracted from today's logs. "PASS" means the lower end of the printed margin ball is positive; in addition each script's own assertions passed (exit code 0).

| Stage | Slabs in the cover | PASS | FAIL | Margin ball identical to the recorded log | Tightest slab and margin ball printed today | Final line of the log |
|---|---:|---:|---:|---:|---|---|
| S9 | 38 | 38 | 0 | 38 / 38 | [46, 50]: `[0.00701830333416922 +/- 2.48e-18]` | `VERIFIED all integer n >= 1 using elementary prefix, S9 slabs and the S8 ray` |
| S8 | 54 | 54 | 0 | 54 / 54 | [226, 228]: `[0.0012033931791608432660 +/- 1.13e-23]` | `VERIFIED S8 ray L >= 130 using S7 seam 339 and S5 seam 468` |
| S7 | 17 | 17 | 0 | 17 / 17 | [339, 340]: `[6.0082982996662616e-5 +/- 4.96e-22]` | `VERIFIED complete S7 ray L >= 339 with seam 468` |
| S5 | 9 | 9 | 0 | 9 / 9 | [468, 469]: `[0.000122431114047485688960 +/- 3.34e-25]` | `VERIFIED full ray L >= 468 margin in h/log(D) units [0.00012243111404748568896033 +/- 3.44e-27]` |
| Finite prefix | n < 4096 and 20 blocks to 2³² | all | 0 | all lines identical | — | `VERIFIED elementary prime-product prefix 1 <= n <= 4294967296` |

Total: **118 of 118 slabs PASS, 0 FAIL**; no slab was skipped or sampled.

Two remarks on reading the final lines. The S9 line mentions "the S8 ray", and the S8 line mentions the S7 and S5 seams: in the default mode these scripts check their own slabs and the seam endpoints only, and rely on the other stages' certificates, which were run separately today (S8 and S5 directly, S7 through its driver, which also re-ran S5 in a child process). The S5 script additionally evaluates the slab `[467, 468]`, which is outside the cover; it printed margin `[-0.000480990790699880379007 +/- 1.23e-25]` and, with `--adjacent`, `SINGLETON NEGATIVE 467 [-0.0003841022124140096685259 +/- 2.25e-26]`. These negative values are the expected, recorded diagnostic.

### 2.5 Differences from the recorded runs

No numerical difference of any kind was found. For completeness, every non-numerical difference observed:

| Item | Recorded | Today | Assessment |
|---|---|---|---|
| S9 log (`S9_below_130/certificate_s9.log`) | 182 lines | identical line for line | none |
| S5 log (`certificate_s5.log`) and `failure_467.log` | — | identical line for line | none |
| S5 ledgers `q_ledger.csv`, `positive_ledger.csv` | — | identical content; same SHA-256 (line endings equal) | none |
| S5 ledger `pair_ledger.csv.gz` | SHA-256 `0182451c…` | SHA-256 `35ade344…` | the compressed files differ (gzip header), the decompressed contents are identical |
| S7 log (`certificate_s7.log`) | starts with a UTF-8 byte-order mark | no byte-order mark | otherwise identical line for line (221 lines) |
| S8 log (`cert_s8.log`) | UTF-16, 228 lines, the four constant-header lines appear 12 times | UTF-8, 212 lines, header appears 8 times | each worker process prints the header once, so the count reflects the number of workers; all 78 `slab`, 47 `positive` and 55 `VERIFIED` lines are identical as a set (their order depends on scheduling) |
| S9 wall time | 213.3 s (S9 report) | 278.0 s | four jobs were running concurrently today |

Not re-run today: the auxiliary and exploratory scripts listed in the stage reports (L = 130 gap diagnostics, cost models, obstruction witnesses, LP reference runs), which are not part of the 118-slab cover; the `--full-ray` modes of S8 and S9, which only re-invoke the S7 and S5 certificates that were run directly; and the C1 finite replay (Section 1.1).

---

## 3. Independent checks already performed

All of the following were carried out by AI review agents in separate sessions. "Independent" means a separately written program, as stated by the reviewer; all of them still use python-flint/Arb (or exact integers) underneath. Review logs live in the working tree under `tasks/<REVIEW>/` and are not all shipped; the reports are shipped.

| Review | Object | What was re-run or rebuilt | Conclusion (translated quotation) | Report |
|---|---|---|---|---|
| V5 | S5 (and its main-term input S1) | Full replay of the certificate; the nine slabs recomputed by an independent program that reads only methods, directions and rational cut-offs from the original tables; three exhaustive runs to 10⁷, integer counts in three real windows; the ray re-proved with one discount switched off | "Pass." Tightest slab `[468,469]`, margin `> 0.00012243111404748` at the same fixed-point precision; without the low-frequency endpoint-difference discount the whole ray still closes with minimum margin `> 0.00007075324`. One interval-comparison predicate needs repair (see Section 4); two statements are easy to misuse; "none requires raising the threshold." | `reviews/V5_review_greaves/REPORT.md` |
| V6 | S7 | Replay of all 17 slabs; independent full ledgers for `[339,340]` and `[365,368]` using V5's independent base kernels; applicability-domain checks of the selected parameters on the other 15 slabs; independent prime enumeration for the tag record | "Pass. … `L₀ = 339` holds." Independent margins `> 0.0000600829829966626155` and `> 0.0119925782011190872`. The V5 predicate issue is still in the S5 library; S7 has a strict gate for the six cells that use it. Two wording fixes for the L = 130 exploratory notes. | `reviews/V6_review_S7/REPORT.md` |
| V7 | S8 | Single-file replay from a directory containing only the released file, including `--full-ray` (54 + 17 + 9 slabs); byte comparison of the 93 archive members; independent full lower bounds for `[130,131]`, `[226,228]`, `[325,339]`; complete factorisation of three real windows | "Pass. … `L₀ = 130` holds." Minimum raw margin on `[226,228]`, `> 0.00120339317916`. Found a three-prime-factor instance that would break the parameters if moved to lower heights; "the formal intervals satisfy the endpoint condition that the example violates"; any extension to lower L must re-check `a < D^g`. | `reviews/V7_review_S8/REPORT.md` |
| V8 | S9 | Single-file replay of 38 slabs and the prefix; three slabs recomputed independently (the first by direct summation over every admissible integer); 2,235 distinct windows fully factorised (510,903,321,332 integers) with no counterexample of positive weight and Ω ≥ 3; trial-division prime witnesses for every n ≤ 11789; byte equality of the 93 inherited S8 archive members | "Pass." All 38 slabs hold; tightest `[46,50]`, margin `> 0.007018303334`; `L₀ = 18.75`, `n₀ = 11790`. "One may say that the theorem for all integers n ≥ 1 has a complete computer-assisted proof." 144 of 146 sampled windows with `45 < L ≤ 60` were *not* fully factorised. | `reviews/V8_review_S9/REPORT.md` |
| V9 | S9 (second review) | Replay of all 38 slabs in an isolated directory; independently rebuilt finite prefix to 2³² (segmented sieve); three slabs with independent ledgers; independent C# full factorisation agreeing with V8's integer counts | Minimum margin `> 0.007018303334`; lowest passing endpoint `L₀ = 75/4`, `n₀ = 11790`; with the tails reviewed in V5–V7 "S9 and this prefix give a complete proof for all n ≥ 1" without RH, GRH or the prime-gap survey. "Pass" here combines an audit of the written inequalities with ball arithmetic; the shared arithmetic kernel is listed as a limitation. | `reviews/V9_review_S9_second/REPORT.md` |
| C1 | Finite side (earlier, longer route) | Full replay of 51 prime chains (267,345,655 hops), proof-level primality (`fmpz.is_prime`, FLINT 3.6.0) of every chain node; 984 slices matched to their receipts by endpoints, step counts and hashes; 233 direct witnesses | "Version A accepted": `1 ≤ n ≤ 2⁷²` given two journal computations. "Version B accepted": `n ≤ 3.2·10²⁴` if the published exhaustive prime-gap bounds are accepted; "the main limitation of the evidence is the completeness of the PGS full-range scan." | `docs/task_reports/C1_finite_replay.md` |

Since S9 reaches down to `n₀ = 11790` and carries its own prefix, the theorem as now stated does not depend on C1 or on any external prime-gap table.

---

## 4. What this evidence does and does not establish

**What it establishes.**

- The released scripts, run today on the stated versions of Python, python-flint and FLINT, terminate with exit code 0 and print a strictly positive margin ball for each of the 38 + 54 + 17 + 9 slabs, and the integer prefix check passes up to 2³². The output is deterministic: today's margins equal the recorded ones digit for digit.
- Ball arithmetic is rigorous *given correct code*: if the formula a script evaluates is the right one and Arb/FLINT is correct, the printed sign is a theorem about that formula.
- Several slabs were recomputed by separately written programs, and real windows were factorised exhaustively at low heights, without contradiction (Section 3).

**What it does not establish.**

- **Correctness of the code.** The certificates consist of several thousand lines of Python spread over the stage modules and embedded archives. They were written by AI systems and reviewed by AI systems only. A wrong formula, a wrong endpoint direction or a mis-stated applicability condition would produce the same confident `VERIFIED` line. Re-running the same script, as done today, detects corruption and non-determinism; it does not detect such errors.
- **Correctness of the mathematics the code instantiates.** The lemmas behind each ledger line (pointwise weight inequality, tagged Rosser sieve, joint Selberg square, bilinear and Fourier remainder bounds, the slab-uniformity arguments) are written proofs produced and checked by AI systems. The stage reports themselves classify parts of this chain as "written proof, not independently re-verified".
- **Independence of the reviews.** The reviewers are AI agents working from the authors' reports and code. Their "independent" recomputations cover a minority of slabs (9 of 9 for S5; 2 of 17 for S7; 3 of 54 for S8; 3 of 38 for S9) and share python-flint/Arb with the originals.
- **External papers.** The certificates trust the statements listed in Section 1. Their internal computations were not rebuilt. One of them (input C) rests on a preprint. The project's reading of all cited statements has not been confirmed by their authors.
- **Peer review.** The argument, the code and these documents have not undergone formal peer review.
- **Formal verification.** The Lean development does not yet replay these numerical certificates in the kernel (`docs/FORMALIZATION_OBSTACLE.md`). What Lean has proved independently of Python is listed in `docs/LEAN_STATUS.md`.
- **Optimality or necessity.** A negative margin (such as the recorded one on `[467,468]` for the S5 weights) only shows where one sufficient certificate stops.

**Known defects, recorded by the reviews and still present in the released code.**

- `certificate_s5.py` line 751 rejects a branch with `if logmin <= 23 …`. For an Arb ball straddling 23 neither `<= 23` nor `> 23` is provable, so this generic predicate could admit an out-of-domain value; the fix proposed by V5/V6/V7 is `if not (logmin > 23)`. The reviewers report that the frozen witnesses are not affected (the relevant quantity exceeds 24.34 on the nine S5 slabs and 150.52 on the six S7 cells that use this branch, and V8 re-ran the seven original-tag S9 slabs with the function patched to raise, obtaining identical summaries). The line has **not** been changed in this release, so that the hashes and logs remain those that were reviewed.
- V7 notes that the S8 entry point compares the covered component with the plan rather than asserting the literal target `[(130, 339)]`; the 54 slabs do reach 130.
- V8 reports that six large window-factorisation jobs of its own experiment crashed under memory pressure and were recomputed by other code paths; this concerns the review's experiments, not the certificate.

**Bottom line.** The numerical layer is reproducible and internally consistent. Whether it proves the theorem depends on code and lemmas that have so far been examined only by AI systems.
