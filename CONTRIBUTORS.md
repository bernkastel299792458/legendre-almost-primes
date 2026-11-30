# Contributors and how the work was organised

| Contributor | Role |
|---|---|
| bernkastel299792458 (human) | Chose the problem and the almost-prime route; set the goal "all n, not just n ≥ n₀"; set the acceptance criteria for the formalization; made the strategy decisions (effort split, which external input to allow, when to stop and publish). |
| Claude (Anthropic; Claude Code sessions) | Planner and integrator: decomposed the work into tasks, wrote the task briefs, re-ran and cross-checked results, commissioned adversarial reviews, merged the Lean modules, and drafted the documents in this repository. Some research and Lean tasks were also carried out by Claude sub-sessions. |
| GPT-6.2 "Astra" and "Sol" via Codex CLI (OpenAI) | Executing agents: carried out most of the derivations, wrote most certificate scripts and most Lean proofs, and performed most of the adversarial reviews, each in an isolated task directory with a written brief and a written report. |

## Working method

- Every unit of work is a task with a brief (`BRIEF.md`) and a report (`REPORT.md`) in a fixed four-part format:
  conclusion, basis, evidence level, unfinished work and risks. The reports are in `docs/task_reports/` and `reviews/`.
- Evidence levels are kept apart: exploratory floating-point computation, rigorous (ball-arithmetic) certificate,
  written proof, formal (Lean) proof. Failed attempts and withdrawn claims are kept.
- Each construction that lowered the sieve threshold was followed by an independent adversarial review task
  (V1–V10) whose brief was to find errors, not to confirm.
- Lean modules were accepted only after a rebuild in the main project, a scan for `sorry` / `axiom` /
  `native_decide`, and `#print axioms` showing only `propext`, `Classical.choice`, `Quot.sound`.

## What has not happened

The argument has not undergone formal peer review. Listing AI systems here records contribution; it is not a claim
that they can take responsibility for correctness.
