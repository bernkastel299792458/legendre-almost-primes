# Almost primes between consecutive squares

**Claim.** For every integer n ≥ 1, the open interval (n², (n+1)²) contains an integer a with Ω(a) ≤ 2
(at most two prime factors, counted with multiplicity).

This is the P₂ version of Legendre's conjecture, with no exceptional n and no unproved hypothesis
(RH/GRH are not used).

> **Status: a claimed, computer-assisted proof awaiting human verification.**
> The argument and its numerical certificates were produced and cross-checked by AI systems under human
> direction. It has **not** been reviewed by human experts, and the Lean formalization is **not** complete.
> Please read the status table below before citing anything here.

First public release: 2026-11-30.

## What is in this repository

| Path | Content |
|---|---|
| `paper/` | The write-up of the proof (LaTeX). |
| `certificates/` | The executable numerical certificates (Python, ball arithmetic via python-flint/Arb) for the four sieve stages, with data, and the logs of a fresh re-run made on the release date. |
| `lean/` | The Lean 4 + Mathlib project `LegendreP2`: all general lemmas, the finite range, and the assembled main theorem modulo an explicit list of numerical fields. |
| `docs/LEAN_STATUS.md` | Exactly what is and is not formalized; axiom audit. |
| `docs/COMPUTATIONAL_EVIDENCE.md` | What each certificate checks, how to re-run it, and the outcome of the re-run. |
| `docs/FORMALIZATION_OBSTACLE.md` | Why the remaining numerical cells are hard to replay inside the Lean kernel, with figures. |
| `docs/EXTERNAL_INPUT.md` | The prime-sum inputs, and the single external input used by the Lean development. |
| `docs/FORMAL_PROOF_PLAN.md`, `docs/SKELETON_INDEX.md` | The formalization-oriented restatement of the proof and the index of skeleton lemmas (Chinese). |
| `docs/task_reports/`, `reviews/` | The working reports of every task and of the adversarial reviews (mostly Chinese). They are the primary record, including dead ends and withdrawn claims. Local paths inside them refer to the original working tree. |

## Structure of the proof

Write L = log(n²).

| Range | Method | Informal certificate | In Lean |
|---|---|---|---|
| n < 11790 (L < 18.75) | prime witness in each window | finite computation | proved (and far beyond: every n < 214 643 579 785 917, i.e. L < 66) |
| 18.75 ≤ L ≤ 130 | weighted sieve, stage S9, 38 closed slabs | ball-arithmetic certificate, two independent AI reviews | positive columns proved for 40 ≤ L ≤ 105; negative cells partly |
| 130 ≤ L ≤ 339 | stage S8, 54 slabs | certificate, one AI review | general lemmas proved; numerical cells open |
| 339 ≤ L ≤ 468 | stage S7, 17 slabs | certificate, one AI review | tightest row's positive column proved; rest open |
| L ≥ 468 | stage S5, 9 slabs, the last one a ray | certificate, one AI review | positive columns proved, including the infinite ray; negative cells open |

The sieve is a Greaves-type weighted sieve with a tagged Rosser linear sieve, a joint Selberg Λ² square,
and bilinear sawtooth remainder sums bounded through Vaaler's lemma, truncated Poisson summation and
van der Corput estimates. On each slab the inequality "positive part − negative part > 0" is certified
in ball arithmetic at the slab's endpoints together with monotonicity inside the slab.

## Status of each layer

| Layer | State | Evidence |
|---|---|---|
| Mathematical argument | written; reviewed by AI only | `paper/`, `reviews/` |
| Numerical certificates (Python/Arb) | all slabs pass; re-run on the release date | `docs/COMPUTATIONAL_EVIDENCE.md` |
| Lean: statement | uses only Mathlib definitions (`ArithmeticFunction.cardFactors`) | `lean/LegendreP2/Statement.lean` |
| Lean: general lemmas (sieve identities, weights, Fourier estimates, prime estimates, assembly) | proved, no `sorry`, standard axioms only | `docs/LEAN_STATUS.md` |
| Lean: main theorem | `main_modulo (h : Dusart56) (rest : Remaining) : LegendreAlmostPrime` compiles; `Remaining` lists 22 numerical-certificate fields not yet proved in Lean | `lean/LegendreP2/Assembly/Main.lean` |
| Lean: remaining numerical cells | **open**; this is a computational obstacle, described in detail | `docs/FORMALIZATION_OBSTACLE.md` |
| Human expert review | **none yet** | — |

### Known caveats

- **The Lean development is conditional on one published statement**, Dusart, *Ramanujan J.* 45 (2018), Theorem 5.6
  (an explicit bound for Σ_{p ≤ x} 1/p), taken as an explicit hypothesis, not as an axiom. A later paper
  (Broadbent–Kadiri–Lumley–Ng–Wilk, *Math. Comp.* 90 (2021)) points out an error in the proof chain of Dusart's paper
  and gives an independent proof of the θ-bounds from which the statement follows; see `docs/EXTERNAL_INPUT.md`.
  The informal proof uses further explicit prime estimates from the literature, listed in the paper.
- All reviews so far are by AI systems. Heavy computations inside the cited external papers were not rebuilt.
- One auxiliary statement in a cited preprint appears, on our reading, not to hold as literally stated; our argument
  avoids it. This is our reading only and has not been confirmed by its authors (`docs/task_reports/V1_bjs_gap_check.md`).
- Earlier, weaker versions of the result (thresholds e^10000, e^645, …) and several abandoned routes are kept in the task
  reports for the record.

## Reproducing

- Certificates: see `docs/COMPUTATIONAL_EVIDENCE.md` (Python 3.13, python-flint 0.9.0).
- Lean: see `lean/README.md` (Lean v4.35.0, Mathlib at the revision pinned in `lean/lake-manifest.json`).

## Contributors

- **bernkastel299792458** — project direction, problem selection, strategy decisions, acceptance criteria.
- **Claude** (Anthropic) — planning, task design, integration, independent re-runs and review, drafting.
- **GPT-6.2 via Codex** (OpenAI) — executing agent for most derivations, certificate code and Lean proofs.

AI systems are listed for transparency about who did what; responsibility for the release rests with the human contributor.
See `CONTRIBUTORS.md` for how the work was organised.

## Related

- [legendre-kth-powers](https://github.com/bernkastel299792458/legendre-kth-powers) — the sister project on primes between consecutive k-th powers.

## Licence

Code (Lean and Python): Apache-2.0. Text and data: CC BY 4.0. See `LICENSE`.

---

## 中文摘要

**命题**：对每个整数 n ≥ 1，开区间 (n², (n+1)²) 中存在整数 a，Ω(a) ≤ 2（素因子按重数计）。不使用 RH/GRH。

**状态**：这是一个**等待人工核验**的计算机辅助证明。论证与数值证书由 AI 系统在人的指挥下完成并相互审阅，尚无人类专家审阅；Lean 形式化**尚未完成**。

- 非形式证明：有限计算（n < 11790）加四段显式加权筛（S9、S8、S7、S5，共 118 个闭段），每段用球算术认证，全部通过，并在发布当日重跑。
- Lean：陈述只用 Mathlib 定义；通用引理全部证完；有限段已证到 n < 2.1×10¹⁴；主定理已装配为 `main_modulo`，还差 22 个数值证书字段。
- 卡点：一部分"紧"的数值格（预算只比理论最优值高 1%–3%）在 Lean 内核里重算代价过高。详见 `docs/FORMALIZATION_OBSTACLE.md`。

贡献者：bernkastel299792458（方向与决策）、Claude（规划、整合、复核）、GPT-6.2/Codex（执行）。
