# Almost primes between consecutive squares

**Claim.** For every integer n ≥ 1, the open interval (n², (n+1)²) contains an integer a with Ω(a) ≤ 2
(at most two prime factors, counted with multiplicity).

This is the P₂ version of Legendre's conjecture, with no exceptional n and no unproved hypothesis
(RH/GRH are not used).

> **Status (2026-12-03): a computer-assisted proof, machine-checked in Lean 4 except for five windows.**
>
> - **Lean proves the theorem for every n outside five windows of one stage**, from a single published
>   input (Dusart 2018, Theorem 5.6, taken as an explicit hypothesis):
>   `LegendreP2.Merged.main (h : Dusart56) (gap161to184 …) (gap190to198 …) (gap200to230 …) (gap232to254 …)
>   (gap258to265 …) : LegendreAlmostPrime`. Each remaining hypothesis `Paid a b` says that every window
>   (n², (n+1)²) with a ≤ log(n²) ≤ b contains an almost prime. Writing L = log(n²), everything else —
>   L ≤ 161, [184,190], [198,200], [230,232], [254,258] and L ≥ 265, including the infinite range — is proved.
> - The theorem was built from source (Lean v4.35.0, about 14,500 build jobs); `#print axioms` shows only
>   `propext`, `Classical.choice`, `Quot.sound`, and none of the 938,465 constants in its proof comes from RH or
>   any library outside Mathlib.
> - **Not yet done:** Lean proofs of the five windows (161,184), (190,198), (200,230), (232,254), (258,265), all
>   in stage S8; they are covered only by the informal argument and its ball-arithmetic certificates. An
>   independent second-kernel replay of `Merged.main` (936,763 declarations) has not been completed.
> - **Every numerical inequality of the informal proof passes in rigorous ball arithmetic** (Python,
>   python-flint/Arb): 118 of 118 slabs.
> - The argument, certificates and Lean code were produced and cross-checked by AI systems under human
>   direction and have **not** undergone formal peer review.

First public release: 2026-11-30. Updated: 2026-12-03.

## What is in this repository

| Path | Content |
|---|---|
| `paper/` | The write-up of the proof (LaTeX). |
| `certificates/` | The executable numerical certificates (Python, ball arithmetic via python-flint/Arb) for the four sieve stages, with data, and the logs of a fresh re-run made on the release date. |
| `lean/` | The Lean 4 + Mathlib project `LegendreP2`. Current entry point `LegendreP2/Final/Merged.lean`; the window proofs it uses are under `lean/Work/`. The generated finite-range tables `LegendreP2/Finite2` (about 425 MB) are a separate download, see `lean/README.md`. |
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
| 18.75 ≤ L ≤ 130 | weighted sieve, stage S9, 38 closed slabs | ball-arithmetic certificate, two independent AI reviews | proved |
| 130 ≤ L ≤ 339 | stage S8, 54 slabs | certificate, one AI review | proved except (161,184), (190,198), (200,230), (232,254), (258,265) |
| 339 ≤ L ≤ 468 | stage S7, 17 slabs | certificate, one AI review | proved (the Lean route uses a re-certified row table for L ≥ 339) |
| L ≥ 468 | stage S5, 9 slabs, the last one a ray | certificate, one AI review | proved, including the infinite ray |

The Lean proof establishes the statement on these ranges directly from the prime estimates; for several ranges
it uses its own row tables and numerical bookkeeping rather than replaying the Python certificates one by one.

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
| Lean: main theorem | `Merged.main` compiles from source; axioms `propext`, `Classical.choice`, `Quot.sound` only; hypotheses: `Dusart56` and the five S8 windows | `lean/LegendreP2/Final/Merged.lean`, `docs/LEAN_STATUS.md` §0 |
| Lean: the five S8 windows | **open**: (161,184), (190,198), (200,230), (232,254), (258,265) | `docs/LEAN_STATUS.md` §0 |
| Lean: second-kernel replay of `Merged.main` | **not done** (the earlier reduction `main_modulo` was accepted by an independent kernel, 74,925 declarations) | `docs/LEAN_STATUS.md` |
| Formal peer review | **none yet** | — |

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

**状态（2026-12-03）**：计算机辅助证明；除一个阶段中的五个窗口外，已在 Lean 4 中机器验证。

- **Lean 已对五个窗口以外的全部 n 证明本定理**，唯一的外部输入是 Dusart 2018 定理 5.6（作为显式前提）：
  `LegendreP2.Merged.main (h : Dusart56) (gap161to184 …) … : LegendreAlmostPrime`。记 L = log(n²)，
  已证范围为 L ≤ 161、[184,190]、[198,200]、[230,232]、[254,258] 与 L ≥ 265（含无穷段）。
- 从源码全量编译通过（Lean v4.35.0，约 14,500 个构建任务）；`#print axioms` 只有三条标准公理；证明中的
  938,465 个常量不含任何来自 RH 或 Mathlib 以外库的内容。
- **尚未完成**：S8 的五个窗口 (161,184)、(190,198)、(200,230)、(232,254)、(258,265) 的 Lean 证明，
  它们目前只由非形式论证及其球算术证书覆盖；`Merged.main` 的第二内核复核（936,763 条声明）未完成。
- 非形式证明的全部数值不等式在严格球算术下通过（118 个闭段）。
- 论证、证书与 Lean 代码由 AI 系统在人的指挥下完成并相互核验，**尚未经过正式的同行评审**。

贡献者：bernkastel299792458（方向与决策）、Claude（规划、整合、复核）、GPT-6.2/Codex（执行）。
