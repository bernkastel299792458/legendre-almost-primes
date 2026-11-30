# Almost primes between consecutive squares

**Claim.** For every integer n ≥ 1, the open interval (n², (n+1)²) contains an integer a with Ω(a) ≤ 2
(at most two prime factors, counted with multiplicity).

This is the P₂ version of Legendre's conjecture, with no exceptional n and no unproved hypothesis
(RH/GRH are not used).

> **Status: a claimed, computer-assisted proof awaiting human verification.**
>
> - **The logical structure of the proof is machine-verified in Lean 4.** The reduction of the theorem to an
>   explicit list of numerical inequalities compiles with no `sorry` and only the three standard axioms:
>   `main_modulo (h : Dusart56) (rest : Remaining) : LegendreAlmostPrime`. Every general lemma of the argument
>   (sieve identities, weights, Fourier estimates, prime estimates, the assembly) is proved in Lean.
> - **Every numerical inequality passes in rigorous ball arithmetic** (Python, python-flint/Arb): 118 of 118 slabs,
>   re-run on the release date.
> - **What is not yet machine-checked:** that each certificate expression really bounds the corresponding
>   sifting sum for every n in its slab (weights, blocks, endpoints and normalisations matching what the program
>   computes). This link is supported by AI review only. It is exactly the content of the 20 unproved fields of
>   `Remaining`. Our attempt to prove them in Lean has so far been stopped by computational cost: the tightest cells
>   need exact rational arithmetic on a scale the kernel cannot currently handle
>   (`docs/FORMALIZATION_OBSTACLE.md`). No logical obstruction has been found, but this layer should not be
>   regarded as settled.
> - The argument and certificates were produced and cross-checked by AI systems under human direction and have
>   **not** undergone formal peer review.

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
| Lean: proof skeleton (reduction of the theorem to numerical inequalities) | **verified**: `main_modulo (h : Dusart56) (rest : Remaining) : LegendreAlmostPrime` compiles; axioms `propext`, `Classical.choice`, `Quot.sound` only; accepted by an independent kernel (74,925 declarations) | `lean/LegendreP2/Assembly/Main.lean`, `docs/AXIOMS_main_modulo.txt` |
| Lean: the numerical inequalities themselves | `Remaining` has 22 fields; 2 are proved in this tree (`Proofs/H27b`), 20 are **not yet replayed in the kernel**. All of them are certified outside Lean in ball arithmetic. The gap is one of kernel computation cost, described in detail | `docs/LEAN_STATUS.md`, `docs/FORMALIZATION_OBSTACLE.md` |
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

**状态**：这是一个**等待人工核验**的计算机辅助证明。

- **证明的逻辑骨架已在 Lean 4 中验证无误。** "定理可归约为一组列明的数值不等式"这件事本身已通过编译：`main_modulo (h : Dusart56) (rest : Remaining) : LegendreAlmostPrime`，无 `sorry`，只依赖三条标准公理，并经独立内核复核。论证中的全部通用引理（筛法恒等式、权、Fourier 估计、素数估计、装配）都已在 Lean 中证明。
- **全部数值不等式在严格的球算术下通过**（Python，python-flint/Arb）：118 个闭段全部通过，并在发布当日重跑。
- **尚未机器检验的一环**："各段证书里的每个表达式确实约束了该段内每个 n 的真实筛和"（权、分块、端点、归一化都与程序计算的对象一致）。这一环目前只有 AI 审阅支撑，它正是 `Remaining` 中 20 个未证字段的内容。我们在 Lean 中证明它们的尝试目前卡在计算成本上：最"紧"的那些格（预算只比理论最优值高 1%–3%）需要大规模精确有理数运算，内核算不动（详见 `docs/FORMALIZATION_OBSTACLE.md`）。没有发现逻辑障碍，但这一环不应视为已解决。
- 论证与证书由 AI 系统在人的指挥下完成并相互审阅，**尚未经过正式的同行评审**。
- 有限段已在 Lean 中证到 n < 2.1×10¹⁴，远超证明所需的 n < 11790。

贡献者：bernkastel299792458（方向与决策）、Claude（规划、整合、复核）、GPT-6.2/Codex（执行）。
