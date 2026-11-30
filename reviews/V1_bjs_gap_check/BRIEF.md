先读 `D:\UGit\AI4S\legendre-almost-primes\tasks\COMMON.md` 并遵守。本任务允许联网。

# 任务 V1：核实或推翻"BJS 显式线性筛有缺口"这一指控

## 背景
目标定理：对所有 n ≥ n₀，(n², (n+1)²) 中有 Ω ≤ 2 的整数。证明链的主项来自
Bordignon–Johnston–Starichkova（BJS，arXiv:2207.09452v6，IJNT 21 (2025)）的显式线性筛 Theorem 6，
其维数条件 (4) 由 Johnston–Sorenson–Thomas–Webster（JSTW，arXiv:2601.15564v2）Lemma 3.4 以 Q = {2}、ε = 2.8·10⁻⁴、z ≥ 10⁵ 验证。

审阅任务 R1（`D:\UGit\AI4S\legendre-almost-primes\tasks\R1_review_repair\REPORT.md`，只读，先读它的"错在哪里"一节与 `audit_bjs_constants.md`、`presieve_repair.py`）提出三项指控：
1. **子上端问题。** BJS 的主项证明（(28)、Lemma 11、Proposition 13）在从 T_r(D, z) 剥去最大素数 p 时，下一层是 T_{r−1}(D/p, p)，
   需要以 p 为上端的维数条件，即对**所有** u < v ≤ z 都要 V(u)/V(v) ≤ K·log v/log u。
   而 Theorem 6 的条件 (4) 与 JSTW 的验证只针对固定的外端 z。对实际的奇素数，u = 3、v = 5 时条件不成立（3/2 > 1.00028·log 5/log 3）。
   R1 给出一个七素数的构造：固定外端的条件全部满足（甚至 K = 1），但 Rosser 上筛的 G⁺/V(z) = 3.73248，超过 Theorem 6 在 s = 1 处的主项上界约 3.60。
2. BJS v6 作者 TeX 第 607–615 行：在 s₀ = 2、s = 2.2 处要求 h(1.2) ≤ h(2.2)，即 e⁻² ≤ e⁻²·²，为假。
3. BJS v6 作者 TeX 第 994–1006、1038 行：1/ε = 2000 这一档的尾比 J(499) > 3.9166、J(502) > 3.9075，文中的几何级数求和方案不成立。

规划者已手算核对：七素数例子的 G⁺ = 5/12、比值 3.73248、以及 (3, 5) 处的不等式，数字无误。
但**这是否构成 BJS 论文的错误**取决于论文到底假设了什么、证明到底用了什么，这一点还没有独立核实。
指控已发表论文有错是严重的事；你的任务是**尽力推翻 R1**，推不翻再确认。

## 材料
BJS v6 的 TeX 源与 PDF、JSTW v2、Dudek–Johnston、Campbell 的论文都在 `D:\UGit\AI4S\legendre-almost-primes\tasks\T4_literature_check\lit\`。

## 要回答的
1. **BJS 的精确假设。** Theorem 6、Lemma 11、Proposition 13 各自的假设原文是什么？条件 (4) 里的 z 是固定的筛限，还是"对所有 z"？
   Lemma 11 的归纳在哪一步把 z 换成了 p？换了之后用到的条件是否已被假设覆盖？逐行引用 TeX。
2. **七素数例子反驳的是哪一条陈述。** 它是 Theorem 6 结论的反例吗（注意 Theorem 6 的结论是关于 S 的，而对一个余项为零的序列 S = X·V 自动满足上界）？
   还是只反驳证明中的某个中间不等式（例如 G⁺ ≤ V(z)(F(s) + εC₁e²h(s))）？构造一个具体的序列，判断 Theorem 6 的**结论**是否真的被违反。
3. **BJS 自己和下游论文是怎么用的。** BJS 在证明显式 Chen 定理时取的 Q 是什么？他们是否在所有子上端验证了条件？
   JSTW、Dudek–Johnston（Ω ≤ 4）、Campbell（Ω ≤ 3）是否以 Q = {2} 调用了 Theorem 6？如果指控 1 成立，这些论文的结论是否受影响，受影响的是证明还是结论？
4. **指控 2、3**：逐行核对，是印刷错误、可修的小错，还是会改变 Table 1 的常数（109、110）？
5. **最小修补。** 如果缺口是真的：标准教科书（Friedlander–Iwaniec *Opera de Cribro*、Halberstam–Richert、Nathanson）里维数条件的精确形式是什么？
   对 g(p) = 1/p、奇素数，"所有 u < v"版本的条件在 u ≥ 多大时以 K = 1 + ε 成立？小素数通常怎么处理（预筛、基本引理、把小素数放进 Q）？
   哪种处理对本项目的账本代价最小？

## 验收
- 对三项指控各给出判定：成立 / 不成立 / 部分成立，附 TeX 行号与你自己的独立验算（脚本留在目录里）。
- 一段可以直接引用的、措辞审慎的结论：这是"本项目对原文的理解"，说明确定程度与尚未排除的其他解读。
- 下游论文受影响情况的清单。
