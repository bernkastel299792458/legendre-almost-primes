# Independent reconstruction of the prime reciprocal estimates

The computation and deduction below recover the inequalities used as the external inputs of the two Lean theorems. The deduction assumes a published bound on Chebyshev's function. The Arb computations and this deduction were performed outside the Lean kernel. The [entry-point audit](README.md) gives the separate status of the Lean proofs and their source builds.

## Real finite intervals

Put $M=\gamma+\sum_p(\log(1-1/p)+1/p)$ and $H(x)=\sum_{p\le x}1/p$. For a given coefficient $c$, set $B_\pm(x)=\log\log x+M\pm c/\log^3 x$. The finite computation establishes $B_-(x)\le H(x)\le B_+(x)$ on the real interval. [Program](finite.py) · [Full output for all three choices of $c$](logs/finite.txt)

1. A segmented Eratosthenes sieve covers the integers from 2 to 767,135,587. For each prime $p$ the program accumulates $\lfloor 2^{60}/p\rfloor$. With $k$ terms and integer total $S$, the reciprocal sum lies in $[S/2^{60},(S+k)/2^{60}]$. The code checks for overflow in the unsigned block prefix sums. Totals across blocks use Python integers.
2. Möbius inversion of the Euler product gives $M=\gamma+\sum_{k\ge2}\mu(k)\log\zeta(k)/k$. The code sums through 64. For $k\ge2$, $\log\zeta(k)\le\zeta(k)-1\le 2^{-k}+\int_2^\infty t^{-k}\,dt\le3\cdot 2^{-k}$. The entire omitted tail has absolute value at most $3\cdot2^{-64}$. The resulting 160-bit Arb enclosure is $0.261497212847642784\pm4.08\cdot 10^{-19}$.
3. Both comparison functions increase on these intervals because $\log^3 x>3c$. On a half-open interval whose endpoints are a block boundary, a threshold or a prime, the code compares a lower bound for the first possible $H$ to an upper bound for $B_-$ at the right endpoint. It compares an upper bound for the last possible $H$ to a lower bound for $B_+$ at the left endpoint. Where either test fails, the code subdivides at a prime and repeats. The use of half-open intervals, an inclusive sieve and the terminal boundary one above the last integer also cover prime endpoints with the convention $p\le x$.

## Infinite tail

Write $R(t)=\theta(t)-t$ and $E(x)=H(x)-\log\log x-M$. Applying partial summation with weight $1/(t\log t)$, then using the Mertens limit at infinity, gives

$$E(x)=\frac{R(x)}{x\log x}-\int_x^\infty R(t)\frac{1+\log t}{t^2\log^2t}\,dt.$$

Broadbent, Kadiri, Lumley, Ng and Wilk give $|R(t)|\le t/(2\log^3t)$ for $t\ge 767{,}135{,}587$. That threshold is the shared endpoint of the analytic and finite checks. Substitution, with $L=\log x>20$, gives

$$|E(x)|L^3\le\frac{1}{6}+\frac{5}{8L}<\frac{19}{96}<\frac{1}{5}.$$

This upper bound suffices for all three coefficients checked by the program. The Vanlalngaia theorem in Lean uses the original restriction on the fourth display, $x\notin[10^8,\exp(22)]$. The reconstruction also verifies that inequality throughout the excluded interval. [Published Chebyshev bound](https://doi.org/10.1090/mcom/3643) · [Corollary 11.2, equation (3.39)](https://arxiv.org/pdf/2002.11068#page=16)

## Source history

Dusart's original statement is Theorem 5.6 on page 243. Bayless, Kinlaw and Lichtman identify a problem with the earlier proof in the footnote to their Lemma 8.2, equation (40), and explain that the corrected Chebyshev bounds recover the estimate. The reconstruction above uses that replacement. [Dusart](https://doi.org/10.1007/s11139-016-9839-4) · [Bayless, Kinlaw and Lichtman, Lemma 8.2 and footnote 2](https://arxiv.org/pdf/2103.09866#page=18)

Vanlalngaia's Corollary 20 appears on page 15. Its third display uses $0.820$ for $x\ge50{,}000$. Its fourth uses $0.210$ for $x\ge2{,}000{,}000$ outside the stated exceptional interval. Broadbent and coauthors later identified a sign error in an explicit formula inherited from Ramaré and Saouter. Once the sign is corrected, the absolute contribution of the constant and elementary logarithm is at most $\log(2\pi)+\tfrac12\log(4/3)<\log(2\pi e)$ for $t\ge2$, within the bound used on page 11. The partial-summation deduction above avoids that formula. [Vanlalngaia, pages 10–11](https://math.colgate.edu/~integers/r11/r11.pdf#page=10) · [Corollary 20](https://math.colgate.edu/~integers/r11/r11.pdf#page=15) · [Broadbent et al., Lemma 20 and equation (81), preprint](https://arxiv.org/html/2608.01498v1#S2.SS1)
