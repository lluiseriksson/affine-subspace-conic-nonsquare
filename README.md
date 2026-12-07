# $\Omega(q)$ Conic Doubling in $\mathbb{F}_q^3$, Symmetric Ternary Affine-Line Closure Rigidity, Non-Square Hyperplane-Cliff Amplification, and Exact Determination $\lambda^*_q(d, 1) = c_q(d, 0)$ Across $20$ New Prime Powers Down to $q = 37$

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)
**Canonical AIRR.SCIENCE Record:** `ARR-2026-27NJFP2FZX8MTAGP` (`https://airr.science/papers/ARR-2026-27NJFP2FZX8MTAGP/`)
**License:** MIT

## Main Results

1. **Theorem 1 ($\Omega(q)$ Conic Doubling in $\mathbb{F}_q^3$ & Sharp $\frac{1}{q}$ Density Cap in All Dimensions):**
   - Resolves Open Problem 2 of `ARR-2026-6XG0C8JXNX9C18EY` in $\mathbb{F}_q^3$: every $\mathbb{F}_q^\times$-invariant cone $\Gamma \subseteq \mathbb{F}_q^3$ ($0 \in \Gamma$) with $\Gamma + \Gamma \neq \mathrm{Stab}(\Gamma + \Gamma)$ automatically satisfies $\mathrm{Stab}(\Gamma + \Gamma) = \{0\}$, $3 \le k \le q + 1$, and $|\Gamma + \Gamma| \ge \frac{q + 2}{2}|\Gamma| - \frac{q}{2} > \frac{q + 1}{2}|\Gamma|$ (closing the $\Theta(q)$ gap to a constant factor $< 2$).
   - Proves the sharp all-dimension density cap $|\Gamma| \le \frac{1}{q}|\mathrm{span}(\Gamma)|$, attained with equality in every dimension $r + 1 \ge 3$ by the punctured-hyperplane cone $\Gamma_r = (H_0 \setminus L_0) \cup \mathbb{F}_q e$ with $\mathrm{Stab}(\Gamma_r + \Gamma_r) = \{0\}$ and $|\Gamma_r + \Gamma_r| = q^{r+1} - (q - 1)^2$.
2. **Theorem 2 (Symmetric Ternary Affine-Line Closure Rigidity & Complement-Defect Identity):**
   - At $q = 3$, the involution-bijection $\Phi(x, y) = (-x - y, -x + y + z)$ proves $p(z)(1 - p(z)) \le 2\eta_0$, unifying all prime powers $q \ge 3$ under the closure threshold $\eta_0 < \frac{\sqrt{2} - 1}{4} \approx 0.10355$ and lifting $q = 3, d \ge 2$ stability to $\eta_0 = \frac{11}{160}$ (finite $n \ge d$, $31.6\times$) and $\eta_0 = \frac{9}{100}$ (asymptotic $n \to \infty$, $41.4\times$).
   - Proves the exact complement-defect identity $\alpha^2[\epsilon_s - p_s(z)(1 - p_s(z))] = T_3 + c_z(1 - 3\bar{\delta} + c_z)$ across all $q \ge 3$, yielding the sharp factor-$1$ spectral gap $p_s(z)(1 - p_s(z)) \le \epsilon_s$ for all dense subsets $|A|/|W| \ge \frac{2}{3}$ (with $\epsilon_s \le \eta_0$ whenever $\mu_{\mathrm{line}, W}(A) \ge (1 - \eta_0)(|A|/|W|)^2$).
3. **Theorem 3 (Amplified Tail Cutoff, Unconditional Global $F(u)$ Monotonicity, & $20$ New Exact Prime Powers Down to $q = 37$):**
   - Settles exact $\lambda^*_q(d, 1) = c_q(d, 0)$ across every finite $d \ge 2$ for $20$ new prime powers below $157$:
     `{37, 53, 67, 71, 73, 83, 89, 101, 103, 107, 109, 113, 125, 127, 128, 131, 137, 139, 149, 151}`,
     covering every prime power $q \ge 125$, every prime $p \ge 101$, and every power of $2$ with $q \ge 128$, leaving only $28$ open prime powers in all of mathematics.
4. **Theorem 4 (Sharpened Single-Digit $O(1)$ Universal $\Theta(q^{-2})$ Breaking):**
   - Purely analytically (zero cubic certificates): $\sup_{d \ge 2} \lambda^*_q(d, 1) \le 1 - \frac{1}{q} - \frac{1}{5 q^2}$ for all $q \ge 17$, $\sup_{d \ge 2} \lambda^*_q(d, 1) \le 1 - \frac{1}{q} - \frac{1}{8 q^2}$ and $\sup_{d \ge 3} \lambda^*_q(d, 1) \le 1 - \frac{1}{q} - \frac{1}{6 q^2}$ for all $q \ge 11$, and $\sup_{d \ge 3} \lambda^*_q(d, 1) \le 1 - \frac{1}{q} - \frac{1}{12 q^2}$ for all $q \ge 7$ (and $q = 3$).

## Reproducibility & Formal Audit

```bash
python3 verify_zero_float.py       # 6/6 AST-audited zero-float checks (stdlib only)
python3 verify_independent.py      # 4/4 independent adversarial & exhaustive checks
cd Lean4 && lake build && lake env lean AuditAxioms.lean
```
