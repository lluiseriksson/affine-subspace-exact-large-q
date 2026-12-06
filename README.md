# Exact Affine Subspace Statistics $\lambda^*_q(d, 1) = c_q(d, 0)$ over Large Finite Fields $\mathbb{F}_q^n$, Local Subspace Stability, and Optimal $\Theta(q^{-2})$ Breaking of the $1 - 1/q$ Coprime Barrier

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**AIRR.SCIENCE Identifier:** `ARR-2026-12NAJK3WHW9HJVBS`  
**Live Paper:** `https://airr.science/papers/ARR-2026-12NAJK3WHW9HJVBS/`

## Overview

This repository contains the manuscript (`paper.tex`, `paper.pdf`), Computer Modern figure generator (`generate_figures.py`), zero-dependency constructive Lean 4.31.0 formalization (`Lean4/`), and dual AST-audited zero-float stdlib Python verifiers (`verify_zero_float.py`, `verify_independent.py`) for:

> **Lluis Eriksson**, *Exact Affine Subspace Statistics $\lambda^*_q(d, 1) = c_q(d, 0)$ over Large Finite Fields $\mathbb{F}_q^n$, Local Subspace Stability, and Optimal $\Theta(q^{-2})$ Breaking of the $1 - 1/q$ Coprime Barrier* (2026).

### Main Results

1. **Theorem 1 (Universal $\Omega(q^{-3/2})$ Non-Line Hyperplane Cliff for All $q \ge 3$ and All $d \ge 2$):**
   Every subset $B \subseteq \mathbb{F}_q^{d+1}$ that is **not** a single affine line (of size $q$) satisfies $\frac{M_1(B; \mathbb{F}_q^{d+1})}{q\theta_d} \le 1 - \frac{1}{q} - \frac{1}{6 q\sqrt{q}}$ for all $q \ge 3, d \ge 2$, tightening to the exact Baer-barrier scale $\frac{q - 1}{q(q + 1)(\sqrt{q} + 1)}$ for all $q \ge 25, d \ge 2$ ($> \frac{3}{4 q\sqrt{q}}$ for $q \ge 25$, $> \frac{9}{10 q\sqrt{q}}$ for $q \ge 256$).
2. **Theorem 2 (Exact Local Optimality & Quantitative $L^1$ Stability of Codimension-$d$ Affine Subspaces for All $q \ge 3$ and All $d \ge 1$):**
   For every codimension-$d$ affine subspace $C^* \subset \mathbb{F}_q^n$ and every $A \subseteq \mathbb{F}_q^n$ with normalized symmetric difference $\Delta_1 := \frac{|A \triangle C^*|}{|C^*|}$,
   $$\lambda^*_q(n, d, 1, A) \le c_q(d, 0) - \bigl(2 c_q(d, 0) - 1\bigr)\Delta_1 + \frac{\Delta_1^2}{2} + O_d(q^{-n}),$$
   establishing $C^*$ as a strict quantitative local maximizer inside $\Delta_1 < 2(2 c_q(d, 0) - 1)$ (radius $> 0.2405$ for $q = 3$, $\ge 2/3 \to 2$ for $q \ge 4$).
3. **Theorem 3 (Self-Contained Quantitative Full-Line Fourier Rigidity in $\mathbb{F}_q^n$):**
   Using a 4-line elementary Freiman-$4/3$ subgroup lemma and Lagrange's theorem (zero external structure theorems), whenever $\mu_{\mathrm{line}}(A) \ge (1 - \eta_0)\alpha^2 + q^{-n}$ ($\eta_0 = 1/450$ for $q \ge 4$, $\eta_0 = 1/1800$ for $q \ge 3$), the large Fourier spectrum generates an exact $\mathbb{F}_q$-linear subspace $H = \Gamma + \Gamma$ of size $q^r$ and $A$ lies inside the Theorem 2 stability ball of a single coset $C^*$ of $W = H^\perp$.
4. **Theorem 4 (Exact Determination $\lambda^*_q(d, 1) = c_q(d, 0)$ for ALL $q \ge 320{,}000$ and ALL $d \ge 2$):**
   Combining Theorems 1–3 with a projective Paley–Zygmund single-line bound and one-sided Paley–Zygmund on $(Y - q)_+$ resolves the exact extremal value $\lambda^*_q(d, 1) = c_q(d, 0) := \prod_{i=1}^d (1 - q^{-i})$ for **every** prime power $q \ge 320{,}000$ and **every** finite dimension $d \ge 2$.
5. **Theorem 5 (Optimal Universal $\Theta(q^{-2})$ Breaking for All $q \ge 3$ & 14 Certified Breaks Across $q \in \{4, 5, 7, 8, 9, 11, 13\}$):**
   Proves $\limsup_{d \to \infty} \lambda^*_q(d, 1) \le 1 - \frac{1}{q} - \frac{1}{8000 q^2}$ for **every** prime power $q \ge 3$ (resolving Open Problem 1 of `ARR-2026-681SBF3WQX9MTSW6`), together with 14 exact rational Sturm-certified (and independently Bernstein-certified) cubic-moment bounds breaking $1 - 1/q$ uniformly for **all $d \ge 2$** across $q \in \{4, 5, 7, 8, 9, 11, 13\}$ and sharpening prior asymptotic breaks by $1.67\times$–$3.13\times$.

## Reproducibility

```bash
# 1. Dual AST-audited zero-float stdlib Python verifiers
python3 verify_zero_float.py
python3 verify_independent.py

# 2. Constructive Lean 4.31.0 build & axiom audit (41 theorems, 0 sorry, 0 warnings, 0 Classical.choice)
cd Lean4 && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
