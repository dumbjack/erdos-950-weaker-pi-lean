# Erdős Problem 950: Conditional Triple-Log Upper Bound for $f(n)$

A self-contained Lean 4 formalization of Erdős's 1977 conditional upper bound for the reciprocal prime-gap sum $f(n)$ in Erdős Problem #950, matching `Erdos950.erdos_950.variants.weaker_pi_implies_f` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## 1. Mathematical Overview

For a natural number $n$, define
$$f(n) = \sum_{p < n} \frac{1}{n - p},$$
where the sum ranges over all primes $p < n$. Erdős (1977) observed that if there exist constants $C > 0$ and $K > 0$ such that
$$\pi(x) < \pi(y) + K \frac{x - y}{\log x}$$
for all sufficiently large $x$ and all $y < x - (\log x)^C$, then
$$f(n) = O(\log \log \log n).$$

This repository gives a completely self-contained Lean 4 proof of this implication, including an elementary Selberg $\Lambda^2$-sieve upper bound for primes in short intervals.

## 2. Formalized Statement

In `Challenge.lean` and `Solution.lean` (namespace `Erdos950`):

```lean
noncomputable def f (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Prime, (1 : ℝ) / (n - p : ℝ)

theorem erdos_950.variants.weaker_pi_implies_f
    (h : ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
      (y : ℝ) < x - (Real.log x) ^ C →
      (π x : ℝ) < (π y : ℝ) + K * ((x - y : ℝ) / Real.log x)) :
    f =O[atTop] fun n : ℕ ↦ Real.log (Real.log (Real.log n))
```

## 3. Upstream Alignment Verification

| Theorem | Upstream File & Commit | Alignment Status | Notes |
|---|---|---|---|
| `Erdos950.erdos_950.variants.weaker_pi_implies_f` | [`FormalConjectures/ErdosProblems/950.lean`](https://github.com/google-deepmind/formal-conjectures/blob/53841f2d323f80ce0df7791e2462271084acc89e/FormalConjectures/ErdosProblems/950.lean) (`53841f2d`) | **EXACT** | Identical definition `f`, namespace `Erdos950`, and theorem signature verified via two-way `pp.all` comparator check. |

## 4. Proof Architecture

The proof in `Solution.lean` is completely elementary and self-contained over Mathlib:

1. **Squarefree Totient Sum Lower Bound (`log_succ_le_selbergG`)**:
   - Defines $G(z) = \sum_{1 \le r \le z,\, \mu^2(r) = 1} \frac{1}{\varphi(r)}$.
   - Groups integers $1 \le n \le z$ by their radical $\mathrm{rad}(n) = \prod_{p \mid n} p$, bounds each fiber by $\prod_{p \mid r} \sum_{e=1}^z p^{-e} \le \prod_{p \mid r} \frac{1}{p-1} = \frac{1}{\varphi(r)}$ via `Fintype.prod_sum`, and combines with $\log(z + 1) \le \sum_{n=1}^z \frac{1}{n}$ to obtain $\log(z + 1) \le G(z)$.

2. **Elementary Selberg $\Lambda^2$-Sieve (`selbergLam_diag`, `selberg_main_term`, `abs_selbergLam_le_one`, `primes_in_Ioc_le_selberg`, `primes_in_dyadic_Ioc_le`)**:
   - Defines the optimal Selberg weights $\lambda_d = \frac{\mu(d) d}{G(z)} \sum_{r \le z,\, \mu^2(r) = 1,\, d \mid r} \frac{1}{\varphi(r)}$ with $\lambda_1 = 1$.
   - Proves the Möbius diagonalization identity $\sum_{r \mid d} \frac{\lambda_d}{d} = \frac{\mu(r)}{\varphi(r) G(z)}$, so the main quadratic form equals $\frac{1}{G(z)}$ exactly.
   - Proves $|\lambda_d| \le 1$ universally using the identity $\frac{d}{\varphi(d)} = \sum_{t \mid d} \frac{1}{\varphi(t)}$ and injectivity of $(t, m) \mapsto t m$.
   - Deduces $|\{p \in (M, M + N] : p \text{ prime}\}| \le \frac{N}{\log(z + 1)} + z^2 + z$, and taking $z = 2^{\lfloor j/3 \rfloor}$ gives at most $10 \cdot 2^j / j$ primes in any interval $(M, M + 2^j]$ for $j \ge 12$.

3. **Three-Range Dyadic Decomposition (`erdos_950.variants.weaker_pi_implies_f`)**:
   - Sets $L = \lceil (\log n)^C \rceil + 1$ and $J_0 = \max(12, \lfloor \log_2 L \rfloor + 1)$, splitting $f(n)$ into:
     - **Very near** ($n - p < 2^{12}$): bounded by $4096$.
     - **Medium near** ($2^{12} \le n - p < 2^{J_0}$): each dyadic block $2^j \le n - p < 2^{j+1}$ contributes at most $10 / j$ by the Selberg sieve bound, summing to $\le 10(1 + \log J_0) = O_C(\log \log \log n)$.
     - **Far** ($2^{J_0} \le n - p < n$): each dyadic block $2^k \cdot 2^{J_0} \le n - p < 2^{k+1} \cdot 2^{J_0}$ satisfies $y = n - 2^{k+1} \cdot 2^{J_0} < n - (\log n)^C$ and contributes at most $2K / \log n$ by hypothesis `h`, summing over $O(\log n)$ blocks to $\le 6K = O_K(1)$.

## 5. Repository Structure

- `Challenge.lean` — Upstream theorem statement and definition (`sorry` placeholder for comparator checking).
- `Solution.lean` — Complete Lean 4 proof (zero `sorry`, zero warnings, standard axioms only).
- `comparator.json` — Palomar comparator configuration (`Challenge` vs `Solution`).
- `formalization.yaml` — Structured metadata for Palomar registry submission.
- `lakefile.toml` & `lean-toolchain` — Reproducible Lake build configuration (`leanprover/lean4:v4.36.0`).
- `.github/workflows/palomar-preflight.yml` — Pinned official Palomar Preflight verification workflow.

## 6. Build & Verification

Requires Lean `leanprover/lean4:v4.36.0` (managed via `elan`):

```bash
lake build Challenge Solution
```

To audit axioms directly:

```bash
lake env lean -e 'import Solution; #print axioms Erdos950.erdos_950.variants.weaker_pi_implies_f'
```

## 7. Axiom & Trust Footprint

- **Axioms used**: `[propext, Classical.choice, Quot.sound]` only.
- **Forbidden constructs**: Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## 8. Primary Literature

- Paul Erdős, *Problems and results on combinatorial number theory. III*, Number Theory Day (Proc. Conf., Rockefeller Univ., New York, 1976), Lecture Notes in Mathematics 626, Springer (1977), pp. 43–72.
- Google DeepMind, *Formal Conjectures*: [`FormalConjectures/ErdosProblems/950.lean`](https://github.com/google-deepmind/formal-conjectures/blob/53841f2d323f80ce0df7791e2462271084acc89e/FormalConjectures/ErdosProblems/950.lean).

## 9. Authorship & AI Assistance Disclosure

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 10. Review Status

Mechanically checked via Lake build, standalone `lean -o` re-compilation, axiom checks, and two-way upstream/`pp.all` alignment checks. No independent human review of the mathematical proof is claimed.

## 11. License

Licensed under the Apache License, Version 2.0. See [`LICENSE`](LICENSE) for details.
