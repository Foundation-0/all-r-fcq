# All-r Fuss–Catalan Quasimodular Master Formula and k = 13 Ramanujan Δ Onset

Paul D. Hanna's bilateral triangular-number equations (`OEIS A355350` at $r = 0$, `OEIS A355360` at $r = 1$) ask for a power series $A_r(x, y)$ solving
$$x y A_r(x, y)^r = \sum_{m \in \mathbb{Z}} (-1)^m x^{m(m+1)/2} A_r(x, y)^m.$$
Viewed column by column in $y$, the $r$-dependence is not an ad hoc family of recurrences; it is a one-parameter Lagrange compositional flow $F_r(u) = \Phi(u \cdot F_r(u)^r)$ acting on a single quasimodular seed $\Phi$. That single structural fact forces an exact closed-form hierarchy across every column $k \ge 1$ and every rational parameter $r \in \mathbb{Q}$ simultaneously. It explains why the divisor-sum defect enters cleanly at $k = 3$ (spectral gap $g = 3$), why quadratic self-interaction first switches on at $k = 6$ and collapses back into a pure cube $\frac{1}{6}\beta_6(r)^3 \Sigma_1$ through Ramanujan's $\Sigma_1^2$ closure, why the $\Sigma_1$-root collapses with multiplicity $k - 3$ across all $k \ge 3$ while the Fuss–Catalan roots remain simple, and why Ramanujan's discriminant cusp form $\Delta = (E_4^3 - E_6^2)/1728$ enters sharply at $k = 13$ in weight $12$ with uniquely determined, $r$-independent coefficients.

The entire algebraic hierarchy is formalised strictly inside **pure Lean `4.36.0` (`Init` only, zero external dependencies)**. `Challenge.lean` states all sixteen target theorems in 295 lines (21 KiB) using only Lean core types (`Nat`, `Int`, `Rat`, and functions); `Solution.lean` discharges every theorem with zero `sorry`, zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All sixteen theorems are listed in `comparator.json` and audited end-to-end.

## From Hanna's equation to the Master Formula

The exact link between Hanna's triangle $T_r(n, k) = [x^n y^k]\,A_r(x, y)$ and the formal objects proved here is
$$A_r(x, y) \;=\; \sum_{k \ge 0} F_{r,k}(x)\,\left(\frac{x\,y}{(x; x)_\infty^{3}}\right)^{k}, \qquad\text{equivalently}\qquad \sum_{n \ge 0} T_r(n, k)\,x^n \;=\; \frac{x^k\,F_{r,k}(x)}{(x; x)_\infty^{3k}},$$
where $F_{r,k}(x)$ is the Master Formula polynomial $F_{r,k} \in \mathbb{Q}[E_2, E_4, E_6]$ evaluated at the Eisenstein $q$-series in $q = x$. The reduction proceeds in four steps:

1. **Bilateral expansion.** Writing $A = e^{w}$ and pairing $m \leftrightarrow -1 - m$, the right-hand side becomes $e^{-w/2} \sum_{m \ge 0} J_m(x)\,\frac{w^{2m+1}}{4^m (2m+1)!}$, where $J_m(x) = \sum_{n \ge 0} (-1)^n (2n+1)^{2m+1} x^{n(n+1)/2}$.
2. **Jacobi and Ramanujan.** By Jacobi's 1829 cube identity $J_0 = (x; x)_\infty^3$, so $8\theta J_0 = (E_2 - 1) J_0$; meanwhile $(2n+1)^2 = 8\cdot\frac{n(n+1)}{2} + 1$ gives $J_{m+1} = 8\theta J_m + J_m$. Theorem 2b then forces $J_m = c_m J_0$ for the covariant ladder $c_m \in \mathbb{Q}[E_2, E_4, E_6]$.
3. **Reduction.** Hanna's equation collapses to $g_0(\log A) = u\,A^r$ with $u = x y / (x; x)_\infty^3$ and $g_0(w) = w\,e^{-w/2} \sum_{m \ge 0} \frac{c_m}{4^m (2m+1)!} w^{2m}$.
4. **Lagrange flow.** Defining the seed $\Phi$ by $\Phi(g_0(w)) = e^w$ turns the equation into $A = \Phi(u A^r)$, so $A = F_r(u)$ and Theorem 2c identifies its coefficients with the Master Formula.

Steps 2 (the abstract differential ladder) and 4 are proved in Lean. Step 1, the classical $q$-series facts in step 2, and the bivariate substitution in $\mathbb{Q}[[x, y]]$ are **not** formalised here; they are checked in exact rational arithmetic across eleven values of $r$ and all columns $k \le 13$ by the dependency-free script in [`verification/`](verification/README.md), which also reproduces both OEIS triangles directly from Hanna's equation.

Immediate consequences of this bridge: column 1 is $x/(x; x)_\infty^3$ and column 2 is $(r + 1)\,x^2/(x; x)_\infty^6$ for every $r$ (Theorem 3a), and the main diagonal $T_r(k, k) = F_{r,k}(0)$ is the Fuss–Catalan number $C_k(r) = \frac{1}{k}\binom{(r+1)k}{k-1}$, since at $x = 0$ the seed degenerates to $(1 - u)^{-1}$ (Theorem 1b with $E = 0$).

## Scope and Honest Boundaries

Every theorem here lives either over an arbitrary commutative $\mathbb{Q}$-algebra (`CommQAlgOps` + `IsCommQAlg`) or inside the formal graded Ramanujan differential algebra `QPoly := (Nat × Nat × Nat) → Rat` equipped with the derivation $\theta = q\frac{d}{dq}$:
$$\theta E_2 = \frac{E_2^2 - E_4}{12}, \qquad \theta E_4 = \frac{E_2 E_4 - E_6}{3}, \qquad \theta E_6 = \frac{E_2 E_6 - E_4^2}{2}.$$
As a type, `QPoly` is the formal power-series completion $\mathbb{Q}[[E_2, E_4, E_6]]$ (arbitrary coefficient maps), which keeps the public specification proof-free. Every element occurring in a theorem statement has bounded weight and therefore belongs to the polynomial subring $\mathbb{Q}[E_2, E_4, E_6]$. Such polynomial identities transfer directly to $q$-series via the Eisenstein evaluation homomorphism $\mathbb{Q}[E_2, E_4, E_6] \to \mathbb{Q}[[q]]$, which intertwines `QPoly.theta` with $q\frac{d}{dq}$ by Ramanujan's theorem.

What is **not** formalised in this repository:
- the Eisenstein $q$-series evaluation homomorphism itself and Ramanujan's differential system on $q$-series,
- Jacobi's 1829 cube identity $\prod_{n \ge 1}(1 - q^n)^3 = \sum_{m \ge 0}(-1)^m (2m+1) q^{m(m+1)/2}$, and
- direct extraction of Hanna's bivariate integer coefficients $T_r(n, k)$ from the bilateral sum in $\mathbb{Z}[[x, y]]$ (steps 1 and 3 above).

`covariant_ladder_from_diff_alg` isolates that single interface cleanly: given *any* commutative $\mathbb{Q}$-algebra with derivation $\theta$ and sequence $J_m$ satisfying $8\theta J_0 = (E_2 - 1) J_0$ and $J_{m+1} = 8\theta J_m + J_m$, it proves $J_m = c_m \cdot J_0$ for all $m$, where $c_0 = 1$ and $c_{m+1} = 8\theta c_m + E_2 c_m$. For a complementary Mathlib formalisation of the bivariate $\mathbb{Z}[[x, y]]$ equation and Jacobi's cube identity, see Lucas Daniel Flowers's independent repository `lflowers01/oeis-a355350`.

## Main Theorems

All sixteen declarations live in namespace `FussCatalanQuasimodular`, are declared in `Challenge.lean`, proved in `Solution.lean`, and audited via `comparator.json`.

| # | Declaration | Statement |
|---|---|---|
| 1a | `lagrangeFlow_exists_unique_and_group` | Existence, uniqueness, and additive flow group law $F_{r+s} = \mathrm{Flow}_r(F_s)$ for $F(u) = \Phi(u F(u)^r)$ over arbitrary commutative $\mathbb{Q}$-algebras. |
| 1b | `lagrangeFlow_spectral_gap_threshold` | General spectral-gap Lagrange–Burgers threshold law for $\Phi = (1 - u)^{-1} + E$ with $E_n = 0$ ($n < g$): pure Fuss–Catalan for $k < g$, linear convolution for $g \le k < 2g$, and exact quadratic Burgers onset $+ g r E_g^2$ at $k = 2g$. |
| 2a | `qpoly_commQAlg_and_ramanujan_derivation` | `QPoly` is a commutative $\mathbb{Q}$-algebra and `QPoly.theta` is a $\mathbb{Q}$-derivation satisfying Ramanujan's equations on $(E_2, E_4, E_6)$. |
| 2b | `covariant_ladder_from_diff_alg` | Abstract differential factorisation $J_m = c_m \cdot J_0$ from $8\theta J_0 = (E_2 - 1)J_0$ and $J_{m+1} = 8\theta J_m + J_m$. |
| 2c | `masterFormula_eq_lagrangeFlow` | Unique seed $\Phi$ solving $\Phi(g_0(u)) = e^u$ with $g_0(u) = u e^{-u/2} \sum_{m \ge 0} \frac{c_m}{4^m (2m+1)!} u^{2m}$, whose Lagrange flow equals $F_{r,k} = \frac{1}{k}\sum_{j=0}^{\lfloor (k-1)/2\rfloor} \frac{\beta_k(r)^{k-1-2j}}{(k-1-2j)!}\Psi_{k,j}$ ($\beta_k(r) = rk + \frac{k+2}{2}$) for all $r \in \mathbb{Q}$. |
| 2d | `masterFormula_weight_grading_and_critical_parity` | Weight bound $\mathrm{wt}(F_{r,k}) \le 2\lfloor(k-1)/2\rfloor$, exact weight-$2j$ projection, vanishing of every even column on the critical hyperbola $r = -\frac{1}{2} - \frac{1}{k}$, and pure top-weight homogeneity $2m$ for every odd column $k = 2m+1$ on that same line. |
| 3a | `columns_1_to_5_all_r` | Exact symbolic all-$r$ closed forms for $F_{r,1}, \dots, F_{r,5}$ in $(1, \Sigma_1, \theta\Sigma_1, \Sigma_3)$. |
| 3b | `columns_6_to_8_all_r` | Exact symbolic all-$r$ closed forms for $F_{r,6}, F_{r,7}, F_{r,8}$ in $(1, \Sigma_1, \theta\Sigma_1, \Sigma_3, \theta^2\Sigma_1, \theta\Sigma_3, \Sigma_5)$. |
| 3c | `k6_burgers_cube_completion` | Ramanujan's quadratic closure $\Sigma_1^2 = \frac{1}{12}\Sigma_1 - \frac{1}{2}\theta\Sigma_1 + \frac{5}{12}\Sigma_3$ and exact cancellation completing the $k = 6$ linear defect plus $3r\Sigma_1^2$ into $\frac{1}{6}\beta_6(r)^3 \Sigma_1 - \frac{3}{2}\beta_6(r)\theta\Sigma_1 + \frac{4}{3}\beta_6(r)\Sigma_3$. |
| 3d | `root_collapse_dichotomy_vs_fussCatalan` | Multiple $\Sigma_1$-roots at $k = 5, 6$ ($\frac{1}{8}(10r+7)^2$ and $\frac{4}{3}(3r+2)^3$) contrasted with the exact characterisation $C_k(r) = 0 \iff \exists s < k - 1,\; r = s/k - 1$ (showing the $k - 1$ distinct rational roots are all the roots, hence simple). |
| 3e | `sigma1_coefficient_all_columns` | Universal root collapse across all columns: $\Psi_{k,1} = -\frac{k}{24}E_2$ for every $k$, so for every $k \ge 3$ and every $r \in \mathbb{Q}$ the weight-2 slice of $F_{r,k}$ is $\beta_k(r)^{k-3}/(k-3)!$ times that of $\Sigma_1$, giving a single root of multiplicity $k - 3$ on the critical hyperbola. |
| 3f | `quasimodular_seed_spectral_gap` | Exact spectral gap $g = 3$ of the quasimodular seed: $\Phi = (1 - u)^{-1} + E$ with $E_0 = E_1 = E_2 = 0$ and $E_3 = \Sigma_1 \ne 0$, yielding $F_{r,6} = C_6(r) + [u^6]\big((1-u)^{-6r} E\big) + 3r\Sigma_1^2$ and linking Theorem 1b directly to Theorem 3c. |
| 4a | `k13_ramanujan_delta_decomp1` | Kaneko–Zagier derivative decomposition of the $r$-independent weight-12 element $\frac{1}{13}\Psi_{13,6}$ in $\widetilde{M}_{12} = \mathbb{Q}E_{12} \oplus \mathbb{Q}\Delta \oplus \theta(\widetilde{M}_{10})$, with $\Delta$-coefficient $-109967 / 150450048000$. |
| 4b | `k13_ramanujan_delta_decomp2` | Depth-filtration decomposition of $\frac{1}{13}\Psi_{13,6}$ in $\widetilde{M}_{12} = \mathbb{Q}E_{12} \oplus \mathbb{Q}\Delta \oplus E_2 \widetilde{M}_{10}$, with $\Delta$-coefficient $+32539 / 40120012800$. |
| 4c | `weight12_decompositions_unique` | Both weight-12 sums in 4a and 4b are direct: the $E_{12}$-coefficient, the $\Delta$-coefficient, and the weight-10 remainder are uniquely determined, making both $\Delta$-coefficients well-defined invariants. |
| 4d | `k13_delta_onset_sharp` | Sharpness across all $r \in \mathbb{Q}$: columns $k \le 12$ have weight $\le 10$ (no room for $\Delta$), the weight-12 slice of $F_{r,13}$ equals $\frac{1}{13}\Psi_{13,6}$ independently of $r$, and every decomposition of it in either canonical sum has the exact coefficients of 4a and 4b. |

Two points about Theorem 4 deserve explicit note. First, $r$-independence is structural: the top-weight slice of every odd column $k = 2m + 1$ carries $\beta_k(r)^0 = 1$ (Theorem 2d), so it equals $\frac{1}{k}\Psi_{k,m}$ for all $r$; Theorems 4a and 4b therefore state the decompositions directly on $\frac{1}{13}\Psi_{13,6}$ with no vacuous parameter, while Theorem 4d binds that slice to $F_{r,13}$ for every $r \in \mathbb{Q}$. Second, the $\Delta$-coefficient depends on which complement of $\mathbb{Q}E_{12} \oplus \mathbb{Q}\Delta$ inside the 7-dimensional space $\widetilde{M}_{12}$ is chosen: $\theta(\widetilde{M}_{10})$ is the complement of the Kaneko–Zagier derivative decomposition, whereas $E_2\widetilde{M}_{10}$ is the complement of the depth filtration. Both complements give direct sums (Theorem 4c), and both $\Delta$-coefficients are non-zero. On $q$-series, 4a reads: the weight-12 slice of $F_{r,13}$ is $\frac{231}{54525952}E_{12}(q) - \frac{109967}{150450048000}\sum_{n \ge 1}\tau(n)q^n + q\frac{d}{dq}(\text{weight-10 quasimodular form})$.

## Architecture

Keeping the public specification (`Challenge.lean` and `AllRFussCatalan/Defs.lean`) proof-free and compact while still verifying exact symbolic identities through weight $12$ and column $k = 13$ splits cleanly into an internal constructive kernel and a public bridge:

- `Challenge.lean` — standalone pure-`Init` specification (295 lines, no imports; `sorry` strictly on the sixteen target theorems).
- `AllRFussCatalan/Defs.lean` — token-for-token copy of the public definitions (zero `sorry`), imported by `Solution.lean`.
- `AllRFussCatalan/RatQ.lean` — constructive normalised rational arithmetic over `Init` with decidable equality.
- `AllRFussCatalan/FPS.lean` — formal power series, composition, $\log/\exp$, rational powers, and binomial identities over arbitrary commutative $\mathbb{Q}$-algebras.
- `AllRFussCatalan/LagrangeBurgers.lean` — Lagrange inversion, additive flow group law, and general spectral-gap Burgers threshold theorem.
- `AllRFussCatalan/QuasimodularRing.lean` — sparse normalised `QMod` representation of $\mathbb{Q}[E_2, E_4, E_6]$, covariant ladder, universal Master Formula, and critical-line parity theorems.
- `AllRFussCatalan/ColumnsK1ToK8.lean` — exact symbolic all-$r$ columns $k = 1\dots 8$, $k = 6$ Burgers cube completion, root-collapse dichotomy, and the $k = 13$ Ramanujan $\Delta$ onset certificates (kept under its original module name to preserve history).
- `AllRFussCatalan/Bridge.lean` — the injective $\mathbb{Q}$-algebra homomorphism `qModToQPoly` (an embedding of the polynomial ring into `QPoly`, compatible with $\theta$) lifting every `RatQ`/`QMod` theorem onto the proof-free `Rat`/`QPoly` public API.
- `AllRFussCatalan/Sharpness.lean` — proofs of Theorems 3e, 3f, 4c, 4d, the parameter-free forms of 4a/4b, and the exact `↔` Fuss–Catalan root characterisation in 3d directly on the public API (linear algebra over `Rat` discharged by core `grind`).
- `Solution.lean` — exports all sixteen proved theorems matching `Challenge.lean`.

The five computational modules (`RatQ` through `ColumnsK1ToK8`) are fully constructive: they depend on no axiom beyond `propext`. `Classical.choice` and `Quot.sound` enter the exported theorems only through Lean's core `Rat` on the public interface.

## Building and Checking

Requires Lean `v4.36.0` (installed via `elan`, pinned in `lean-toolchain`; zero external Lake packages to fetch) and standard `python3` for the final cross-check:

```bash
scripts/check.sh
```

This runs:
1. `lake build` of `Challenge`, `Solution`, and `AllRFussCatalan` (all eight internal modules);
2. a source hygiene scan for `sorry`, `native_decide`, `axiom`, `opaque`, `unsafe`, `set_option`, plus the `module` header check on every `.lean` file;
3. verification that `Challenge.lean` stays within 300 lines and 32 KiB, matches `AllRFussCatalan/Defs.lean` byte-for-byte on all shared definitions, and aligns all sixteen theorem names and signatures across `Challenge.lean`, `Solution.lean`, `comparator.json`, and `formalization.yaml`;
4. a kernel-level statement-parity and axiom audit verifying that all sixteen elaborated theorem statements and their supporting definitions coincide in `Challenge` and `Solution`, that exported theorems use only `{propext, Classical.choice, Quot.sound}`, and that every declaration across the five constructive computational modules uses at most `{propext}`;
5. `lake env leanchecker --fresh Solution`, an independent kernel replay of `Solution` and all its imports (skipped under `--quick`);
6. `python3 -I -B verification/verify.py`, an independent exact-arithmetic cross-check of the unformalised Hanna bridge, the OEIS triangles, and all headline identities.

The same script runs on every push and pull request via `.github/workflows/ci.yml`. Palomar preflight (`.github/workflows/palomar-preflight.yml`) additionally runs `leanprover/comparator` across all sixteen theorems and replays the build in independent external kernels.

## Licence

Released under the Apache-2.0 licence. See `LICENSE`. The two OEIS reference tables in `verification/data/` (`A355350.txt` and `A355360.txt`) are reproduced under the [OEIS End-User License Agreement](https://oeis.org/LICENSE).
