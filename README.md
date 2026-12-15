# All-r Fuss–Catalan Quasimodular Master Formula and k = 13 Ramanujan Δ Onset

Paul D. Hanna's bilateral triangular-number equations (`OEIS A355350` at $r = 0$, `OEIS A355360` at $r = 1$) ask for a power series $A_r(x, y)$ solving
$$x y A_r(x, y)^r = \sum_{m \in \mathbb{Z}} (-1)^m x^{m(m+1)/2} A_r(x, y)^m.$$
Viewed column by column in $y$, the $r$-dependence is not an ad hoc sequence of recurrences; it is a one-parameter Lagrange compositional flow $F_r(u) = \Phi(u \cdot F_r(u)^r)$ acting on a single quasimodular seed $\Phi$. That single structural fact forces an exact closed-form hierarchy across every column $k \ge 1$ and every rational parameter $r \in \mathbb{Q}$ simultaneously, explains why the divisor-sum defect enters cleanly at $k = 3$, why quadratic self-interaction first switches on at $k = 6$ and collapses back into a pure cube $\frac{1}{6}\beta_6(r)^3 \Sigma_1$ through Ramanujan's $\Sigma_1^2$ identity, and pins down the exact column where Ramanujan's discriminant cusp form $\Delta = (E_4^3 - E_6^2)/1728$ first appears: weight $12$ at $k = 13$, with an $r$-independent coefficient.

This repository formalises that entire algebraic hierarchy strictly inside **pure Lean `4.36.0` (`Init` only, zero external dependencies)**. `Challenge.lean` states all twelve target theorems in 297 lines using only Lean core types (`Nat`, `Int`, `Rat`, and functions); `Solution.lean` discharges every theorem with zero `sorry`, zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope and Honest Boundaries

Everything proved here lives either over an arbitrary commutative $\mathbb{Q}$-algebra (`CommQAlgOps` + `IsCommQAlg`) or inside the formal graded Ramanujan differential algebra `QPoly := (Nat × Nat × Nat) → Rat` modelling $\mathbb{Q}[[E_2, E_4, E_6]]$ with Ramanujan's derivation $\theta = q\frac{d}{dq}$:
$$\theta E_2 = \frac{E_2^2 - E_4}{12}, \qquad \theta E_4 = \frac{E_2 E_4 - E_6}{3}, \qquad \theta E_6 = \frac{E_2 E_6 - E_4^2}{2}.$$
Because every identity holds in the free graded algebra of formal polynomials in $(E_2, E_4, E_6)$, it specialises automatically under the standard Eisenstein $q$-series evaluation map $\mathbb{Q}[E_2, E_4, E_6] \to \mathbb{Q}[[q]]$.

What is **not** formalised in this repository:
- the $q$-series evaluation homomorphism itself,
- Jacobi's 1829 cube identity $\prod_{n \ge 1}(1 - q^n)^3 = \sum_{m \ge 0}(-1)^m (2m+1) q^{m(m+1)/2}$, and
- direct extraction of Hanna's bivariate integer coefficients $T_r(n, k)$ from the bilateral sum in $\mathbb{Z}[[x, y]]$.

Instead, `covariant_ladder_from_diff_alg` isolates the single interface point cleanly: given *any* commutative $\mathbb{Q}$-algebra with derivation $\theta$ and sequence $J_m$ satisfying $8\theta J_0 = (E_2 - 1) J_0$ and $J_{m+1} = 8\theta J_m + J_m$, it proves $J_m = c_m \cdot J_0$ for all $m$, where $c_0 = 1$ and $c_{m+1} = 8\theta c_m + E_2 c_m$. For the complementary bivariate $\mathbb{Z}[[x, y]]$ and Jacobi-cube formalisation over Mathlib, see Lucas Daniel Flowers's independent repository `lflowers01/oeis-a355350`.

## Main Theorems

All twelve declarations live in namespace `FussCatalanQuasimodular`, are declared in `Challenge.lean`, proved in `Solution.lean`, and listed in `comparator.json`:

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
| 3d | `root_collapse_dichotomy_vs_fussCatalan` | Multiple $\Sigma_1$-roots at $k = 5, 6$ ($\frac{1}{8}(10r+7)^2$ and $\frac{4}{3}(3r+2)^3$) contrasted with the $k - 1$ simple rational roots $r = s/k - 1$ ($0 \le s < k - 1$) of the Fuss–Catalan polynomial. |
| 4a | `k13_ramanujan_delta_decomp1` | Sharp $k = 13$ Ramanujan $\Delta$ onset in $\widetilde{M}_{12} = \mathbb{Q}E_{12} \oplus \mathbb{Q}\Delta \oplus \theta(\widetilde{M}_{10})$: for all $r \in \mathbb{Q}$, the $\Delta$-coefficient is $-109967 / 150450048000$. |
| 4b | `k13_ramanujan_delta_decomp2` | Sharp $k = 13$ Ramanujan $\Delta$ onset in $\widetilde{M}_{12} = \mathbb{Q}E_{12} \oplus \mathbb{Q}\Delta \oplus E_2 \widetilde{M}_{10}$: for all $r \in \mathbb{Q}$, the $\Delta$-coefficient is $+32539 / 40120012800$. |

## Architecture

To keep the public interface (`Challenge.lean` and `AllRFussCatalan/Defs.lean`) completely proof-free and concise while still allowing exact symbolic kernel computation up through weight $12$ and column $k = 13$:

- `Challenge.lean` — standalone pure-`Init` specification (297 lines, `sorry` only on the twelve target theorems).
- `AllRFussCatalan/Defs.lean` — token-for-token copy of the public definitions (zero `sorry`), imported by `Solution.lean`.
- `AllRFussCatalan/RatQ.lean` — constructive normalised rational arithmetic over `Init` with decidable equality.
- `AllRFussCatalan/FPS.lean` — formal power series, composition, $\log/\exp$, rational powers, and binomial identities over arbitrary commutative $\mathbb{Q}$-algebras.
- `AllRFussCatalan/LagrangeBurgers.lean` — Lagrange inversion, additive flow group law, and general spectral-gap Burgers threshold theorem.
- `AllRFussCatalan/QuasimodularRing.lean` — sparse normalised `QMod` representation of $\mathbb{Q}[E_2, E_4, E_6]$, covariant ladder, universal Master Formula, and critical-line parity theorems.
- `AllRFussCatalan/ColumnsK1ToK8.lean` — exact symbolic all-$r$ columns $k = 1\dots 8$, $k = 6$ Burgers cube completion, root-collapse dichotomy, and the $k = 13$ Ramanujan $\Delta$ onset certificates.
- `AllRFussCatalan/Bridge.lean` — exact isomorphism `qModToQPoly` lifting every `RatQ`/`QMod` theorem onto the proof-free `Rat`/`QPoly` public API.
- `Solution.lean` — exports all twelve proved theorems matching `Challenge.lean`.

## Building and Checking

Requires Lean `v4.36.0` (installed via `elan`, pinned in `lean-toolchain`; zero external Lake packages to fetch):

```bash
lake build
lake env leanchecker --fresh Solution
```

Mechanical preflight verification runs automatically via `.github/workflows/palomar-preflight.yml`.

## Licence

Released under the Apache-2.0 licence. See `LICENSE`.
