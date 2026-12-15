# All-r Fuss–Catalan Quasimodular Master Formula and k = 13 Ramanujan Δ Onset

Paul D. Hanna's bilateral triangular-number equations (`OEIS A355350` at $r = 0$, `OEIS A355360` at $r = 1$) ask for a power series $A_r(x, y)$ solving
$$x y A_r(x, y)^r = \sum_{m \in \mathbb{Z}} (-1)^m x^{m(m+1)/2} A_r(x, y)^m.$$
Viewed column by column in $y$, the $r$-dependence is not an ad hoc sequence of recurrences; it is a one-parameter Lagrange compositional flow $F_r(u) = \Phi(u \cdot F_r(u)^r)$ acting on a single quasimodular seed $\Phi$. That single structural fact forces an exact closed-form hierarchy across every column $k \ge 1$ and every rational parameter $r \in \mathbb{Q}$ simultaneously, explains why the divisor-sum defect enters cleanly at $k = 3$, why quadratic self-interaction first switches on at $k = 6$ and collapses back into a pure cube $\frac{1}{6}\beta_6(r)^3 \Sigma_1$ through Ramanujan's $\Sigma_1^2$ identity, and pins down the exact column where Ramanujan's discriminant cusp form $\Delta = (E_4^3 - E_6^2)/1728$ first appears: weight $12$ at $k = 13$, with an $r$-independent coefficient.

This repository formalises that entire algebraic hierarchy strictly inside **pure Lean `4.36.0` (`Init` only, zero external dependencies)**. `Challenge.lean` states all twelve target theorems in 297 lines using only Lean core types (`Nat`, `Int`, `Rat`, and functions); `Solution.lean` discharges every theorem with zero `sorry`, zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). `Supplement.lean` proves five further theorems under the same conditions; they establish that the headline claims are sharp.

An independent audit of the formalisation and of the mathematics, with every check that was run and every finding, is recorded in [`AUDIT.md`](AUDIT.md).

## From Hanna's equation to the Master Formula

The precise link between Hanna's triangle $T_r(n, k) = [x^n y^k]\,A_r(x, y)$ and the objects formalised here is

$$A_r(x, y) \;=\; \sum_{k \ge 0} F_{r,k}(x)\,\left(\frac{x\,y}{(x; x)_\infty^{3}}\right)^{k}, \qquad\text{equivalently}\qquad \sum_{n} T_r(n, k)\,x^n \;=\; \frac{x^k\,F_{r,k}(x)}{(x; x)_\infty^{3k}},$$

where $F_{r,k}(x)$ is the Master Formula polynomial $F_{r,k} \in \mathbb{Q}[E_2, E_4, E_6]$ evaluated at the Eisenstein series in $q = x$. It follows in four steps:

1. **Bilateral expansion.** Writing $A = e^{w}$ and pairing $m \leftrightarrow -1-m$, the right-hand side is $e^{-w/2} \sum_{m \ge 0} J_m(x)\, \frac{w^{2m+1}}{4^m (2m+1)!}$ with $J_m(x) = \sum_{n \ge 0} (-1)^n (2n+1)^{2m+1} x^{n(n+1)/2}$.
2. **Jacobi and Ramanujan.** $J_0 = (x; x)_\infty^3$ (Jacobi), hence $8\theta J_0 = (E_2 - 1) J_0$; and $J_{m+1} = 8\theta J_m + J_m$ because $(2n+1)^2 = 8\cdot\frac{n(n+1)}{2} + 1$. Theorem 2b then gives $J_m = c_m J_0$ with the covariant ladder $c_m \in \mathbb{Q}[E_2, E_4, E_6]$.
3. **Reduction.** Hanna's equation becomes $g_0(\log A) = u\,A^r$ with $u = x y / (x; x)_\infty^3$ and $g_0(w) = w\,e^{-w/2} \sum_{m \ge 0} \frac{c_m}{4^m (2m+1)!} w^{2m}$.
4. **Lagrange flow.** With $\Phi$ defined by $\Phi(g_0(w)) = e^{w}$ this reads $A = \Phi(u A^r)$, so $A = F_r(u)$ and Theorem 2c identifies its coefficients with the Master Formula.

Steps 2 (the abstract ladder) and 4 are proved in Lean. Step 1, the two classical $q$-series facts in step 2, and the substitution in $\mathbb{Q}[[x, y]]$ are **not** formalised here; they are checked exactly, for eleven rational values of $r$ and all columns $k \le 13$, by the dependency-free script in [`verification/`](verification/README.md), which also reproduces both OEIS triangles from Hanna's equation directly.

Immediate consequences: column 1 is $x/(x;x)_\infty^3$ and column 2 is $(r+1)\,x^2/(x;x)_\infty^6$ for every $r$ (Theorem 3a), and the main diagonal $T_r(k, k) = F_{r,k}(0)$ is the Fuss–Catalan number $C_k(r) = \frac{1}{k}\binom{(r+1)k}{k-1}$, because at $x = 0$ the seed degenerates to $(1-u)^{-1}$ (Theorem 1b with $E = 0$).

## Scope and Honest Boundaries

Everything proved here lives either over an arbitrary commutative $\mathbb{Q}$-algebra (`CommQAlgOps` + `IsCommQAlg`) or inside the formal graded Ramanujan differential algebra `QPoly := (Nat × Nat × Nat) → Rat` with Ramanujan's derivation $\theta = q\frac{d}{dq}$:
$$\theta E_2 = \frac{E_2^2 - E_4}{12}, \qquad \theta E_4 = \frac{E_2 E_4 - E_6}{3}, \qquad \theta E_6 = \frac{E_2 E_6 - E_4^2}{2}.$$
As a type, `QPoly` is the power-series completion $\mathbb{Q}[[E_2, E_4, E_6]]$ (arbitrary coefficient functions), which keeps the public definitions proof-free. Every element that occurs in a theorem statement has bounded weight, hence is a polynomial, and every theorem is an identity in the polynomial ring $\mathbb{Q}[E_2, E_4, E_6]$. Such identities transfer to $q$-series through the Eisenstein evaluation homomorphism $\mathbb{Q}[E_2, E_4, E_6] \to \mathbb{Q}[[q]]$, which intertwines `QPoly.theta` with $q\frac{d}{dq}$ by Ramanujan's theorem.

What is **not** formalised in this repository:
- the $q$-series evaluation homomorphism itself and Ramanujan's differential system for the Eisenstein $q$-series,
- Jacobi's 1829 cube identity $\prod_{n \ge 1}(1 - q^n)^3 = \sum_{m \ge 0}(-1)^m (2m+1) q^{m(m+1)/2}$, and
- direct extraction of Hanna's bivariate integer coefficients $T_r(n, k)$ from the bilateral sum in $\mathbb{Z}[[x, y]]$ (steps 1 and 3 above).

Instead, `covariant_ladder_from_diff_alg` isolates the single interface point cleanly: given *any* commutative $\mathbb{Q}$-algebra with derivation $\theta$ and sequence $J_m$ satisfying $8\theta J_0 = (E_2 - 1) J_0$ and $J_{m+1} = 8\theta J_m + J_m$, it proves $J_m = c_m \cdot J_0$ for all $m$, where $c_0 = 1$ and $c_{m+1} = 8\theta c_m + E_2 c_m$. For the complementary bivariate $\mathbb{Z}[[x, y]]$ and Jacobi-cube formalisation over Mathlib, see Lucas Daniel Flowers's independent repository `lflowers01/oeis-a355350`.

## Main Theorems

All declarations live in namespace `FussCatalanQuasimodular`. The twelve unmarked ones are declared in `Challenge.lean`, proved in `Solution.lean`, and listed in `comparator.json`. The five marked † are the supplementary theorems of `Supplement.lean`: they are stated with the definitions of `Challenge.lean` only (checked mechanically) and proved with the same axioms, but are kept outside the comparator challenge so that `Challenge.lean` stays within a 300-line review surface.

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
| 3d | `root_collapse_dichotomy_vs_fussCatalan` | Multiple $\Sigma_1$-roots at $k = 5, 6$ ($\frac{1}{8}(10r+7)^2$ and $\frac{4}{3}(3r+2)^3$) contrasted with the $k - 1$ rational roots $r = s/k - 1$ ($0 \le s < k - 1$) of the Fuss–Catalan polynomial. |
| 3e† | `sigma1_coefficient_all_columns` | The root collapse is universal: $\Psi_{k,1} = -\frac{k}{24}E_2$ for every $k$, so for every column $k \ge 3$ and every $r$ the $\Sigma_1$-coefficient (weight-2 slice) of $F_{r,k}$ is $\beta_k(r)^{k-3}/(k-3)!$, a single root of multiplicity $k - 3$ on the critical hyperbola. |
| 3f† | `quasimodular_seed_spectral_gap` | The seed has spectral gap exactly $g = 3$: $\Phi = (1-u)^{-1} + E$ with $E_0 = E_1 = E_2 = 0$ and $E_3 = \Sigma_1 \ne 0$, and the threshold law 1b at $k = 2g = 6$ reads $F_{r,6} = C_6(r) + [u^6]\big((1-u)^{-6r} E\big) + 3r\Sigma_1^2$. This is the link between Theorems 1b and 3c. |
| 3g† | `fussCatalan_eq_zero_iff` | For $k \ge 1$: $C_k(r) = 0$ **iff** $r = s/k - 1$ for some $0 \le s < k - 1$. The roots listed in 3d are all the roots; being $k - 1$ distinct roots of a polynomial of degree $k - 1$, they are simple. |
| 4a | `k13_ramanujan_delta_decomp1` | $k = 13$ Ramanujan $\Delta$ onset in $\widetilde{M}_{12} = \mathbb{Q}E_{12} \oplus \mathbb{Q}\Delta \oplus \theta(\widetilde{M}_{10})$: for all $r \in \mathbb{Q}$, the weight-12 slice of $F_{r,13}$ decomposes with $\Delta$-coefficient $-109967 / 150450048000$. |
| 4b | `k13_ramanujan_delta_decomp2` | $k = 13$ Ramanujan $\Delta$ onset in $\widetilde{M}_{12} = \mathbb{Q}E_{12} \oplus \mathbb{Q}\Delta \oplus E_2 \widetilde{M}_{10}$: for all $r \in \mathbb{Q}$, the $\Delta$-coefficient is $+32539 / 40120012800$. |
| 4c† | `weight12_decompositions_unique` | Both sums in 4a/4b are direct: the $E_{12}$-coefficient, the $\Delta$-coefficient and the weight-10 part of an element are uniquely determined. This is what makes "the $\Delta$-coefficient" well defined. |
| 4d† | `k13_delta_onset_sharp` | Sharpness: columns $k \le 12$ have weight $\le 10$ (no room for $\Delta$); the weight-12 slice of column 13 is $\frac{1}{13}\Psi_{13,6}$, the same element for every $r$; and *every* decomposition of it has exactly the coefficients of 4a/4b. |

Two remarks on Theorem 4. First, the $r$-independence is structural: the top-weight slice of every odd column $k = 2m+1$ carries the factor $\beta_k(r)^0 = 1$ (Theorem 2d), so it equals $\frac{1}{k}\Psi_{k,m}$ for all $r$. Second, the $\Delta$-coefficient depends on which complement of $\mathbb{Q}E_{12} \oplus \mathbb{Q}\Delta$ in $\widetilde{M}_{12}$ is used, which is why two values appear; $\theta(\widetilde{M}_{10})$ is the complement of the Kaneko–Zagier derivative decomposition, $E_2\widetilde{M}_{10}$ that of the depth filtration. Both coefficients are non-zero. On $q$-series, 4a reads: the weight-12 part of $F_{r,13}$ is $\frac{231}{54525952}E_{12}(q) - \frac{109967}{150450048000}\sum_{n\ge1}\tau(n)q^n + q\frac{d}{dq}(\text{weight-10 quasimodular form})$.

## Architecture

To keep the public interface (`Challenge.lean` and `AllRFussCatalan/Defs.lean`) completely proof-free and concise while still allowing exact symbolic kernel computation up through weight $12$ and column $k = 13$:

- `Challenge.lean` — standalone pure-`Init` specification (297 lines, no imports; `sorry` only on the twelve target theorems).
- `AllRFussCatalan/Defs.lean` — token-for-token copy of the public definitions (zero `sorry`), imported by `Solution.lean`.
- `AllRFussCatalan/RatQ.lean` — constructive normalised rational arithmetic over `Init` with decidable equality.
- `AllRFussCatalan/FPS.lean` — formal power series, composition, $\log/\exp$, rational powers, and binomial identities over arbitrary commutative $\mathbb{Q}$-algebras.
- `AllRFussCatalan/LagrangeBurgers.lean` — Lagrange inversion, additive flow group law, and general spectral-gap Burgers threshold theorem.
- `AllRFussCatalan/QuasimodularRing.lean` — sparse normalised `QMod` representation of $\mathbb{Q}[E_2, E_4, E_6]$, covariant ladder, universal Master Formula, and critical-line parity theorems.
- `AllRFussCatalan/ColumnsK1ToK8.lean` — exact symbolic all-$r$ columns $k = 1\dots 8$, $k = 6$ Burgers cube completion, root-collapse dichotomy, and the $k = 13$ Ramanujan $\Delta$ onset certificates.
- `AllRFussCatalan/Bridge.lean` — the injective $\mathbb{Q}$-algebra homomorphism `qModToQPoly` (an embedding of the polynomial ring into `QPoly`, compatible with $\theta$) lifting every `RatQ`/`QMod` theorem onto the proof-free `Rat`/`QPoly` public API.
- `AllRFussCatalan/Sharpness.lean` — proofs of Theorems 3e, 3f, 3g, 4c, 4d on the public API (the linear algebra over `Rat` is discharged by core `grind`).
- `Solution.lean` — exports all twelve proved theorems matching `Challenge.lean`.
- `Supplement.lean` — exports the five supplementary theorems; like `Solution.lean` it publicly imports only `AllRFussCatalan/Defs.lean`, so its statements cannot mention anything from the proof modules.

The five computational modules (`RatQ` through `ColumnsK1ToK8`, about two thousand declarations) are fully constructive: they use no axiom other than `propext`. `Classical.choice` and `Quot.sound` enter the exported theorems only through Lean's core `Rat` on the public side. This is checked mechanically (below).

## Building and Checking

Requires Lean `v4.36.0` (installed via `elan`, pinned in `lean-toolchain`; zero external Lake packages to fetch) and, for the last step, any `python3`:

```bash
scripts/check.sh
```

runs, in about three minutes from a clean checkout (plus the one-time toolchain download):

1. `lake build` of `Challenge`, `Solution`, `Supplement` and every proof module;
2. a source scan for `sorry`, `native_decide`, `axiom`, `opaque`, `unsafe`, `set_option`;
3. a textual check that `Challenge.lean` stays within 300 lines, that its definitions coincide with `AllRFussCatalan/Defs.lean`, and that the theorem lists of `Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml` agree;
4. `scripts/CheckStatements.lean`: every challenge statement, and every definition it depends on, is the *same elaborated term* in `Challenge` and in `Solution`; every supplementary statement refers only to definitions of `Challenge`; each proof uses only the three permitted axioms; the computational modules use only `propext`;
5. `lake env leanchecker --fresh` on `Solution` and on `Supplement`, an independent kernel replay of both and all their imports;
6. `python3 verification/verify.py`, the exact-arithmetic cross-check described above.

`scripts/check.sh --quick` skips step 5. The same script runs on every push and pull request via `.github/workflows/ci.yml`. Palomar's preflight (`.github/workflows/palomar-preflight.yml`) additionally runs `leanprover/comparator` on the twelve challenge theorems and replays the build in two external kernels.

## Licence

Released under the Apache-2.0 licence. See `LICENSE`.
