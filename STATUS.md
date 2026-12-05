# Status

Living status of the formalization. Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0`.

## Assumptions

The two lemmas the paper quotes from the AMM manuscript without proof are explicit hypotheses
of the main theorems (no `axiom` declarations anywhere):

| Hypothesis | Paper | Where stated | Used in |
|---|---|---|---|
| `AMM.RoundingLemma` | Lemma 3.1 (AMM Lemma 2.2) | `BourgainL1/Statements.lean` | §7 (`Rounding.lean`) |
| `AMM.PackingLemma` | Lemma 3.2 (AMM Lemma 3.1) | `BourgainL1/Statements.lean` | §6 (`Packing.lean`, `Sampling.lean`) |

## Progress by section

| Part of the paper | Lean file | State |
|---|---|---|
| Definitions, statements | `Basic.lean`, `Statements.lean`, `Main.lean` | done |
| §2 Theorem 1.2 ⟹ Theorem 1.1 | `Deduction.lean` | done (no hypotheses) |
| Lemma 3.2 in the form used in §6 | `Packing.lean` | done (from `AMM.PackingLemma`) |
| Integration by parts (§5 tails, App. A) | `IBP.lean` | done |
| Lemma 3.3 (App. A) | `StationaryIntegral.lean` | in progress |
| Lemma 3.4 (App. A), Poisson-summation estimates | `StationarySum.lean` | in progress |
| §4 Lemma 4.1 | `Model.lean` | in progress |
| §5 Proposition 5.1 | `AuxPoly.lean` | in progress |
| §6 Proposition 6.1 | `Sampling.lean` | in progress |
| §7 proof of Theorem 1.2 | `Rounding.lean` | done (given §5, §6) |

## Remaining `sorry`

Each remaining `sorry` is an interface statement being proved:

* `stationary_phase_integral` (Lemma 3.3) — blocks Lemma 3.4 and §5;
* `hasSum_fourier_of_support`, `tendsto_riemannSum`, `tendsto_sum_mul_e_of_not_int`,
  `stationary_phase_sum` (Lemma 3.4) — block §5 and §6;
* `exists_model` (Lemma 4.1) — blocks §5;
* `exists_auxPoly` (Proposition 5.1) — blocks §6, §7;
* `sampling` (Proposition 6.1) — blocks §7.

## Deviations from the paper (mathematically equivalent)

* `L²` norms of trigonometric polynomials are expressed through their coefficients
  (Parseval), e.g. `‖F‖₂² = ∑_a |F̂(a)|²`.
* §5: the truncated polynomial `T_B` is defined directly by its coefficients and compared with
  `G` pointwise through one-dimensional Fourier series (`hasSum_fourier_of_support`), instead of
  using the multi-dimensional Fourier series of `G`; the tail bound needs only two integrations by
  parts (instead of `D + 1`), because the product of the `D` one-dimensional Fourier series is
  controlled by a telescoping estimate.
* Lemma 3.3 is stated with an explicit error `C/(T√T)` valid for all `T > 0`; Lemma 3.4 with an
  error `C/N` valid for all `N ≥ 1`.
