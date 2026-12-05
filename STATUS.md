# Status

**Complete.** Every result of the paper needed for Theorems 1.1 and 1.2 is formalized and
proved. There is no `sorry`, `admit`, `native_decide` or custom `axiom` anywhere in the
project. Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0`.

## Assumptions

The two lemmas that the paper quotes from the AMM manuscript without proof are explicit
hypotheses of the main theorems. They are not declared as axioms:

| Hypothesis | Paper | Where stated | Used in |
|---|---|---|---|
| `AMM.RoundingLemma` | Lemma 3.1 (AMM Lemma 2.2, partial colouring) | `BourgainL1/Statements.lean` | §7 (`Rounding.lean`), only for Theorem 1.2 |
| `AMM.PackingLemma` | Lemma 3.2 (AMM Lemma 3.1, Pippenger–Spencer) | `BourgainL1/Statements.lean` | §6 (`Packing.lean`, `Sampling.lean`) |

`#print axioms` (see `scripts/PrintAxioms.lean`) reports `[propext, Classical.choice, Quot.sound]`
for `thm_negative`, `thm_biased`, `thm_biased_card`, `thm_negative_of_packing` and
`beta_tendsto_one_of_biasedFlatness`.

## Progress by section

| Part of the paper | Lean file | State |
|---|---|---|
| Definitions, statements of Theorems 1.1, 1.2, Lemmas 3.1, 3.2 | `Basic.lean`, `Statements.lean`, `Main.lean` | done |
| §2: Theorem 1.2 ⟹ Theorem 1.1 | `Deduction.lean` | done (no hypotheses) |
| Lemma 3.3 (proved in App. A) | `StationaryIntegral.lean` | done |
| Lemma 3.4 (proved in App. A), Poisson-summation estimates | `StationarySum.lean` | done |
| Integration by parts (§5 "Tails", App. A) | `IBP.lean` | done |
| §4 Lemma 4.1 (a)–(e) | `Model.lean` | done |
| §5 Proposition 5.1 | `AuxPoly.lean` | done |
| Lemma 3.2 in the form used in §6 | `Packing.lean` | done (from `AMM.PackingLemma`) |
| §6 Proposition 6.1 | `Sampling.lean` | done |
| §7 proof of Theorem 1.2 | `Rounding.lean` | done (from `AMM.RoundingLemma`) |
| Theorem 1.1 from Lemma 3.2 alone | `NegativeViaPacking.lean` | done (extra) |
| Bump functions, real inequalities | `Bump.lean`, `RealAux.lean` | done |

## Remaining `sorry`

None.

## Not formalized (not needed for the main theorems)

* Proposition 2.1 (density cap `‖X_S‖₁ ≤ √(1-ρ_S) + √n(1+log N)/N`), which shows that the
  constant `√(1-ρ)` is optimal;
* the remark on autocorrelations (equation (2.2));
* the remarks of Section 8.

See `FINAL_REPORT.md` for details.
