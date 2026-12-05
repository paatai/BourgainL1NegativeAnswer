# Status

**Complete and unconditional.** Theorems 1.1 and 1.2 of the paper, and the two lemmas that the
paper quotes from the AMM manuscript (Lemmas 3.1 and 3.2), are formalized and proved. There is
no `sorry`, `admit`, `native_decide` or custom `axiom` anywhere in the project. Toolchain: Lean
`v4.36.0`, Mathlib `v4.36.0`.

`#print axioms` (see `scripts/PrintAxioms.lean`) reports `[propext, Classical.choice, Quot.sound]`
for `thm_negative`, `thm_biased`, `thm_biased_card`, `thm_negative_of_packing`,
`beta_tendsto_one_of_biasedFlatness`, `AMM.roundingLemma_holds` and `AMM.packingLemma_holds`.

## The two lemmas quoted from AMM

| Lemma | Statement (`Statements.lean`) | Proof | Source |
|---|---|---|---|
| Lemma 3.1 (AMM Lemma 2.2, rounding) | `AMM.RoundingLemma` | `AMM.roundingLemma_holds` (`AMMLemmas.lean`), constant `C = 196608` | `BourgainL1/AMM/Rounding.lean` |
| Lemma 3.2 (AMM Lemma 3.1, packing) | `AMM.PackingLemma` | `AMM.packingLemma_holds` (`AMMLemmas.lean`) | `BourgainL1/AMM/IntervalPacking.lean` and the files it imports |

The statements are proved exactly as stated; no reformulation was needed. The files in
`BourgainL1/AMM/` are adapted from the Apache-2.0 Lean formalization of AMM in
https://github.com/openai/math; see `THIRD_PARTY_NOTICES.md`.

## Progress by section

| Part of the paper | Lean file | State |
|---|---|---|
| Definitions, statements of Theorems 1.1, 1.2, Lemmas 3.1, 3.2 | `Basic.lean`, `Statements.lean`, `Main.lean` | done |
| §2: Theorem 1.2 ⟹ Theorem 1.1 | `Deduction.lean` | done |
| Lemma 3.1 (quoted from AMM) | `AMM/Rounding.lean`, `AMMLemmas.lean` | done |
| Lemma 3.2 (quoted from AMM) | `AMM/*.lean`, `AMMLemmas.lean` | done |
| Lemma 3.3 (proved in App. A) | `StationaryIntegral.lean` | done |
| Lemma 3.4 (proved in App. A), Poisson-summation estimates | `StationarySum.lean` | done |
| Integration by parts (§5 "Tails", App. A) | `IBP.lean` | done |
| §4 Lemma 4.1 (a)–(e) | `Model.lean` | done |
| §5 Proposition 5.1 | `AuxPoly.lean` | done |
| Lemma 3.2 in the form used in §6 | `Packing.lean` | done |
| §6 Proposition 6.1 | `Sampling.lean` | done |
| §7 proof of Theorem 1.2 | `Rounding.lean` | done |
| Theorem 1.1 without Lemma 3.1 | `NegativeViaPacking.lean` | done (extra) |
| Bump functions, real inequalities | `Bump.lean`, `RealAux.lean` | done |

## Remaining `sorry`

None.

## Not formalized (not needed for the main theorems)

* Proposition 2.1 (density cap `‖X_S‖₁ ≤ √(1-ρ_S) + √n(1+log N)/N`), which shows that the
  constant `√(1-ρ)` is optimal;
* the remark on autocorrelations (equation (2.2));
* the remarks of Section 8.

See `FINAL_REPORT.md` for details.
