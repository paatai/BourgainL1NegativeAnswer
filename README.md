# Bourgain L¹ Negative Answer — Lean 4 Formalization

Lean 4 / Mathlib formalization of the main theorems of

> *A negative answer to a question of Bourgain on L¹ norms of exponential sums*
> Curated by Paata Ivanisvili, 28 November 2026 (Vibe proofs #36).
> Sources: `paper/bourgain_negative_answer.tex` (canonical), `paper/bourgain_negative_answer.pdf`,
> `paper/bourgain_negative_answer_two_page_proof.pdf`.

**Status: complete and unconditional.** Theorems 1.1 and 1.2 are proved with no hypotheses,
including the two lemmas the paper quotes from AMM. There is no `sorry`, `admit`,
`native_decide` or custom `axiom`. See `FINAL_REPORT.md` and `STATUS.md`.

## What is formalized

Notation: `e(x) = exp(2πix)`, `P_S(θ) = ∑_{s∈S} e(sθ)`, `X_S = |S|^{-1/2} P_S`, and
`β_n = sup_{|S| = n} ‖X_S‖_{L¹(𝕋)}`. The torus `𝕋 = ℝ/ℤ` with Lebesgue probability measure is
represented by `[0,1]`, so `∫_𝕋 f = ∫_0^1 f`.

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1 (`thm:negative`): `lim β_n = 1`; no `ε > 0` with `‖X_S‖₁ ≤ 1 - ε` for all `|S| ≥ 2` | `BourgainL1.thm_negative` | `BourgainL1/Main.lean` |
| Theorem 1.2 (`thm:biased`): biased flatness | `BourgainL1.thm_biased`, `BourgainL1.thm_biased_card` | `BourgainL1/Main.lean` |
| Theorem 1.1 without Lemma 3.1 (extra) | `BourgainL1.thm_negative_of_packing` | `BourgainL1/Main.lean`, `BourgainL1/NegativeViaPacking.lean` |
| §2: Theorem 1.2 ⟹ Theorem 1.1 | `beta_tendsto_one_of_biasedFlatness` | `BourgainL1/Deduction.lean` |
| Lemma 3.1 (rounding; quoted from AMM, Lemma 2.2) | `AMM.roundingLemma_holds` | `BourgainL1/AMMLemmas.lean`, `BourgainL1/AMM/` |
| Lemma 3.2 (packing; quoted from AMM, Lemma 3.1) | `AMM.packingLemma_holds` | `BourgainL1/AMMLemmas.lean`, `BourgainL1/AMM/` |
| Lemma 3.3 (stationary phase, integral; Appendix A) | `stationary_phase_integral` | `BourgainL1/StationaryIntegral.lean` |
| Lemma 3.4 (stationary phase, sums; Appendix A) | `stationary_phase_sum` | `BourgainL1/StationarySum.lean` |
| Integration by parts used in §5 and Appendix A | `norm_integral_mul_e_quadratic_le` | `BourgainL1/IBP.lean` |
| Lemma 4.1 (model polynomial) | `Model.lemma_model`, `exists_model` | `BourgainL1/Model.lean` |
| Proposition 5.1 (auxiliary polynomial) | `exists_auxPoly` | `BourgainL1/AuxPoly.lean` |
| Lemma 3.2 in the form used in §6 | `packing_symm` | `BourgainL1/Packing.lean` |
| Proposition 6.1 (sampling) | `sampling` | `BourgainL1/Sampling.lean` |
| §7 (rounding, proof of Theorem 1.2) | `biasedFlatness_holds` | `BourgainL1/Rounding.lean` |

The statements of the main theorems use only the definitions in `BourgainL1/Basic.lean` and
`BourgainL1/Statements.lean` (`e`, `expSum`, `normalizedL1Norm`, `beta`, `balancedSum`).

## The two lemmas quoted from AMM

The paper quotes two lemmas from the AMM manuscript (OpenAI, *Asymptotically minimal maxima of
real Littlewood polynomials*, 23 September 2026) without proof. Both are stated verbatim, as
`Prop`s, in `BourgainL1/Statements.lean` (`AMM.RoundingLemma`, `AMM.PackingLemma`) and proved
exactly as stated in `BourgainL1/AMMLemmas.lean`:

* **Lemma 3.1 (rounding, AMM Lemma 2.2)**, with the absolute constant `C = 196608`: entropy
  partial colouring (Beck–Spencer), dyadic rounding that does not increase the defect mass, and a
  grid-to-circle bound;
* **Lemma 3.2 (packing, AMM Lemma 3.1)**: AMM's random finite-field slot hypergraph and an
  almost-perfect matching obtained by a Rödl-nibble argument.

The proofs in `BourgainL1/AMM/` are adapted from the Lean formalization of AMM in
https://github.com/openai/math and are used under the Apache License, Version 2.0 (see
`THIRD_PARTY_NOTICES.md` and `LICENSES/Apache-2.0.txt`).

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for the main
theorems and for both lemmas.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`leanprover/lean4:v4.36.0`)
and Mathlib (`v4.36.0`) are pinned in `lean-toolchain` and `lakefile.toml`.

```bash
lake exe cache get   # download prebuilt Mathlib
lake build
lake env lean scripts/PrintAxioms.lean   # axioms of the main theorems
```

## Privacy

Keep this repository **private**.
