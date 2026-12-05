# Final report

Lean 4 / Mathlib formalization of *A negative answer to a question of Bourgain on L¹ norms of
exponential sums* (curated by Paata Ivanisvili, 28 November 2026; Vibe proofs #36).

## Result

Both main theorems are stated faithfully and proved **unconditionally**. This includes the two
lemmas that the paper quotes without proof from the AMM manuscript (OpenAI, *Asymptotically
minimal maxima of real Littlewood polynomials*, 23 September 2026; aiXiv:2610.00614): Lemma 3.1
(rounding, AMM Lemma 2.2) and Lemma 3.2 (packing, AMM Lemma 3.1). The project builds with
`lake build`, and there is **no `sorry`, `admit`, `native_decide` or custom `axiom`** anywhere in
the project.

| Paper | Lean theorem | Hypotheses |
|---|---|---|
| Theorem 1.2 (`thm:biased`) | `thm_biased` (`Main.lean`) | none |
| Theorem 1.2, "in particular" `||S| - ρN| ≤ (1+η)√(ρ(1-ρ)N)` | `thm_biased_card` (`Main.lean`) | none |
| Theorem 1.1 (`thm:negative`): `lim β_n = 1` and no uniform `ε` | `thm_negative` (`Main.lean`) | none |
| Theorem 1.1 by a route that does not use Lemma 3.1 | `thm_negative_of_packing` (`Main.lean`) | none |
| §2: Theorem 1.2 ⟹ Theorem 1.1 | `beta_tendsto_one_of_biasedFlatness` (`Deduction.lean`) | Theorem 1.2 as a hypothesis |
| Lemma 3.1 (AMM Lemma 2.2) | `AMM.roundingLemma_holds : AMM.RoundingLemma` (`AMMLemmas.lean`) | none |
| Lemma 3.2 (AMM Lemma 3.1) | `AMM.packingLemma_holds : AMM.PackingLemma` (`AMMLemmas.lean`) | none |

### Axioms

`lake env lean scripts/PrintAxioms.lean`:

```
'BourgainL1.thm_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'BourgainL1.thm_biased' depends on axioms: [propext, Classical.choice, Quot.sound]
'BourgainL1.thm_biased_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'BourgainL1.thm_negative_of_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'BourgainL1.beta_tendsto_one_of_biasedFlatness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BourgainL1.AMM.roundingLemma_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'BourgainL1.AMM.packingLemma_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

In addition, none of the 1253 constants in the `BourgainL1` namespace (including the adapted
AMM files) is an axiom or uses `sorryAx`.

## Statements

`BourgainL1/Basic.lean` and `BourgainL1/Statements.lean`:

* `e x = exp(2πix)`; `expSum S θ = ∑_{s∈S} e(sθ)` (`P_S`);
* `normalizedL1Norm S = (∫_0^1 |P_S(θ)| dθ) / √|S|` (`‖X_S‖_{L¹(𝕋)}`; `𝕋 = ℝ/ℤ` with Lebesgue
  probability measure is represented by `[0,1]`);
* `beta n = ⨆ S : {S : Finset ℤ // S.card = n}, normalizedL1Norm S` (`β_n`; the family is
  nonempty and bounded by `1`, both proved);
* `balancedSum N S ρ t = ∑_{k<N} (1_S(k) - ρ) e(kt)`;
* `AMM.RoundingLemma`, `AMM.PackingLemma`: Lemmas 3.1 and 3.2 verbatim. In Lemma 3.2 the arcs are
  `AMM.closedArc ξ ℓ = {ξ + x mod 1 : |x| ≤ ℓ/2} ⊂ UnitAddCircle`, the points `θ_h ∈ 𝕋^m`, and
  the signs `σ ∈ ℤˣ = {±1}`.

```lean
theorem thm_biased :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ ∀ t : ℝ,
        ‖∑ k ∈ Finset.range N, (((if k ∈ S then 1 else 0 : ℝ) - ρ : ℝ) : ℂ) * e (k * t)‖
          ≤ (1 + η) * Real.sqrt (ρ * (1 - ρ) * N)

theorem thm_negative :
    Tendsto beta atTop (𝓝 1) ∧
      ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ S : Finset ℤ, 2 ≤ S.card → normalizedL1Norm S ≤ 1 - ε
```

## Lemmas 3.1 and 3.2

**Statements.** Both lemmas are proved exactly as stated in `BourgainL1/Statements.lean`, which
transcribes the paper. No reformulation was needed. The bridge in `BourgainL1/AMMLemmas.lean`
only translates notation:

* in Lemma 3.1, `∑ ε_k z^k` at `z = e(t)` becomes `∑ ε_k e(kt)`, `defectMass` is our `AMM.mu`,
  and the absolute constant is `C = 196608`;
* in Lemma 3.2, a sign `σ ∈ ℤˣ` corresponds to a Boolean, `z ↦ ±z` to `σ • z`, and the
  hypothesis "pairwise nonparallel over ℝ" implies the "no rational multiple" form used in the
  source. The extra hypothesis `m ≥ 1` of our statement is not used.

**Proofs.** The proofs are adapted from the Lean formalization of AMM in
https://github.com/openai/math (directory `lean/OAI/Analysis/Littlewood/`, Apache License 2.0;
see `THIRD_PARTY_NOTICES.md` and `LICENSES/Apache-2.0.txt`). Twelve files were taken over in
`BourgainL1/AMM/`. Their imports were reduced to the files actually used and their outer
namespace was renamed; two small changes were needed for Lean v4.36.0 / Mathlib v4.36.0. The
mathematics is that of AMM, with two of AMM's cited inputs replaced by self-contained arguments:

* **Lemma 3.1 (rounding, AMM §6)**, in `AMM/Rounding.lean`:
  * Hoeffding-type exponential bounds for random signings;
  * the classical entropy (pigeonhole) partial colouring of Beck and Spencer, which replaces the
    Lovett–Meka theorem cited in AMM, iterated to a full signing with a
    `√(n log(16m/n))` discrepancy bound;
  * the dyadic rounding of AMM §6.2, where reversing all signs at a scale keeps the defect mass
    from increasing;
  * a grid-to-circle bound for polynomials of degree `< N` on `20N` equally spaced points.
* **Lemma 3.2 (packing, AMM §3)**, in `AMM/Chunks.lean` through `AMM/IntervalPacking.lean`:
  * AMM's construction of odd slot lengths, random chunk shifts and orientations;
  * the finite-field slot hypergraph, with degrees concentrated by first and second moments and
    atypical vertices deleted;
  * an almost-perfect matching from a Rödl-nibble argument under a codegree condition that this
    hypergraph satisfies (`AMM/Nibble.lean`, `AMM/Matching.lean`). This replaces the
    Pippenger–Spencer theorem cited in AMM.

## What is proved, section by section

| Paper | File | Main declarations |
|---|---|---|
| §2 | `Deduction.lean` | `beta_tendsto_one_of_biasedFlatness`, `not_exists_uniform_bound_of_tendsto`, `beta_le_one` |
| Lemma 3.1 | `AMM/Rounding.lean`, `AMMLemmas.lean` | `defect_rounding`, `AMM.roundingLemma_holds` |
| Lemma 3.2 | `AMM/*.lean`, `AMMLemmas.lean` | `signed_interval_packing`, `AMM.packingLemma_holds` |
| Lemma 3.3 (App. A) | `StationaryIntegral.lean` | `stationary_phase_integral` |
| Lemma 3.4 (App. A) | `StationarySum.lean` | `stationary_phase_sum`, `hasSum_fourier_of_support`, `tendsto_riemannSum`, `tendsto_sum_mul_e_of_not_int` |
| integration by parts | `IBP.lean` | `norm_integral_mul_e_quadratic_le` |
| §4, Lemma 4.1 | `Model.lean` | `Model.lemma_model` ((a)–(e)), `exists_model` |
| §5, Proposition 5.1 | `AuxPoly.lean` | `AuxPoly` (structure), `exists_auxPoly` |
| Lemma 3.2 as used in §6 | `Packing.lean` | `packing_symm` |
| §6, Proposition 6.1 | `Sampling.lean` | `sampling` |
| §7 | `Rounding.lean` | `biasedFlatness_holds` |
| extra | `NegativeViaPacking.lean` | `beta_tendsto_one_of_packing`, `eventually_beta_gt_of_sets` |

Notes on the formal versions:

* **Lemma 3.3** is proved as in Appendix A: a Gaussian regularization `a = ε - iTb`, Fourier
  inversion for `g` viewed as a Schwartz function, Fubini, the complex Gaussian integral, and
  dominated convergence as `ε → 0⁺`. It gives the explicit error `C/(T√T)` for every `T > 0`,
  uniformly in `u`, with `C = π ∫ ξ² |ĝ(ξ)| dξ / |b|^{3/2}`.
* **Lemma 3.4** is proved as in Appendix A: Mathlib's Poisson summation for Schwartz functions,
  two integrations by parts for `|ℓ| > L`, and Lemma 3.3 for `|ℓ| ≤ L`. The error `C/N` holds for
  every `N ≥ 1`, uniformly for `b` in a compact set.
* **Lemma 4.1** is formalized with trigonometric polynomials as `AddMonoidAlgebra ℝ (Fin j → ℤ)`;
  evaluation is an algebra homomorphism to `ℂ`. Items (a)–(e) are proved, including the integral
  forms `∫_{[0,1]^j} F_j = 0` and `V_j = ∫_{[0,1]^j} F_j²`.
* **Proposition 5.1**: `L²` norms of trigonometric polynomials are their coefficient energies
  (Parseval). The truncated polynomial `T_B` is defined by its coefficients
  `c_s ∏_j I_{s,j}(u_j)` and compared with `G` pointwise through one-dimensional Fourier series.
  This avoids multi-dimensional Fourier series of `G`.
* **Proposition 6.1** is proved as in the paper, using the packing lemma, Lemma 3.4 for every
  pair `(a,h)`, and the three cases of the energy computation.
* **§7** is proved as in the paper (modification (M4)).

## Gaps in the paper and repairs

No mathematical gap was found. The places where the formalization had to make an implicit step
explicit, or chose a slightly different argument, are listed below.

1. **Theorem 1.1 does not need Lemma 3.1.** The `L¹` statement only needs the `L²` size of the
   rounding error. Nearest rounding `S = {k : ρ + X_k > 1/2}` of the vectors of Proposition 6.1
   gives `∑ (1_S(k) - u_k)² ≤ 2 ∑ u_k(1-u_k) = O(δ) N`. A generic version of the §2 argument
   (`eventually_beta_gt_of_sets`) then gives `lim β_n = 1` (`thm_negative_of_packing`). This is
   the idea of Claim 2 in the two-page proof
   `paper/bourgain_negative_answer_two_page_proof.pdf`. The paper's own route,
   Theorem 1.2 ⟹ Theorem 1.1, is also formalized (`thm_negative`).
2. **§5, "Tails" and Step 3.** The paper uses the absolutely convergent multi-dimensional Fourier
   series of `G` and `D + 1` integrations by parts. The formalization writes
   `G(y,z) = ∑_s c_s e(s·y) ∏_j h_{s,j}(z_j)`, expands each `h_{s,j}` in its one-dimensional
   Fourier series (Poisson summation, `hasSum_fourier_of_support`), and bounds
   `|∏ h - ∏ H| ≤ ∑_j τ_j (1 + τ)^{D-1}` by telescoping. Two integrations by parts then suffice:
   they give `|I_b(w)| ≤ K/w²` for `|w| > B|b|/2`, uniformly in `B`, so the tails
   `τ_{s,j} = ∑_{|w| > B|s·b_j|/2} |I_{s,j}(w)|` tend to `0` as `B → ∞`. The energy bound uses
   one-dimensional orthogonality on `[-1/2, 1/2]` together with `|H|² ≥ |h|² - 2τ`, instead of
   `‖T_B‖₂ ≥ ‖G‖₂ - ‖G - T_B‖_∞`.
3. **Lemma 3.1, the constant `C`.** §7 needs `C ≥ 0`. It is replaced by `max C 0`, which keeps
   the lemma true (the proved constant is `196608`).
4. **Lemma 4.1(c).** The induction uses that `x ↦ x - x²/2` is increasing on `[0,1]`, instead of
   dividing by `e_j`. This avoids the case `e_j = 0`.
5. **§6.** The case `a ≠ a'`, `λ_a = λ_{a'}` of the energy computation (summation by parts in the
   paper) and the Riemann sums are proved by Poisson summation and integration by parts. The
   realness of `F` is used through `F² = F·F̄`, so no symmetry `F̂(-a) = conj F̂(a)` is needed.
6. **Lemma 3.4.** The far terms are bounded by `O(N⁻¹)` rather than `O(N^{-3/2})`, which is
   enough.
7. **Lemmas 3.1 and 3.2.** As in the Lean formalization of AMM that was adapted, the cited
   Lovett–Meka theorem is replaced by the entropy partial colouring, and the cited
   Pippenger–Spencer theorem by a Rödl-nibble almost-perfect matching (see above).

## Not formalized

These items are not needed for Theorems 1.1 and 1.2:

* Proposition 2.1 (density cap) and the resulting optimality of `√(1-ρ)`;
* the autocorrelation remark (2.2);
* the remarks of Section 8.

## Build

```bash
# requires elan (https://github.com/leanprover/elan)
lake exe cache get        # prebuilt Mathlib v4.36.0
lake build                # builds BourgainL1 (about one minute after the cache)
lake env lean scripts/PrintAxioms.lean
```

## Files

| File | Lines | Content |
|---|---:|---|
| `BourgainL1/Basic.lean` | 210 | `e`, `expSum`, `dotZ`, orthogonality and Parseval on `[0,1]`, Cauchy–Schwarz |
| `BourgainL1/Statements.lean` | 83 | `normalizedL1Norm`, `beta`, `balancedSum`, `BiasedFlatness`, `AMM.RoundingLemma`, `AMM.PackingLemma` |
| `BourgainL1/Main.lean` | 73 | main theorems |
| `BourgainL1/Deduction.lean` | 393 | §2: Theorem 1.2 ⟹ Theorem 1.1 |
| `BourgainL1/AMMLemmas.lean` | 95 | Lemmas 3.1 and 3.2 in the paper's form |
| `BourgainL1/AMM/*.lean` (12 files) | 5593 | proofs of Lemmas 3.1 and 3.2 (adapted, Apache-2.0) |
| `BourgainL1/StationaryIntegral.lean` | 348 | Lemma 3.3 (Appendix A) |
| `BourgainL1/IBP.lean` | 272 | two integrations by parts against a non-stationary quadratic phase |
| `BourgainL1/StationarySum.lean` | 434 | Lemma 3.4 (Appendix A); Poisson-summation estimates |
| `BourgainL1/Model.lean` | 907 | §4: Lemma 4.1 |
| `BourgainL1/AuxPoly.lean` | 1264 | §5: Proposition 5.1 |
| `BourgainL1/Packing.lean` | 190 | Lemma 3.2 in the form used in §6 |
| `BourgainL1/Sampling.lean` | 644 | §6: Proposition 6.1 |
| `BourgainL1/Rounding.lean` | 270 | §7: proof of Theorem 1.2 |
| `BourgainL1/NegativeViaPacking.lean` | 472 | Theorem 1.1 without Lemma 3.1 |
| `BourgainL1/Bump.lean` | 50 | smooth bump functions on `ℝ` |
| `BourgainL1/RealAux.lean` | 83 | elementary real inequalities for §7 |
| total | 11381 | |

The formalization was produced with machine assistance; every proof is checked by Lean.
