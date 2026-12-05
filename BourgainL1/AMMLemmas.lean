import BourgainL1.Statements
import BourgainL1.AMM.Rounding
import BourgainL1.AMM.IntervalPacking

/-!
# Lemmas 3.1 and 3.2 of the paper (AMM Lemmas 2.2 and 3.1) are proved

The paper quotes two lemmas from *Asymptotically minimal maxima of real Littlewood polynomials*
(AMM, September 2026) without proof. Their statements are `AMM.RoundingLemma` and
`AMM.PackingLemma` in `BourgainL1/Statements.lean`. Here we prove them, deriving them from the
Lean formalization of AMM in `BourgainL1/AMM/` (adapted from https://github.com/openai/math,
Apache License 2.0):

* `AMM.roundingLemma_holds` from `defect_rounding` (AMM Lemma 2.2, proved there by the entropy
  partial-colouring method of Beck and Spencer, dyadic rounding and a grid-to-circle estimate),
  with the absolute constant `C = 196608`;
* `AMM.packingLemma_holds` from `signed_interval_packing` (AMM Lemma 3.1, proved there with the
  random finite-field slot hypergraph of AMM §3 and an almost-perfect matching obtained by a
  Rödl-nibble argument, which replaces the Pippenger–Spencer theorem).
-/

open Complex Real Finset

noncomputable section

namespace BourgainL1

private lemma amm_e_pow (t : ℝ) (k : ℕ) : (e t) ^ k = e (k * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← e_add]
    congr 1; push_cast; ring

/-- **Lemma 3.1 of the paper (AMM, Lemma 2.2)**, with the absolute constant `C = 196608`. -/
theorem AMM.roundingLemma_holds : AMM.RoundingLemma := by
  refine ⟨196608, fun N hN X hX => ?_⟩
  obtain ⟨ε, hε, hbound⟩ :=
    AMMProof.AsymptoticallyMinimalLittlewood.defect_rounding hN X hX
  refine ⟨ε, fun k => (hε k).symm, fun t => ?_⟩
  have h := hbound (e t) (norm_e t)
  have hdiff : AMMProof.AsymptoticallyMinimalLittlewood.littlewoodValue ε (e t) -
      AMMProof.AsymptoticallyMinimalLittlewood.littlewoodValue X (e t) =
      ∑ k : Fin N, ((ε k - X k : ℝ) : ℂ) * e ((k : ℕ) * t) := by
    unfold AMMProof.AsymptoticallyMinimalLittlewood.littlewoodValue
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [amm_e_pow]; push_cast; ring
  have hmu : AMMProof.AsymptoticallyMinimalLittlewood.defectMass X = AMM.mu X := by
    unfold AMMProof.AsymptoticallyMinimalLittlewood.defectMass AMM.mu; ring
  rw [hdiff, hmu] at h
  exact h

/-- **Lemma 3.2 of the paper (AMM, Lemma 3.1)**, signed interval packing. -/
theorem AMM.packingLemma_holds : AMM.PackingLemma := by
  intro m r _ hr a ha hnp w hw hs
  have ha' : ∀ j, (fun k => (a j k : ℚ)) ≠ 0 := by
    intro j hj
    apply ha j
    funext k
    have := congrFun hj k
    simpa using this
  have hnp' : ∀ j l, j ≠ l → ∀ c : ℚ, (fun k => (a l k : ℚ)) ≠ c • (fun k => (a j k : ℚ)) := by
    intro j l hjl c hc
    apply hnp l j (Ne.symm hjl)
    refine ⟨(c : ℝ), fun k => ?_⟩
    have := congrFun hc k
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact_mod_cast this
  obtain ⟨H, hH, θ, hdisj⟩ :=
    AMMProof.AsymptoticallyMinimalLittlewood.Packing.signed_interval_packing hr a ha' hnp' w hw hs
  -- a sign `σ ∈ ℤˣ` corresponds to the Boolean `σ = 1`
  let toB : ℤˣ → Bool := fun σ => decide (σ = 1)
  have htoB : Function.Injective toB := by
    intro σ τ h
    rcases Int.units_eq_one_or σ with hσ | hσ <;> rcases Int.units_eq_one_or τ with hτ | hτ <;>
      simp_all [toB]
  have hsigned : ∀ (σ : ℤˣ) (z : UnitAddCircle), ((σ : ℤ) • z) =
      AMMProof.AsymptoticallyMinimalLittlewood.Packing.signedCircle (toB σ) z := by
    intro σ z
    rcases Int.units_eq_one_or σ with hσ | hσ <;>
      simp [hσ, toB, AMMProof.AsymptoticallyMinimalLittlewood.Packing.signedCircle]
  refine ⟨H, hH, θ, fun p q hpq => ?_⟩
  have hne : (toB p.2.2, p.1, p.2.1) ≠ (toB q.2.2, q.1, q.2.1) := by
    intro h
    apply hpq
    obtain ⟨h1, h2, h3⟩ := Prod.mk.inj h |>.imp id Prod.mk.inj
    exact Prod.ext h2 (Prod.ext h3 (htoB h1))
  have h := hdisj (toB p.2.2) (toB q.2.2) p.1 q.1 p.2.1 q.2.1 hne
  show Disjoint (AMM.closedArc (((p.2.2 : ℤˣ) : ℤ) • AMM.dotT (a p.1) (θ p.2.1)) (w p.1 / H))
    (AMM.closedArc (((q.2.2 : ℤˣ) : ℤ) • AMM.dotT (a q.1) (θ q.2.1)) (w q.1 / H))
  rw [hsigned p.2.2, hsigned q.2.2]
  exact h

end BourgainL1
