import BourgainL1.AMMLemmas

/-!
# The packing lemma in the form used in Section 6

From Lemma 3.2 (`AMM.packingLemma_holds`, applied to representatives `a_1, …, a_r` of `A/±`) we obtain
points `θ_1, …, θ_H` (given by real lifts) such that the arcs `I(a·θ_h, |λ_a|/H)`, `a ∈ A`,
`1 ≤ h ≤ H`, are pairwise disjoint, stated concretely in terms of real representatives.

The representatives are `A⁺ = {a ∈ A : λ_a > 0}`; since `λ_{-a} = -λ_a ≠ 0` and `A = -A`,
`A = A⁺ ⊔ (-A⁺)`, so `2 ∑_{a ∈ A⁺} |λ_a| = ∑_{a ∈ A} |λ_a| < 1`.
-/

open Complex Real Finset

noncomputable section

namespace BourgainL1

private lemma pk_coe_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : UnitAddCircle) = ∑ i ∈ s, ((f i : ℝ) : UnitAddCircle) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddCircle.coe_add, ih]

private lemma pk_coe_int (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]; exact ⟨n, by simp⟩

private lemma pk_dotZ_zsmul {ι : Type*} [Fintype ι] (n : ℤ) (s : ι → ℤ) (y : ι → ℝ) :
    dotZ (n • s) y = n * dotZ s y := by
  simp only [dotZ, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma pk_units_cases (σ : ℤˣ) : (σ : ℤ) = 1 ∨ (σ : ℤ) = -1 := by
  rcases Int.units_eq_one_or σ with h | h <;> simp [h]

/-- Lemma 3.2 applied with weights `w = |λ_a|` (where `λ_a = a · v`). -/
theorem packing_symm {ι : Type} [Fintype ι] {A : Finset (ι → ℤ)}
    (hA0 : (0 : ι → ℤ) ∉ A) (hAneg : ∀ a ∈ A, -a ∈ A)
    (hApar : ∀ a ∈ A, ∀ a' ∈ A, AMM.Parallel a a' → a = a' ∨ a = -a')
    (hA2 : ∃ a ∈ A, ∃ a' ∈ A, ¬ AMM.Parallel a a')
    {v : ι → ℝ} (hv : ∀ a ∈ A, dotZ a v ≠ 0) (hsum : ∑ a ∈ A, |dotZ a v| < 1) :
    ∃ H : ℕ, 1 ≤ H ∧ ∃ θ : Fin H → ι → ℝ,
      ∀ a ∈ A, ∀ a' ∈ A, ∀ h h' : Fin H, ∀ x x' : ℝ,
        |x| ≤ |dotZ a v| / (2 * H) → |x'| ≤ |dotZ a' v| / (2 * H) →
        (∃ n : ℤ, dotZ a (θ h) + x = dotZ a' (θ h') + x' + n) → a = a' ∧ h = h' := by
  classical
  -- the positive half `A⁺` and its enumeration
  obtain ⟨Ap, hAp⟩ : ∃ s : Finset (ι → ℤ), s = A.filter fun a => 0 < dotZ a v := ⟨_, rfl⟩
  have hmemAp : ∀ a, a ∈ Ap ↔ a ∈ A ∧ 0 < dotZ a v := fun a => by rw [hAp, Finset.mem_filter]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = Ap.card := ⟨_, rfl⟩
  let eA : Fin r ≃ {a // a ∈ Ap} := (hr ▸ Ap.equivFin).symm
  let aR : Fin r → ι → ℤ := fun i => (eA i).1
  have haR_Ap : ∀ i, aR i ∈ Ap := fun i => (eA i).2
  have haR_A : ∀ i, aR i ∈ A := fun i => ((hmemAp _).1 (haR_Ap i)).1
  have haR_pos : ∀ i, 0 < dotZ (aR i) v := fun i => ((hmemAp _).1 (haR_Ap i)).2
  have haR_eA : ∀ (a : ι → ℤ) (ha : a ∈ Ap), aR (eA.symm ⟨a, ha⟩) = a := fun a ha => by
    simp only [aR, Equiv.apply_symm_apply]
  -- every `a ∈ A` is `± aR i`
  have hrep : ∀ a ∈ A, ∃ i : Fin r, ∃ σ : ℤˣ, a = ((σ : ℤˣ) : ℤ) • aR i := by
    intro a ha
    rcases lt_or_gt_of_ne (hv a ha) with hneg | hpos
    · have hna : -a ∈ Ap := (hmemAp _).2 ⟨hAneg a ha, by rw [dotZ_neg_left]; linarith⟩
      refine ⟨eA.symm ⟨-a, hna⟩, -1, ?_⟩
      rw [haR_eA]; simp
    · have hpa : a ∈ Ap := (hmemAp _).2 ⟨ha, hpos⟩
      refine ⟨eA.symm ⟨a, hpa⟩, 1, ?_⟩
      rw [haR_eA]; simp
  -- transport to `Fin m`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Fintype.card ι := ⟨_, rfl⟩
  let eι : ι ≃ Fin m := hm ▸ Fintype.equivFin ι
  let aT : Fin r → Fin m → ℤ := fun i j => aR i (eι.symm j)
  -- hypotheses of the packing lemma
  have hm1 : 1 ≤ m := by
    obtain ⟨a, ha, -⟩ := hA2
    have hne : a ≠ 0 := fun h => hA0 (h ▸ ha)
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    rw [hm]; exact Fintype.card_pos_iff.2 ⟨k⟩
  have hr2 : 2 ≤ r := by
    obtain ⟨a, ha, a', ha', hnp⟩ := hA2
    obtain ⟨i, σ, rfl⟩ := hrep a ha
    obtain ⟨i', σ', rfl⟩ := hrep a' ha'
    have hii : i ≠ i' := by
      rintro rfl
      apply hnp
      refine ⟨(σ : ℤ) * (σ' : ℤ), fun k => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
      rcases pk_units_cases σ with h | h <;> rcases pk_units_cases σ' with h' | h' <;>
        simp [h, h']
    by_contra hlt
    push Not at hlt
    apply hii
    ext; omega
  have haT0 : ∀ i, aT i ≠ 0 := by
    intro i h
    apply hA0
    have : aR i = 0 := by
      funext k
      have := congrFun h (eι k)
      simpa [aT] using this
    rw [← this]; exact haR_A i
  have haTpar : ∀ i j, i ≠ j → ¬ AMM.Parallel (aT i) (aT j) := by
    intro i j hij ⟨t, ht⟩
    have hpar : AMM.Parallel (aR i) (aR j) := ⟨t, fun k => by simpa [aT] using ht (eι k)⟩
    rcases hApar _ (haR_A i) _ (haR_A j) hpar with h | h
    · exact hij (eA.injective (Subtype.ext h))
    · have h1 := haR_pos i
      rw [h, dotZ_neg_left] at h1
      linarith [haR_pos j]
  set w : Fin r → ℝ := fun i => |dotZ (aR i) v| with hw
  have hw0 : ∀ i, 0 < w i := fun i => abs_pos.2 (haR_pos i).ne'
  have hwsum : 2 * ∑ i, w i < 1 := by
    have h1 : ∑ i, w i = ∑ a ∈ Ap, |dotZ a v| := by
      rw [hw]
      exact (Finset.sum_bij (fun i _ => aR i) (fun i _ => haR_Ap i)
        (fun i _ j _ h => eA.injective (Subtype.ext h))
        (fun a ha => ⟨eA.symm ⟨a, ha⟩, Finset.mem_univ _, haR_eA a ha⟩)
        (fun i _ => rfl))
    have h2 : ∑ a ∈ A, |dotZ a v| = 2 * ∑ a ∈ Ap, |dotZ a v| := by
      rw [← Finset.sum_filter_add_sum_filter_not A (fun a => 0 < dotZ a v), ← hAp]
      have h3 : ∑ a ∈ A.filter (fun a => ¬ 0 < dotZ a v), |dotZ a v| =
          ∑ a ∈ Ap, |dotZ a v| := by
        refine Finset.sum_bij (fun a _ => -a) (fun a ha => ?_) (fun a _ b _ h => neg_injective h)
          (fun b hb => ⟨-b, ?_, neg_neg b⟩) (fun a _ => by rw [dotZ_neg_left, abs_neg])
        · rw [Finset.mem_filter] at ha
          refine (hmemAp _).2 ⟨hAneg a ha.1, ?_⟩
          rw [dotZ_neg_left]
          have := hv a ha.1
          push Not at ha
          rcases ha.2.lt_or_eq with h | h
          · linarith
          · exact absurd h this
        · rw [hmemAp] at hb
          rw [Finset.mem_filter, dotZ_neg_left]
          exact ⟨hAneg b hb.1, by linarith [hb.2]⟩
      rw [h3]; ring
    rw [h1]; linarith
  obtain ⟨H, hH1, θT, hdisj⟩ := AMM.packingLemma_holds m r hm1 hr2 aT haT0 haTpar w hw0 hwsum
  -- real lifts of the points `θ_h`
  have hlift : ∀ (h : Fin H) (j : Fin m), ∃ y : ℝ, (y : UnitAddCircle) = θT h j :=
    fun h j => QuotientAddGroup.mk_surjective (θT h j)
  choose θl hθl using hlift
  refine ⟨H, hH1, fun h k => θl h (eι k), ?_⟩
  -- `a_i · θ_h` computed with the lifts
  have hdot : ∀ i h, AMM.dotT (aT i) (θT h) =
      ((dotZ (aR i) (fun k => θl h (eι k)) : ℝ) : UnitAddCircle) := by
    intro i h
    have hre : dotZ (aR i) (fun k => θl h (eι k)) = ∑ j : Fin m, (aT i j : ℝ) * θl h j := by
      unfold dotZ
      rw [← Equiv.sum_comp eι.symm]
      simp [aT]
    rw [hre, pk_coe_sum]
    unfold AMM.dotT
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hθl h j, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  -- membership of the common point in an arc
  have harc : ∀ (i : Fin r) (σ : ℤˣ) (h : Fin H) (x : ℝ), |x| ≤ w i / (2 * H) →
      ((dotZ (((σ : ℤˣ) : ℤ) • aR i) (fun k => θl h (eι k)) + x : ℝ) : UnitAddCircle) ∈
        AMM.closedArc (((σ : ℤˣ) : ℤ) • AMM.dotT (aT i) (θT h)) (w i / H) := by
    intro i σ h x hx
    refine ⟨x, ?_, ?_⟩
    · have : w i / H / 2 = w i / (2 * H) := by ring
      rw [this]; exact hx
    · rw [hdot, pk_dotZ_zsmul, AddCircle.coe_add, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  intro a ha a' ha' h h' x x' hx hx' ⟨n, hn⟩
  obtain ⟨i, σ, rfl⟩ := hrep a ha
  obtain ⟨i', σ', rfl⟩ := hrep a' ha'
  have hwa : |dotZ (((σ : ℤˣ) : ℤ) • aR i) v| = w i := by
    rw [hw, pk_dotZ_zsmul, abs_mul]
    rcases pk_units_cases σ with hσ | hσ <;> simp [hσ]
  have hwa' : |dotZ (((σ' : ℤˣ) : ℤ) • aR i') v| = w i' := by
    rw [hw, pk_dotZ_zsmul, abs_mul]
    rcases pk_units_cases σ' with hσ | hσ <;> simp [hσ]
  rw [hwa] at hx
  rw [hwa'] at hx'
  have hp1 := harc i σ h x hx
  have hp2 := harc i' σ' h' x' hx'
  have hpt : ((dotZ (((σ : ℤˣ) : ℤ) • aR i) (fun k => θl h (eι k)) + x : ℝ) : UnitAddCircle) =
      ((dotZ (((σ' : ℤˣ) : ℤ) • aR i') (fun k => θl h' (eι k)) + x' : ℝ) : UnitAddCircle) := by
    rw [hn, AddCircle.coe_add (1:ℝ) _ (n : ℝ), pk_coe_int, add_zero]
  rw [hpt] at hp1
  by_cases heq : (i, h, σ) = (i', h', σ')
  · simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact ⟨rfl, rfl⟩
  · exact absurd hp2 (Set.disjoint_left.1 (hdisj heq) hp1)

end BourgainL1
