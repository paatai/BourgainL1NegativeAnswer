import BourgainL1.Statements

/-!
# The packing lemma in the form used in Section 6

From `AMM.PackingLemma` (Lemma 3.2, applied to representatives `a_1, …, a_r` of `A/±`) we obtain
points `θ_1, …, θ_H` (given by real lifts) such that the arcs `I(a·θ_h, |λ_a|/H)`, `a ∈ A`,
`1 ≤ h ≤ H`, are pairwise disjoint, stated concretely in terms of real representatives.
-/

open Complex Real Finset

noncomputable section

namespace BourgainL1

/-- Lemma 3.2 applied with weights `w = |λ_a|` (where `λ_a = a · v`). -/
theorem packing_symm (hP : AMM.PackingLemma) {ι : Type} [Fintype ι] {A : Finset (ι → ℤ)}
    (hA0 : (0 : ι → ℤ) ∉ A) (hAneg : ∀ a ∈ A, -a ∈ A)
    (hApar : ∀ a ∈ A, ∀ a' ∈ A, AMM.Parallel a a' → a = a' ∨ a = -a')
    (hA2 : ∃ a ∈ A, ∃ a' ∈ A, ¬ AMM.Parallel a a')
    {v : ι → ℝ} (hv : ∀ a ∈ A, dotZ a v ≠ 0) (hsum : ∑ a ∈ A, |dotZ a v| < 1) :
    ∃ H : ℕ, 1 ≤ H ∧ ∃ θ : Fin H → ι → ℝ,
      ∀ a ∈ A, ∀ a' ∈ A, ∀ h h' : Fin H, ∀ x x' : ℝ,
        |x| ≤ |dotZ a v| / (2 * H) → |x'| ≤ |dotZ a' v| / (2 * H) →
        (∃ n : ℤ, dotZ a (θ h) + x = dotZ a' (θ h') + x' + n) → a = a' ∧ h = h' := by
  sorry

end BourgainL1
