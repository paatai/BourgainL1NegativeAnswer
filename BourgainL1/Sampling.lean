import BourgainL1.AuxPoly
import BourgainL1.Packing

/-!
# Section 6: sampling (Proposition 6.1)
-/

open Complex Real Finset Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BourgainL1

/-- **Proposition 6.1.** There are vectors `X_N ∈ [-ρ, 1-ρ]^N` with
`limsup_N ‖Q_{X_N}‖_∞ / √N ≤ K_δ √M` and `lim_N N⁻¹ ∑_k X_{N,k}² ≥ (1-7δ) M`. -/
theorem sampling (hP : AMM.PackingLemma) {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 20) {ι : Type} [Fintype ι] (F : AuxPoly ρ δ ι) :
    ∃ X : ℕ → ℕ → ℝ, (∀ N k, -ρ ≤ X N k ∧ X N k ≤ 1 - ρ) ∧
      (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
        ‖∑ k ∈ Finset.range N, (X N k : ℂ) * e (k * t)‖ ≤ (Kδ δ * Real.sqrt F.M + ε) * Real.sqrt N) ∧
      (∀ ε > 0, ∀ᶠ N : ℕ in atTop,
        (1 - 7 * δ) * F.M - ε ≤ (∑ k ∈ Finset.range N, X N k ^ 2) / N) := by
  sorry

end BourgainL1
