import BourgainL1.Basic

/-!
# Non-stationary phase: two integrations by parts

If `χ` is `C²`, vanishes outside `[-R, R]`, and the quadratic phase
`φ(x) = αx² + βx + γ` satisfies `|φ'(x)| ≥ m > 0` on `[-R, R]`, then
`∫ χ e(φ) = (2πi)⁻² ∫ (χ''/φ'² - 3φ''χ'/φ'³ + 3φ''²χ/φ'⁴) e(φ)`, hence the bound below.
This is the integration by parts used in Section 5 ("Tails") and in the proof of Lemma 3.4.
-/

open Complex Real MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace BourgainL1

/-- Two integrations by parts against a non-stationary quadratic phase. -/
theorem norm_integral_mul_e_quadratic_le {χ : ℝ → ℂ} (hχ : ContDiff ℝ 2 χ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ x, R < |x| → χ x = 0) {α β γ m : ℝ} (hm : 0 < m)
    (hφ' : ∀ x, |x| ≤ R → m ≤ |2 * α * x + β|) {C₀ C₁ C₂ : ℝ}
    (h0 : ∀ x, ‖χ x‖ ≤ C₀) (h1 : ∀ x, ‖deriv χ x‖ ≤ C₁) (h2 : ∀ x, ‖deriv (deriv χ) x‖ ≤ C₂) :
    ‖∫ x : ℝ, χ x * e (α * x ^ 2 + β * x + γ)‖ ≤
      2 * R / (4 * π ^ 2) * (C₂ / m ^ 2 + 6 * |α| * C₁ / m ^ 3 + 12 * α ^ 2 * C₀ / m ^ 4) := by
  sorry

end BourgainL1
