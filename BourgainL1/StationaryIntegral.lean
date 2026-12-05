import BourgainL1.Basic

/-!
# Lemma 3.3 (= AMM, Lemma 4.2): stationary phase for an integral

For `g ∈ C_c^∞(ℝ)` and `b ≠ 0`, as `T → ∞`, uniformly in `u ∈ ℝ`,
`∫ g(x) e(Tbx²/2 - ux) dx = e(sgn(b)/8 - u²/(2Tb)) / √(T|b|) · (g(u/(Tb)) + O_{g,b}(T⁻¹))`.

We prove the explicit form: for all `T > 0` and all `u`, the difference between the two sides is
at most `C / (T √T)` with `C` depending only on `g` and `b`
(the proof of Appendix A gives `C = π ∫ ξ² |ĝ(ξ)| dξ / |b|^{3/2}`).
-/

open Complex Real MeasureTheory Filter Topology
open scoped ContDiff FourierTransform

noncomputable section

namespace BourgainL1

/-- **Lemma 3.3** (AMM, Lemma 4.2). -/
theorem stationary_phase_integral {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    {b : ℝ} (hb : b ≠ 0) :
    ∃ C : ℝ, ∀ T : ℝ, 0 < T → ∀ u : ℝ,
      ‖(∫ x : ℝ, g x * e (T * b * x ^ 2 / 2 - u * x)) -
          e (Real.sign b / 8 - u ^ 2 / (2 * T * b)) / (Real.sqrt (T * |b|) : ℂ) * g (u / (T * b))‖
        ≤ C / (T * Real.sqrt T) := by
  sorry

end BourgainL1
