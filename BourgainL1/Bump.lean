import BourgainL1.Basic

/-!
# Smooth bump functions on `ℝ`

`exists_bump c r R` gives a smooth `[0,1]`-valued function equal to `1` on `[c-r, c+r]` and
vanishing outside the open interval `(c-R, c+R)`, with `∫ f² ≥ 2r`.
-/

open Real MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BourgainL1

theorem exists_bump (c r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, |x - c| ≤ r → f x = 1) ∧
      (∀ x, R ≤ |x - c| → f x = 0) ∧ HasCompactSupport f ∧ 2 * r ≤ ∫ x, f x ^ 2 := by
  let b : ContDiffBump c := ⟨r, R, hr, hrR⟩
  refine ⟨b, b.contDiff, fun x => ⟨b.nonneg, b.le_one⟩, fun x hx => ?_, fun x hx => ?_,
    b.hasCompactSupport, ?_⟩
  · apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]; exact hx
  · have : x ∉ Function.support b := by
      rw [b.support_eq, Metric.mem_ball, Real.dist_eq, not_lt]; exact hx
    simpa using this
  · -- `f² ≥ 1_{[c-r,c+r]}`
    have hint : Integrable (fun x => (b x) ^ 2) := by
      have hc : Continuous fun x => (b x) ^ 2 := (b.contDiff (n := 0)).continuous.pow 2
      have hcs : HasCompactSupport (fun x => (b x) ^ 2) :=
        HasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2) b.hasCompactSupport (by norm_num)
      exact hc.integrable_of_hasCompactSupport hcs
    have hind : (Icc (c - r) (c + r)).indicator (fun _ => (1:ℝ)) ≤ fun x => (b x) ^ 2 := by
      intro x
      by_cases hx : x ∈ Icc (c - r) (c + r)
      · rw [indicator_of_mem hx]
        have : |x - c| ≤ r := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        have h1 : b x = 1 := b.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq]; exact this)
        simp [h1]
      · rw [indicator_of_notMem hx]; positivity
    have h1 := integral_mono (integrable_indicator_iff measurableSet_Icc |>.2
      (integrableOn_const (by simp) (by simp))) hint hind
    rw [integral_indicator measurableSet_Icc, setIntegral_const] at h1
    simp only [smul_eq_mul, mul_one] at h1
    rw [Real.volume_real_Icc_of_le (by linarith)] at h1
    linarith

end BourgainL1
