import BourgainL1.StationaryIntegral
import BourgainL1.IBP

/-!
# Lemma 3.4 (= AMM, Lemma 5.1) and related Poisson-summation estimates

* `hasSum_fourier_of_support`: a smooth function supported in `(-1/2, 1/2)` is the sum of its
  Fourier series on `[-1/2, 1/2]` (used in Section 5);
* `tendsto_riemannSum`: `N⁻¹ ∑_k χ(k/N) → ∫ χ` (used in Section 6, energy);
* `tendsto_sum_mul_e_of_not_int`: `N⁻¹ ∑_k χ(k/N) e(kϑ) → 0` for `ϑ ∉ ℤ` (Section 6, energy);
* `stationary_phase_sum`: Lemma 3.4 (Sections 6), proved in Appendix A from Poisson summation,
  two integrations by parts and Lemma 3.3.
-/

open Complex Real MeasureTheory Filter Topology
open scoped ContDiff FourierTransform

noncomputable section

namespace BourgainL1

/-- A smooth function vanishing outside `(-1/2, 1/2)` is the sum of its Fourier series on
`[-1/2, 1/2]`: `φ(z) = ∑_{w ∈ ℤ} (∫ φ(x) e(-wx) dx) e(wz)`. -/
theorem hasSum_fourier_of_support {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ x, 1 / 2 ≤ |x| → φ x = 0) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    HasSum (fun w : ℤ => (∫ x : ℝ, φ x * e (-(w * x))) * e (w * z)) (φ z) := by
  sorry

/-- Riemann sums: `N⁻¹ ∑_{k ∈ ℤ} χ(k/N) → ∫ χ`. -/
theorem tendsto_riemannSum {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑' k : ℤ, χ (k / N)) atTop (𝓝 (∫ x, χ x)) := by
  sorry

/-- For `ϑ ∉ ℤ`: `N⁻¹ ∑_{k ∈ ℤ} χ(k/N) e(kϑ) → 0`. -/
theorem tendsto_sum_mul_e_of_not_int {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ϑ : ℝ} (hϑ : ∀ n : ℤ, ϑ ≠ n) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑' k : ℤ, χ (k / N) * e (k * ϑ)) atTop (𝓝 0) := by
  sorry

/-- **Lemma 3.4** (AMM, Lemma 5.1). Let `χ ∈ C_c^∞(ℝ)`, `x_* ∈ ℝ`, `λ ≠ 0`, `J ⊂ ℝ` compact.
With `x_{b,ℓ} = x_* + (ℓ - b)/λ` and `ω_{b,ℓ} = (b - ℓ) x_* - (b - ℓ)²/(2λ)`, uniformly for `b ∈ J`,
`N^{-1/2} ∑_k χ(k/N) e(bk + (Nλ/2)(k/N - x_*)²)
   = |λ|^{-1/2} ∑_ℓ χ(x_{b,ℓ}) e(sgn λ / 8 + N ω_{b,ℓ}) + O(N⁻¹)`;
the sum on the right has indices in a fixed finite set `[-L, L]` for all `b ∈ J`. -/
theorem stationary_phase_sum {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (xs : ℝ) {lam : ℝ} (hlam : lam ≠ 0) {J : Set ℝ} (hJ : IsCompact J) :
    ∃ (L : ℕ) (C : ℝ), (∀ b ∈ J, ∀ ℓ : ℤ, (L : ℤ) < |ℓ| → χ (xs + (ℓ - b) / lam) = 0) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ b ∈ J,
        ‖(1 / Real.sqrt N : ℂ) * ∑' k : ℤ, χ (k / N) * e (b * k + N * lam / 2 * (k / N - xs) ^ 2) -
            (1 / Real.sqrt |lam| : ℂ) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) L,
              χ (xs + (ℓ - b) / lam) *
                e (Real.sign lam / 8 + N * ((b - ℓ) * xs - (b - ℓ) ^ 2 / (2 * lam)))‖
          ≤ C / N := by
  sorry

end BourgainL1
