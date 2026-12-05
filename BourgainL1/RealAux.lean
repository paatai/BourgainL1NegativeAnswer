import BourgainL1.Basic

/-!
# Elementary real inequalities used in Sections 6 and 7 (and in `NegativeViaPacking`)
-/

open Real

noncomputable section

namespace BourgainL1

/-- `u ↦ u log(80/u)` is nondecreasing on `(0,1]`. -/
lemma mul_log_eighty_div_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    u * Real.log (80 / u) ≤ v * Real.log (80 / v) := by
  have hv0 : 0 < v := lt_of_lt_of_le hu huv
  obtain ⟨t, ht⟩ : ∃ t, t = u / v := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ div_pos hu hv0
  have ht1 : t ≤ 1 := ht ▸ (div_le_one hv0).2 huv
  have hut : u = t * v := by rw [ht]; field_simp
  have hlog80 : 1 ≤ Real.log (80 / v) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : (80 : ℝ) ≤ 80 / v := by rw [le_div_iff₀ hv0]; nlinarith
    linarith
  -- `t log(1/t) ≤ 1 - t`
  have hlt : t * Real.log (1 / t) ≤ 1 - t := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / t by positivity)
    have h2 : t * Real.log (1 / t) ≤ t * (1 / t - 1) := mul_le_mul_of_nonneg_left this ht0.le
    have h3 : t * (1 / t - 1) = 1 - t := by field_simp
    linarith
  have hsplit : Real.log (80 / u) = Real.log (80 / v) + Real.log (1 / t) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; rw [hut]; field_simp
  rw [hsplit, hut]
  have h4 : t * Real.log (1 / t) ≤ (1 - t) * Real.log (80 / v) := by
    have : (1 - t) * 1 ≤ (1 - t) * Real.log (80 / v) :=
      mul_le_mul_of_nonneg_left hlog80 (by linarith)
    linarith
  have h5 : t * v * (Real.log (80 / v) + Real.log (1 / t)) =
      v * (t * Real.log (80 / v) + t * Real.log (1 / t)) := by ring
  rw [h5]
  apply mul_le_mul_of_nonneg_left _ hv0.le
  linarith

/-- `½(1 - |2p - 1|) ≤ 2p(1-p)` for `p ∈ [0,1]`. -/
lemma half_one_sub_abs_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 / 2) * (1 - |2 * p - 1|) ≤ 2 * (p * (1 - p)) := by
  rcases le_total (1 / 2) p with h | h
  · rw [abs_of_nonneg (by linarith)]; nlinarith
  · rw [abs_of_nonpos (by linarith)]; nlinarith

/-- `ρ(1-ρ) - (1-7δ)M ≤ 8δρ(1-ρ)` when `M ≥ (1-δ)ρ(1-ρ)`. -/
lemma defect_aux {σ2 δ M : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hσ2 : 0 < σ2)
    (hM : (1 - δ) * σ2 ≤ M) : σ2 - (1 - 7 * δ) * M ≤ 8 * δ * σ2 := by
  have h6 : (1 - 7 * δ) * ((1 - δ) * σ2) ≤ (1 - 7 * δ) * M :=
    mul_le_mul_of_nonneg_left hM (by linarith)
  have h7 : 0 ≤ 7 * δ ^ 2 * σ2 := by positivity
  nlinarith

/-- The rounding defect: `N⁻¹ ∑ p_k(1-p_k) ≤ (17/2) δ ρ(1-ρ)`. -/
lemma defect_aux2 {σ2 δ M N A Q P : ℝ} (hN : 0 ≤ N) (hP : P = σ2 * N + A - Q)
    (hA : A ≤ δ * σ2 / 4 * N) (hQ : ((1 - 7 * δ) * M - δ * σ2 / 4) * N ≤ Q)
    (h5 : σ2 - (1 - 7 * δ) * M ≤ 8 * δ * σ2) : P ≤ 17 / 2 * δ * σ2 * N := by
  have := mul_le_mul_of_nonneg_right h5 hN
  nlinarith

/-- `μ log(80N/μ) ≤ N u₀ log(80/u₀)` when `0 ≤ μ ≤ u₀ N` and `0 < u₀ ≤ 1`. -/
lemma mu_log_le {μ u₀ N : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ u₀ * N) (hu₀ : 0 < u₀) (hu₀1 : u₀ ≤ 1)
    (hN : 0 < N) : μ * Real.log (80 * N / μ) ≤ N * (u₀ * Real.log (80 / u₀)) := by
  rcases hμ0.eq_or_lt with h | h
  · rw [← h, zero_mul]
    have : 0 ≤ Real.log (80 / u₀) := Real.log_nonneg (by rw [le_div_iff₀ hu₀]; linarith)
    positivity
  · have hu : μ / N ≤ u₀ := by rw [div_le_iff₀ hN]; exact hμ
    have := mul_log_eighty_div_mono (div_pos h hN) hu hu₀1
    have heq : μ * Real.log (80 * N / μ) = N * (μ / N * Real.log (80 / (μ / N))) := by
      rw [show 80 / (μ / N) = 80 * N / μ by field_simp]
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left this hN.le

end BourgainL1
