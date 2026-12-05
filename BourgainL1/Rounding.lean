import BourgainL1.Sampling

/-!
# Section 7: rounding, proof of Theorem 1.2 (modification (M4))

Fix `ρ ∈ (0,1)`, `η > 0` and the constant `C` of Lemma 3.1. Choose `δ ∈ (0, 1/20)` with
`Φ(δ,ρ) = K_δ + (C/2) √(17δ log(80/(17δρ(1-ρ)))) < 1 + η`, take `X_N` from Proposition 6.1,
`p_k = ρ + X_k ∈ [0,1]`, `Y_k = 2p_k - 1 ∈ [-1,1]`, round `Y` with Lemma 3.1 and put
`S = {k : ε_k = 1}`. Then `1_S(k) - ρ = (ε_k - Y_k)/2 + X_k`.
-/

open Complex Real Finset Filter Topology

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

/-- The function `Φ(δ, ρ)` of Section 7. -/
def Φ (C ρ δ : ℝ) : ℝ :=
  Kδ δ + C / 2 * Real.sqrt (17 * δ * Real.log (80 / (17 * δ * (ρ * (1 - ρ)))))

lemma Kδ_nonneg (δ : ℝ) : 0 ≤ Kδ δ := Real.sqrt_nonneg _

/-- Since `K_δ → 1` and `δ log(1/δ) → 0`, we can choose `δ ∈ (0, 1/20)` with `Φ(δ,ρ) < 1 + η`. -/
lemma exists_delta (C ρ η : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 20 ∧ Φ C ρ δ < 1 + η := by
  have hσ2pos : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
  -- `K_δ → 1`
  have hK : Tendsto Kδ (𝓝[>] 0) (𝓝 1) := by
    have h1 : ContinuousAt (fun δ : ℝ => (1 + δ) ^ 3 / (1 - δ)) 0 := by
      have hn : ContinuousAt (fun δ : ℝ => (1 + δ) ^ 3) 0 := by fun_prop
      have hd : ContinuousAt (fun δ : ℝ => 1 - δ) 0 := by fun_prop
      exact hn.div hd (by norm_num : (1:ℝ) - 0 ≠ 0)
    have hc : ContinuousAt Kδ 0 := Real.continuous_sqrt.continuousAt.comp h1
    have h2 : Kδ 0 = 1 := by simp [Kδ]
    have := hc.tendsto
    rw [h2] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- `17 δ log(80/(17 δ σ²)) → 0`
  have hL : Tendsto (fun δ : ℝ => 17 * δ * Real.log (80 / (17 * δ * (ρ * (1 - ρ)))))
      (𝓝[>] 0) (𝓝 0) := by
    have ha : Tendsto (fun δ : ℝ => δ * Real.log (80 / (17 * (ρ * (1 - ρ))))) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    have hb : Tendsto (fun δ : ℝ => δ * Real.log δ) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' Real.continuous_mul_log 0 0 (by simp)
    have h1 : Tendsto (fun δ : ℝ => 17 * (δ * Real.log (80 / (17 * (ρ * (1 - ρ))))) -
        17 * (δ * Real.log δ)) (𝓝[>] 0) (𝓝 0) := by
      have := ((ha.const_mul 17).sub (hb.const_mul 17)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa only [mul_zero, sub_zero] using this
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [show 80 / (17 * δ * (ρ * (1 - ρ))) = (80 / (17 * (ρ * (1 - ρ)))) / δ by field_simp,
      Real.log_div (by positivity) hδ.ne']
    ring
  have hS : Tendsto (fun δ : ℝ => C / 2 * Real.sqrt (17 * δ * Real.log (80 / (17 * δ *
      (ρ * (1 - ρ)))))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => Real.sqrt (17 * δ * Real.log (80 / (17 * δ *
        (ρ * (1 - ρ)))))) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hL
      rw [Real.sqrt_zero] at this
      exact this
    have := h1.const_mul (C / 2)
    rw [mul_zero] at this
    exact this
  have hΦ : Tendsto (Φ C ρ) (𝓝[>] 0) (𝓝 1) := by
    have := hK.add hS
    rw [add_zero] at this
    exact this
  have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ), Φ C ρ δ < 1 + η := hΦ.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 / 20 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  exact ⟨δ, h3, h2, h1⟩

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

/-- The final numerical estimate of Section 7. -/
lemma final_aux {C K L σ M gap ε₁ sN R1 R2 : ℝ} (hK0 : 0 ≤ K) (hsN : 0 ≤ sN) (hMσ : Real.sqrt M ≤ σ) (hε₁ : ε₁ = gap * σ / 2)
    (hC2 : C / 2 ≤ ε₁ * sN)
    (hR1 : R1 ≤ C * (1 + σ * L * sN)) (hR2 : R2 ≤ (K * Real.sqrt M + ε₁) * sN) :
    (1 / 2) * R1 + R2 ≤ σ * (K + C / 2 * L + gap) * sN := by
  have h1 : K * Real.sqrt M ≤ K * σ := mul_le_mul_of_nonneg_left hMσ hK0
  have h2 : (K * Real.sqrt M + ε₁) * sN ≤ (K * σ + ε₁) * sN :=
    mul_le_mul_of_nonneg_right (by linarith) hsN
  rw [hε₁] at hC2 h2
  nlinarith

/-- **Theorem 1.2**, assuming Lemmas 3.1 and 3.2 (quoted from AMM). -/
theorem biasedFlatness_of_AMM (hR : AMM.RoundingLemma) (hP : AMM.PackingLemma) :
    BiasedFlatness := by
  intro ρ hρ0 hρ1 η hη
  obtain ⟨C₀, hC₀⟩ := hR
  obtain ⟨C, hCdef⟩ : ∃ C, C = max C₀ 0 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hCdef ▸ le_max_right _ _
  -- the rounding lemma with the nonnegative constant `C`
  have hRC : ∀ N : ℕ, 1 ≤ N → ∀ Y : Fin N → ℝ, (∀ k, |Y k| ≤ 1) →
      ∃ ε : Fin N → ℝ, (∀ k, ε k = 1 ∨ ε k = -1) ∧
        ∀ t : ℝ, ‖∑ k : Fin N, ((ε k - Y k : ℝ) : ℂ) * e ((k : ℕ) * t)‖ ≤
          C * (1 + Real.sqrt (AMM.mu Y * Real.log (80 * N / AMM.mu Y))) := by
    intro N hN Y hY
    obtain ⟨ε, hε, hb⟩ := hC₀ N hN Y hY
    refine ⟨ε, hε, fun t => (hb t).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (hCdef ▸ le_max_left _ _) (by positivity)
  -- choice of `δ`
  obtain ⟨δ, hδ0, hδ1, hΦ⟩ := exists_delta C ρ η hρ0 hρ1 hη
  obtain ⟨ι, hι, ⟨F⟩⟩ := exists_auxPoly hρ0 hρ1 hδ0 hδ1
  obtain ⟨X, hXrange, hXmax, hXen⟩ := sampling hP hρ0 hρ1 hδ0 hδ1 F
  obtain ⟨σ2, hσ2⟩ : ∃ x : ℝ, x = ρ * (1 - ρ) := ⟨_, rfl⟩
  have hσ2pos : 0 < σ2 := hσ2 ▸ mul_pos hρ0 (by linarith)
  obtain ⟨σ, hσ⟩ : ∃ x : ℝ, x = Real.sqrt σ2 := ⟨_, rfl⟩
  have hσpos : 0 < σ := hσ ▸ Real.sqrt_pos.2 hσ2pos
  obtain ⟨gap, hgap⟩ : ∃ x : ℝ, x = 1 + η - Φ C ρ δ := ⟨_, rfl⟩
  have hgap0 : 0 < gap := by rw [hgap]; linarith
  obtain ⟨u₀, hu₀⟩ : ∃ x : ℝ, x = 17 * δ * σ2 := ⟨_, rfl⟩
  have hu₀pos : 0 < u₀ := by rw [hu₀]; positivity
  have hu₀1 : u₀ ≤ 1 := by
    have : σ2 ≤ 1 / 4 := by rw [hσ2]; nlinarith [sq_nonneg (ρ - 1 / 2)]
    rw [hu₀]; nlinarith
  have hMσ : Real.sqrt F.M ≤ σ := hσ ▸ Real.sqrt_le_sqrt (hσ2 ▸ F.M_upper)
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = Kδ δ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ Kδ_nonneg δ
  obtain ⟨ε₁, hε₁⟩ : ∃ x : ℝ, x = gap * σ / 2 := ⟨_, rfl⟩
  have hε₁pos : 0 < ε₁ := by rw [hε₁]; positivity
  have hε₂pos : 0 < δ * σ2 / 4 := by positivity
  -- eventual conditions
  have hev1 := hXmax ε₁ hε₁pos
  have hev2 := hXen (δ * σ2 / 4) hε₂pos
  have hsqrt_tend : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev3 : ∀ᶠ N : ℕ in atTop,
      max ((Kδ δ * Real.sqrt F.M + ε₁) / (δ * σ2 / 4)) (C / 2 / ε₁) ≤ Real.sqrt N :=
    hsqrt_tend.eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hev1.and hev2).and (hev3.and (eventually_ge_atTop 1)))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨⟨hmax, hen⟩, hsq, hN1⟩ := hN₀ N hN
  rw [← hK] at hmax hsq
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hsNsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  have hsq1 : (K * Real.sqrt F.M + ε₁) / (δ * σ2 / 4) ≤ Real.sqrt N := (le_max_left _ _).trans hsq
  have hsq2 : C / 2 / ε₁ ≤ Real.sqrt N := (le_max_right _ _).trans hsq
  -- the vector `Y`
  have hp : ∀ k : Fin N, 0 ≤ ρ + X N k ∧ ρ + X N k ≤ 1 := fun k => by
    have := hXrange N k; constructor <;> linarith [this.1, this.2]
  have hY : ∀ k : Fin N, |2 * (ρ + X N k) - 1| ≤ 1 := fun k => by
    rw [abs_le]; constructor <;> linarith [(hp k).1, (hp k).2]
  obtain ⟨ε, hε, hround⟩ := hRC N hN1 (fun k => 2 * (ρ + X N k) - 1) hY
  -- the mean of `X` is small
  have hmean : |∑ k ∈ range N, X N k| ≤ (K * Real.sqrt F.M + ε₁) * Real.sqrt N := by
    have h0 := hmax 0
    simp only [mul_zero, e_zero, mul_one] at h0
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at h0
    exact h0
  -- the rounding defect `μ(Y) ≤ u₀ N`
  have hΔ : AMM.mu (fun k : Fin N => 2 * (ρ + X N k) - 1) ≤ u₀ * N := by
    have h1 : AMM.mu (fun k : Fin N => 2 * (ρ + X N k) - 1) ≤
        2 * ∑ k : Fin N, (ρ + X N k) * (1 - (ρ + X N k)) := by
      unfold AMM.mu
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => half_one_sub_abs_le (hp k).1 (hp k).2
    have h2 : ∑ k : Fin N, (ρ + X N k) * (1 - (ρ + X N k)) =
        σ2 * N + (1 - 2 * ρ) * ∑ k ∈ range N, X N k - ∑ k ∈ range N, X N k ^ 2 := by
      rw [Finset.sum_range (fun k => X N k), Finset.sum_range (fun k => X N k ^ 2)]
      have : ∀ k : Fin N, (ρ + X N k) * (1 - (ρ + X N k)) =
          σ2 + (1 - 2 * ρ) * X N k - X N k ^ 2 := fun k => by rw [hσ2]; ring
      rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hen' : ((1 - 7 * δ) * F.M - δ * σ2 / 4) * N ≤ ∑ k ∈ range N, X N k ^ 2 := by
      rwa [le_div_iff₀ hNpos] at hen
    have hmean' : (1 - 2 * ρ) * ∑ k ∈ range N, X N k ≤ δ * σ2 / 4 * N := by
      have h3 : (1 - 2 * ρ) * ∑ k ∈ range N, X N k ≤ |∑ k ∈ range N, X N k| := by
        calc (1 - 2 * ρ) * ∑ k ∈ range N, X N k ≤ |(1 - 2 * ρ) * ∑ k ∈ range N, X N k| :=
              le_abs_self _
          _ = |1 - 2 * ρ| * |∑ k ∈ range N, X N k| := abs_mul _ _
          _ ≤ 1 * |∑ k ∈ range N, X N k| := by
              apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
              rw [abs_le]; constructor <;> linarith
          _ = _ := one_mul _
      have h4 : (K * Real.sqrt F.M + ε₁) * Real.sqrt N ≤ δ * σ2 / 4 * N := by
        rw [div_le_iff₀ hε₂pos] at hsq1
        calc (K * Real.sqrt F.M + ε₁) * Real.sqrt N
            ≤ (Real.sqrt N * (δ * σ2 / 4)) * Real.sqrt N :=
              mul_le_mul_of_nonneg_right hsq1 hsN.le
          _ = δ * σ2 / 4 * (Real.sqrt N * Real.sqrt N) := by ring
          _ = δ * σ2 / 4 * N := by rw [hsNsN]
      linarith
    have h5 := defect_aux hδ0 hδ1 hσ2pos (hσ2 ▸ F.M_lower)
    have h7 := defect_aux2 hNpos.le h2 hmean' hen' h5
    calc AMM.mu (fun k : Fin N => 2 * (ρ + X N k) - 1)
        ≤ 2 * ∑ k : Fin N, (ρ + X N k) * (1 - (ρ + X N k)) := h1
      _ ≤ 2 * (17 / 2 * δ * σ2 * N) := by linarith
      _ = u₀ * N := by rw [hu₀]; ring
  have hmu0 : 0 ≤ AMM.mu (fun k : Fin N => 2 * (ρ + X N k) - 1) := by
    unfold AMM.mu
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun k _ => by linarith [hY k]
  have hlog := mu_log_le hmu0 hΔ hu₀pos hu₀1 hNpos
  -- the set `S`
  let S : Finset ℕ := (Finset.univ.filter fun k : Fin N => ε k = 1).map Fin.valEmbedding
  have hSsub : S ⊆ range N := by
    intro k hk
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hk
    obtain ⟨j, _, rfl⟩ := hk
    exact Finset.mem_range.2 j.2
  have hmemS : ∀ k : Fin N, ((k : ℕ) ∈ S ↔ ε k = 1) := by
    intro k
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨j, hj, hjk⟩; rw [← Fin.ext hjk]; exact hj
    · intro h; exact ⟨k, h, rfl⟩
  refine ⟨S, hSsub, fun t => ?_⟩
  -- `1_S(k) - ρ = (ε_k - Y_k)/2 + X_k`
  have hdecomp : balancedSum N S ρ t =
      (1 / 2 : ℂ) * ∑ k : Fin N, ((ε k - (2 * (ρ + X N k) - 1) : ℝ) : ℂ) * e ((k : ℕ) * t) +
        ∑ k ∈ range N, (X N k : ℂ) * e (k * t) := by
    unfold balancedSum
    rw [Finset.sum_range (fun k => (((if k ∈ S then 1 else 0 : ℝ) - ρ : ℝ) : ℂ) * e (k * t)),
      Finset.sum_range (fun k => (X N k : ℂ) * e (k * t)), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hval : ((if (k : ℕ) ∈ S then 1 else 0 : ℝ) - ρ) =
        (ε k - (2 * (ρ + X N k) - 1)) / 2 + X N k := by
      rcases hε k with h | h
      · have hk : (k : ℕ) ∈ S := (hmemS k).2 h
        simp only [hk, ite_true, h]; ring
      · have hk : (k : ℕ) ∉ S := by rw [hmemS k, h]; norm_num
        simp only [hk, ite_false, h]; ring
    rw [hval]; push_cast; ring
  rw [hdecomp]
  -- `√(μ log(80N/μ)) ≤ σ L √N`
  obtain ⟨L, hLdef⟩ : ∃ x : ℝ,
      x = Real.sqrt (17 * δ * Real.log (80 / (17 * δ * (ρ * (1 - ρ))))) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hLdef ▸ Real.sqrt_nonneg _
  have hsqrt_le : Real.sqrt (AMM.mu (fun k : Fin N => 2 * (ρ + X N k) - 1) *
      Real.log (80 * N / AMM.mu (fun k : Fin N => 2 * (ρ + X N k) - 1))) ≤
      σ * L * Real.sqrt N := by
    have hlogpos : 0 ≤ Real.log (80 / u₀) :=
      Real.log_nonneg (by rw [le_div_iff₀ hu₀pos]; linarith)
    have heq : Real.sqrt (N * (u₀ * Real.log (80 / u₀))) = σ * L * Real.sqrt N := by
      rw [show N * (u₀ * Real.log (80 / u₀)) =
          σ2 * (17 * δ * Real.log (80 / (17 * δ * (ρ * (1 - ρ))))) * N by
            rw [hu₀, ← hσ2]; ring]
      have hlogpos' : 0 ≤ Real.log (80 / (17 * δ * (ρ * (1 - ρ)))) := by
        rw [← hσ2, ← hu₀]; exact hlogpos
      rw [Real.sqrt_mul (mul_nonneg hσ2pos.le (mul_nonneg (by positivity) hlogpos')),
        Real.sqrt_mul hσ2pos.le, hσ, hLdef]
    rw [← heq]; exact Real.sqrt_le_sqrt hlog
  have hR1 := (hround t).trans (mul_le_mul_of_nonneg_left (by linarith [hsqrt_le]) hC0 :
    C * (1 + Real.sqrt (AMM.mu (fun k : Fin N => 2 * (ρ + X N k) - 1) *
      Real.log (80 * N / AMM.mu (fun k : Fin N => 2 * (ρ + X N k) - 1)))) ≤
      C * (1 + σ * L * Real.sqrt N))
  have hC2 : C / 2 ≤ ε₁ * Real.sqrt N := by rwa [div_le_iff₀ hε₁pos, mul_comm] at hsq2
  have hfin := final_aux hK0 hsN.le hMσ hε₁ hC2 hR1 (hmax t)
  have hΦeq : K + C / 2 * L + gap = 1 + η := by
    rw [hgap, hK, hLdef]; unfold Φ; ring
  calc ‖(1 / 2 : ℂ) * ∑ k : Fin N, ((ε k - (2 * (ρ + X N k) - 1) : ℝ) : ℂ) * e ((k : ℕ) * t) +
        ∑ k ∈ range N, (X N k : ℂ) * e (k * t)‖
      ≤ (1 / 2) * ‖∑ k : Fin N, ((ε k - (2 * (ρ + X N k) - 1) : ℝ) : ℂ) * e ((k : ℕ) * t)‖ +
          ‖∑ k ∈ range N, (X N k : ℂ) * e (k * t)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]; norm_num
    _ ≤ σ * (K + C / 2 * L + gap) * Real.sqrt N := hfin
    _ = (1 + η) * Real.sqrt (ρ * (1 - ρ) * N) := by
        rw [hΦeq, Real.sqrt_mul (by positivity : (0:ℝ) ≤ ρ * (1 - ρ)), hσ, hσ2]; ring

end BourgainL1
