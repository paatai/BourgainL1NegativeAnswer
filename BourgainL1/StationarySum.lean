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
open scoped ContDiff FourierTransform SchwartzMap

noncomputable section

namespace BourgainL1

lemma ss_contDiff_e : ContDiff ℝ ∞ e := by
  unfold e
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

lemma ss_fourier_eq (f : ℝ → ℂ) (w : ℝ) : 𝓕 f w = ∫ y : ℝ, f y * e (-(w * y)) := by
  rw [fourier_real_eq]
  congr 1; ext y
  rw [Circle.smul_def, smul_eq_mul, e_eq_fourierChar, mul_comm, mul_comm y w]

lemma ss_fourier_coe_apply (n : ℤ) (x : ℝ) :
    fourier n (x : UnitAddCircle) = e (n * x) := by
  rw [fourier_coe_apply]
  unfold e; congr 1; push_cast; ring

/-- Poisson summation for smooth compactly supported functions. -/
theorem ss_hasSum_poisson {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (x : ℝ) :
    HasSum (fun n : ℤ => (∫ y : ℝ, f y * e (-(n * y))) * e (n * x)) (∑' n : ℤ, f (x + n)) := by
  set F : 𝓢(ℝ, ℂ) := hfc.toSchwartzMap hf
  have h := SchwartzMap.tsum_eq_tsum_fourier F x
  have hterm : ∀ n : ℤ, (𝓕 F) n * fourier n (x : UnitAddCircle) =
      (∫ y : ℝ, f y * e (-(n * y))) * e (n * x) := by
    intro n
    rw [SchwartzMap.fourier_coe, ss_fourier_eq, ss_fourier_coe_apply]
    rfl
  have hS : Summable (fun n : ℤ => ‖(𝓕 F) n‖) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 F).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite).norm_left
  have hsum : Summable (fun n : ℤ => (𝓕 F) n * fourier n (x : UnitAddCircle)) := by
    refine Summable.of_norm_bounded hS (fun n => ?_)
    rw [norm_mul, ss_fourier_coe_apply, norm_e, mul_one]
  have := hsum.hasSum
  rw [← h] at this
  convert this using 1
  · funext n
    exact (hterm n).symm
  · rfl

/-- Poisson summation at `0`. -/
theorem ss_hasSum_poisson_zero {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    HasSum (fun n : ℤ => ∫ y : ℝ, f y * e (-(n * y))) (∑' n : ℤ, f n) := by
  simpa using ss_hasSum_poisson hf hfc 0

/-- Poisson summation for `x ↦ χ(x/N) e(P x)`, after the substitution `x = N t`. -/
theorem ss_hasSum_poisson_scaled {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) {N : ℝ} (hN : 0 < N) :
    HasSum (fun ℓ : ℤ => (N : ℂ) * ∫ t : ℝ, χ t * e (P (N * t) - ℓ * (N * t)))
      (∑' k : ℤ, χ (k / N) * e (P k)) := by
  have hf : ContDiff ℝ ∞ (fun y : ℝ => χ (y / N) * e (P y)) :=
    (hχ.comp (contDiff_id.div_const N)).mul (ss_contDiff_e.comp hP)
  have hfc : HasCompactSupport (fun y : ℝ => χ (y / N) * e (P y)) := by
    have h1 : HasCompactSupport (fun y : ℝ => χ (N⁻¹ • y)) := hχc.comp_smul (inv_ne_zero hN.ne')
    have h3 := h1.mul_right (f' := fun y : ℝ => e (P y))
    convert h3 using 1
    funext y
    simp only [Pi.mul_apply, smul_eq_mul, div_eq_inv_mul]
  have := ss_hasSum_poisson_zero hf hfc
  convert this using 1
  funext ℓ
  have hsub := Measure.integral_comp_div
    (fun t : ℝ => χ t * e (P (N * t) - ℓ * (N * t))) N
  rw [abs_of_pos hN] at hsub
  rw [Complex.real_smul] at hsub
  rw [← hsub]
  congr 1; funext y
  rw [mul_div_cancel₀ y hN.ne', mul_assoc, ← e_add, sub_eq_add_neg]

/-- Support radius and bounds for a smooth compactly supported function and its first two
derivatives, packaged with the two-integrations-by-parts estimate. -/
theorem ss_ibp {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ x, R < |x| → χ x = 0) ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ α β γ m : ℝ, 0 < m → |α| ≤ Λ * m → (∀ x, |x| ≤ R → m ≤ |2 * α * x + β|) →
        ‖∫ x : ℝ, χ x * e (α * x ^ 2 + β * x + γ)‖ ≤ K / m ^ 2 := by
  obtain ⟨R, hRpos, hR⟩ := hχc.exists_pos_le_norm
  have hsupp : ∀ x, R < |x| → χ x = 0 := fun x hx => hR x (by rw [Real.norm_eq_abs]; exact hx.le)
  obtain ⟨C₀, h0⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨C₁, h1⟩ := (hχ.iterate_deriv 1).continuous.bounded_above_of_compact_support hχc.deriv
  obtain ⟨C₂, h2⟩ :=
    (hχ.iterate_deriv 2).continuous.bounded_above_of_compact_support hχc.deriv.deriv
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (h0 0)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (h1 0)
  have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans (h2 0)
  refine ⟨R, hRpos.le, hsupp, 2 * R / (4 * π ^ 2) * (C₂ + 6 * Λ * C₁ + 12 * Λ ^ 2 * C₀),
    by positivity, ?_⟩
  intro α β γ m hm hα hφ'
  have hI := norm_integral_mul_e_quadratic_le (contDiff_infty.1 hχ 2) hRpos.le hsupp (γ := γ) hm
    hφ' h0 h1 h2
  have hα2 : α ^ 2 ≤ (Λ * m) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hα 2
  have e1 : 6 * |α| * C₁ / m ^ 3 ≤ 6 * Λ * C₁ / m ^ 2 := by
    calc 6 * |α| * C₁ / m ^ 3 ≤ 6 * (Λ * m) * C₁ / m ^ 3 := by gcongr
      _ = 6 * Λ * C₁ / m ^ 2 := by field_simp
  have e2 : 12 * α ^ 2 * C₀ / m ^ 4 ≤ 12 * Λ ^ 2 * C₀ / m ^ 2 := by
    calc 12 * α ^ 2 * C₀ / m ^ 4 ≤ 12 * (Λ * m) ^ 2 * C₀ / m ^ 4 := by gcongr
      _ = 12 * Λ ^ 2 * C₀ / m ^ 2 := by field_simp
  have e3 : C₂ / m ^ 2 + 6 * |α| * C₁ / m ^ 3 + 12 * α ^ 2 * C₀ / m ^ 4
      ≤ (C₂ + 6 * Λ * C₁ + 12 * Λ ^ 2 * C₀) / m ^ 2 := by
    calc C₂ / m ^ 2 + 6 * |α| * C₁ / m ^ 3 + 12 * α ^ 2 * C₀ / m ^ 4
        ≤ C₂ / m ^ 2 + 6 * Λ * C₁ / m ^ 2 + 12 * Λ ^ 2 * C₀ / m ^ 2 := by linarith
      _ = (C₂ + 6 * Λ * C₁ + 12 * Λ ^ 2 * C₀) / m ^ 2 := by ring
  calc _ ≤ 2 * R / (4 * π ^ 2) * (C₂ / m ^ 2 + 6 * |α| * C₁ / m ^ 3 + 12 * α ^ 2 * C₀ / m ^ 4) :=
        hI
    _ ≤ 2 * R / (4 * π ^ 2) * ((C₂ + 6 * Λ * C₁ + 12 * Λ ^ 2 * C₀) / m ^ 2) := by gcongr
    _ = _ := by ring

/-- `N⁻¹ ∑_k χ(k/N) e(kϑ) = ∑_ℓ χ̂(N(ℓ - ϑ))` (Poisson summation). -/
theorem ss_hasSum_riemann {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (ϑ : ℝ)
    {N : ℝ} (hN : 0 < N) :
    HasSum (fun ℓ : ℤ => ∫ t : ℝ, χ t * e (0 * t ^ 2 + (N * (ϑ - ℓ)) * t + 0))
      ((1 / (N : ℂ)) * ∑' k : ℤ, χ (k / N) * e (k * ϑ)) := by
  have hP : ContDiff ℝ ∞ (fun y : ℝ => y * ϑ) := contDiff_id.mul contDiff_const
  have h := (ss_hasSum_poisson_scaled hχ hχc hP hN).mul_left (1 / (N : ℂ))
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfun : (fun ℓ : ℤ => (1 / (N : ℂ)) *
      ((N : ℂ) * ∫ t : ℝ, χ t * e ((fun y : ℝ => y * ϑ) (N * t) - ℓ * (N * t)))) =
      fun ℓ : ℤ => ∫ t : ℝ, χ t * e (0 * t ^ 2 + (N * (ϑ - ℓ)) * t + 0) := by
    funext ℓ
    rw [← mul_assoc, one_div, inv_mul_cancel₀ hN', one_mul]
    have : ∀ t : ℝ, (fun y : ℝ => y * ϑ) (N * t) - ℓ * (N * t) =
        0 * t ^ 2 + (N * (ϑ - ℓ)) * t + 0 := fun t => by simp only; ring
    simp_rw [this]
  rw [hfun] at h
  exact h

/-- A smooth function vanishing outside `(-1/2, 1/2)` is the sum of its Fourier series on
`[-1/2, 1/2]`: `φ(z) = ∑_{w ∈ ℤ} (∫ φ(x) e(-wx) dx) e(wz)`. -/
theorem hasSum_fourier_of_support {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ x, 1 / 2 ≤ |x| → φ x = 0) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    HasSum (fun w : ℤ => (∫ x : ℝ, φ x * e (-(w * x))) * e (w * z)) (φ z) := by
  have hφc : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)) ?_
    intro x hx
    apply hsupp
    by_contra h
    exact hx (abs_le.1 (not_le.1 h).le)
  have h := ss_hasSum_poisson hφ hφc z
  have hsum : ∑' n : ℤ, φ (z + n) = φ z := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      apply hsupp
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have h2 := abs_sub_abs_le_abs_sub (n : ℝ) (-z)
      rw [abs_neg, sub_neg_eq_add, add_comm] at h2
      linarith
  rwa [hsum] at h

/-- Riemann sums: `N⁻¹ ∑_{k ∈ ℤ} χ(k/N) → ∫ χ`. -/
theorem tendsto_riemannSum {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑' k : ℤ, χ (k / N)) atTop (𝓝 (∫ x, χ x)) := by
  obtain ⟨R, -, -, K, hK, hbound⟩ := ss_ibp hχ hχc (le_refl 0)
  have hS : Summable (fun ℓ : ℤ => 1 / (ℓ : ℝ) ^ 2) := Real.summable_one_div_int_pow.2 one_lt_two
  set S := ∑' ℓ : ℤ, 1 / (ℓ : ℝ) ^ 2
  have hS0 : 0 ≤ S := tsum_nonneg fun ℓ => by positivity
  have key : ∀ N : ℕ, 1 ≤ N →
      ‖(1 / (N : ℂ)) * ∑' k : ℤ, χ (k / N) - ∫ x, χ x‖ ≤ K * S / N := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h := ss_hasSum_riemann hχ hχc 0 hN'
    simp only [mul_zero, e_zero, mul_one] at h
    have h2 := h.sub (hasSum_ite_eq (0 : ℤ) (∫ x, χ x))
    have h3 := h2.norm_le_of_bounded (hS.hasSum.mul_left (K / (N : ℝ) ^ 2)) ?_
    · refine h3.trans ?_
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith
    · intro ℓ
      by_cases hℓ : ℓ = 0
      · subst hℓ
        simp
      · simp only [hℓ, ↓reduceIte, sub_zero]
        have hℓ' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ
        have hm : 0 < (N : ℝ) * |(ℓ : ℝ)| := by positivity
        have := hbound 0 (N * (0 - ℓ)) 0 (N * |(ℓ : ℝ)|) hm (by simp) (fun x _ => by
          rw [mul_zero, zero_mul, zero_add, abs_mul, abs_of_pos hN', zero_sub, abs_neg])
        refine this.trans (le_of_eq ?_)
        rw [mul_pow, sq_abs]
        field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (K * S))
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact key N hN

/-- For `ϑ ∉ ℤ`: `N⁻¹ ∑_{k ∈ ℤ} χ(k/N) e(kϑ) → 0`. -/
theorem tendsto_sum_mul_e_of_not_int {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ϑ : ℝ} (hϑ : ∀ n : ℤ, ϑ ≠ n) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑' k : ℤ, χ (k / N) * e (k * ϑ)) atTop (𝓝 0) := by
  obtain ⟨R, -, -, K, hK, hbound⟩ := ss_ibp hχ hχc (le_refl 0)
  have hS : Summable (fun ℓ : ℤ => 1 / |(ℓ : ℝ) + -ϑ| ^ (2 : ℝ)) :=
    (Real.summable_one_div_int_add_rpow (-ϑ) 2).2 one_lt_two
  set S := ∑' ℓ : ℤ, 1 / |(ℓ : ℝ) + -ϑ| ^ (2 : ℝ)
  have hS0 : 0 ≤ S := tsum_nonneg fun ℓ => by positivity
  have key : ∀ N : ℕ, 1 ≤ N →
      ‖(1 / (N : ℂ)) * ∑' k : ℤ, χ (k / N) * e (k * ϑ)‖ ≤ K * S / N := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h := ss_hasSum_riemann hχ hχc ϑ hN'
    have h3 := h.norm_le_of_bounded (hS.hasSum.mul_left (K / (N : ℝ) ^ 2)) ?_
    · refine h3.trans ?_
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith
    · intro ℓ
      have hℓ : ϑ - ℓ ≠ 0 := sub_ne_zero.2 (hϑ ℓ)
      have hm : 0 < (N : ℝ) * |ϑ - ℓ| := mul_pos hN' (abs_pos.2 hℓ)
      have := hbound 0 (N * (ϑ - ℓ)) 0 (N * |ϑ - ℓ|) hm (by simp) (fun x _ => by
          rw [mul_zero, zero_mul, zero_add, abs_mul, abs_of_pos hN'])
      refine this.trans (le_of_eq ?_)
      rw [Real.rpow_two, mul_pow, sq_abs, show (ℓ : ℝ) + -ϑ = -(ϑ - ℓ) by ring, abs_neg, sq_abs]
      field_simp
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (K * S))
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact key N hN

/-- The `ℓ`-th Poisson term in Lemma 3.4, written in the form used by Lemma 3.3. -/
lemma ss_sps_term (χ : ℝ → ℂ) (xs lam b : ℝ) {N : ℝ} (hN : 0 < N) (ℓ : ℤ) :
    (1 / (Real.sqrt N : ℂ)) * ((N : ℂ) * ∫ t : ℝ, χ t *
      e ((fun y : ℝ => b * y + N * lam / 2 * (y / N - xs) ^ 2) (N * t) - ℓ * (N * t))) =
    (Real.sqrt N : ℂ) * e (N * lam * xs ^ 2 / 2) *
      ∫ t : ℝ, χ t * e (N * lam * t ^ 2 / 2 - (N * (ℓ - b + lam * xs)) * t) := by
  have hsq : (Real.sqrt N : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hN).ne'
  have hNN : (N : ℂ) = (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN.le]
  have hint : ∀ t : ℝ, χ t * e ((fun y : ℝ => b * y + N * lam / 2 * (y / N - xs) ^ 2) (N * t) -
      ℓ * (N * t)) = e (N * lam * xs ^ 2 / 2) *
        (χ t * e (N * lam * t ^ 2 / 2 - (N * (ℓ - b + lam * xs)) * t)) := by
    intro t
    rw [mul_left_comm (e _), ← e_add]
    congr 2
    simp only
    rw [mul_div_cancel_left₀ t hN.ne']
    ring
  simp_rw [hint, MeasureTheory.integral_const_mul]
  rw [hNN]
  field_simp

/-- The main term of Lemma 3.3 for `T = N`, `u = N(ℓ - b + λx_*)`, matched with Lemma 3.4. -/
lemma ss_sps_main (χ : ℝ → ℂ) (xs lam b : ℝ) (hlam : lam ≠ 0) {N : ℝ} (hN : 0 < N) (ℓ : ℤ) :
    (Real.sqrt N : ℂ) * e (N * lam * xs ^ 2 / 2) *
      (e (Real.sign lam / 8 - (N * (ℓ - b + lam * xs)) ^ 2 / (2 * N * lam)) /
        (Real.sqrt (N * |lam|) : ℂ) * χ (N * (ℓ - b + lam * xs) / (N * lam))) =
    (1 / Real.sqrt |lam| : ℂ) * (χ (xs + (ℓ - b) / lam) *
      e (Real.sign lam / 8 + N * ((b - ℓ) * xs - (b - ℓ) ^ 2 / (2 * lam)))) := by
  have h1 : N * (ℓ - b + lam * xs) / (N * lam) = xs + (ℓ - b) / lam := by
    field_simp; ring
  have h2 : N * lam * xs ^ 2 / 2 + (Real.sign lam / 8 - (N * (ℓ - b + lam * xs)) ^ 2 /
      (2 * N * lam)) = Real.sign lam / 8 + N * ((b - ℓ) * xs - (b - ℓ) ^ 2 / (2 * lam)) := by
    field_simp; ring
  have h3 : Real.sqrt (N * |lam|) = Real.sqrt N * Real.sqrt |lam| := Real.sqrt_mul hN.le _
  have hs1 : (Real.sqrt N : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hN).ne'
  have hs2 : (Real.sqrt |lam| : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (abs_pos.2 hlam)).ne'
  rw [h1, h3, ← h2, e_add, Complex.ofReal_mul]
  field_simp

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
  obtain ⟨R, hR0, hsupp, K, hK, hbound⟩ := ss_ibp hχ hχc (abs_nonneg lam)
  obtain ⟨C3, hC3⟩ := stationary_phase_integral hχ hχc hlam
  obtain ⟨B0, hB0⟩ := hJ.exists_bound_of_continuousOn continuousOn_id
  set B := max B0 0
  have hB : ∀ b ∈ J, |b| ≤ B := fun b hb => (hB0 b hb).trans (le_max_left _ _)
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  set C0 := |lam| * (R + |xs|) + B with hC0def
  have hC0 : 0 ≤ C0 := by positivity
  set L : ℕ := ⌈2 * C0⌉₊
  have hL : 2 * C0 ≤ L := Nat.le_ceil _
  have hS : Summable (fun ℓ : ℤ => 1 / (ℓ : ℝ) ^ 2) := Real.summable_one_div_int_pow.2 one_lt_two
  set S := ∑' ℓ : ℤ, 1 / (ℓ : ℝ) ^ 2
  have hphase : ∀ b ∈ J, ∀ x, |x| ≤ R → |lam * (x - xs) + b| ≤ C0 := by
    intro b hb x hx
    calc |lam * (x - xs) + b| ≤ |lam * (x - xs)| + |b| := abs_add_le _ _
      _ = |lam| * |x - xs| + |b| := by rw [abs_mul]
      _ ≤ |lam| * (R + |xs|) + B := by
        gcongr
        · exact (abs_sub _ _).trans (by linarith)
        · exact hB b hb
  refine ⟨L, (Finset.Icc (-(L : ℤ)) L).card * C3 + 4 * K * S, ?_, ?_⟩
  · intro b hb ℓ hℓ
    apply hsupp
    have hℓ' : (L : ℝ) < |(ℓ : ℝ)| := by exact_mod_cast hℓ
    have h1 : lam * (xs + (ℓ - b) / lam) = lam * xs + ℓ - b := by field_simp; ring
    have h2 : |lam| * |xs + (ℓ - b) / lam| = |lam * xs + ℓ - b| := by rw [← abs_mul, h1]
    have h3 : |(ℓ : ℝ)| ≤ |lam * xs + ℓ - b| + |lam| * |xs| + |b| := by
      have h5 := abs_add_le (lam * xs + ℓ - b) (b - lam * xs)
      have h4 := abs_sub b (lam * xs)
      rw [abs_mul] at h4
      rw [show lam * xs + ℓ - b + (b - lam * xs) = (ℓ : ℝ) by ring] at h5
      linarith
    have hb' := hB b hb
    have hlam' : 0 < |lam| := abs_pos.2 hlam
    by_contra hcon
    rw [not_lt] at hcon
    have h6 : |lam| * |xs + (ℓ - b) / lam| ≤ |lam| * R := by gcongr
    have h7 : C0 = |lam| * R + |lam| * |xs| + B := by rw [hC0def]; ring
    linarith
  · intro N hN b hb
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hP : ContDiff ℝ ∞ (fun y : ℝ => b * y + N * lam / 2 * (y / N - xs) ^ 2) := by fun_prop
    have hA : HasSum (fun ℓ : ℤ => (Real.sqrt N : ℂ) * e (N * lam * xs ^ 2 / 2) *
        ∫ t : ℝ, χ t * e (N * lam * t ^ 2 / 2 - (N * (ℓ - b + lam * xs)) * t))
        ((1 / Real.sqrt N : ℂ) *
          ∑' k : ℤ, χ (k / N) * e (b * k + N * lam / 2 * (k / N - xs) ^ 2)) := by
      have h := (ss_hasSum_poisson_scaled hχ hχc hP hN').mul_left (1 / (Real.sqrt N : ℂ))
      convert h using 1
      funext ℓ
      exact (ss_sps_term χ xs lam b hN' ℓ).symm
    have hB' : HasSum (fun ℓ : ℤ => if ℓ ∈ Finset.Icc (-(L : ℤ)) L then
          (1 / Real.sqrt |lam| : ℂ) * (χ (xs + (ℓ - b) / lam) *
            e (Real.sign lam / 8 + N * ((b - ℓ) * xs - (b - ℓ) ^ 2 / (2 * lam)))) else 0)
        ((1 / Real.sqrt |lam| : ℂ) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) L, χ (xs + (ℓ - b) / lam) *
          e (Real.sign lam / 8 + N * ((b - ℓ) * xs - (b - ℓ) ^ 2 / (2 * lam)))) := by
      have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
        (s := Finset.Icc (-(L : ℤ)) L)
        (f := fun ℓ : ℤ => if ℓ ∈ Finset.Icc (-(L : ℤ)) L then
          (1 / Real.sqrt |lam| : ℂ) * (χ (xs + (ℓ - b) / lam) *
            e (Real.sign lam / 8 + N * ((b - ℓ) * xs - (b - ℓ) ^ 2 / (2 * lam)))) else 0)
        (fun ℓ hℓ => ite_eq_right hℓ)
      rw [Finset.sum_ite_mem, Finset.inter_self, ← Finset.mul_sum] at h
      exact h
    have hG : HasSum (fun ℓ : ℤ => (if ℓ ∈ Finset.Icc (-(L : ℤ)) L then C3 / (N : ℝ) else 0) +
        4 * K / N * (1 / (ℓ : ℝ) ^ 2))
        ((Finset.Icc (-(L : ℤ)) L).card * C3 / N + 4 * K / N * S) := by
      have h1 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
        (s := Finset.Icc (-(L : ℤ)) L)
        (f := fun ℓ : ℤ => if ℓ ∈ Finset.Icc (-(L : ℤ)) L then C3 / (N : ℝ) else 0)
        (fun ℓ hℓ => ite_eq_right hℓ)
      have h2 := hS.hasSum.mul_left (4 * K / N)
      have hval : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) L,
          (if ℓ ∈ Finset.Icc (-(L : ℤ)) L then C3 / (N : ℝ) else 0) =
          (Finset.Icc (-(L : ℤ)) L).card * C3 / N := by
        rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hval] at h1
      exact h1.add h2
    refine (hA.sub hB' |>.norm_le_of_bounded hG ?_).trans (le_of_eq ?_)
    · intro ℓ
      by_cases hℓ : ℓ ∈ Finset.Icc (-(L : ℤ)) L
      · rw [ite_eq_left hℓ, ite_eq_left hℓ]
        have hmain := ss_sps_main χ xs lam b hlam hN' ℓ
        have hle : ‖(Real.sqrt N : ℂ) * e (N * lam * xs ^ 2 / 2) *
            (∫ t : ℝ, χ t * e (N * lam * t ^ 2 / 2 - (N * (ℓ - b + lam * xs)) * t)) -
            (1 / Real.sqrt |lam| : ℂ) * (χ (xs + (ℓ - b) / lam) *
              e (Real.sign lam / 8 + N * ((b - ℓ) * xs - (b - ℓ) ^ 2 / (2 * lam))))‖
            ≤ C3 / N := by
          rw [← hmain, ← mul_sub, norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN'
          calc Real.sqrt N * ‖_‖ ≤ Real.sqrt N * (C3 / (N * Real.sqrt N)) := by
                gcongr; exact hC3 N hN' (N * (ℓ - b + lam * xs))
            _ = C3 / N := by field_simp
        have : 0 ≤ 4 * K / N * (1 / (ℓ : ℝ) ^ 2) := by positivity
        linarith
      · rw [ite_eq_right hℓ, ite_eq_right hℓ, sub_zero, zero_add]
        have hℓL : (L : ℤ) < |ℓ| := by
          rw [Finset.mem_Icc, ← abs_le] at hℓ
          exact not_le.1 hℓ
        have hℓR : (L : ℝ) < |(ℓ : ℝ)| := by exact_mod_cast hℓL
        have hℓ0 : ℓ ≠ 0 := by
          rintro rfl
          rw [abs_zero] at hℓL
          omega
        have hℓ0' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ0
        have hℓ1 : (1 : ℝ) ≤ |(ℓ : ℝ)| := by exact_mod_cast Int.one_le_abs hℓ0
        have hm : 0 < (N : ℝ) * |(ℓ : ℝ)| / 2 := by positivity
        have hJeq : (∫ t : ℝ, χ t * e (N * lam * t ^ 2 / 2 - (N * (ℓ - b + lam * xs)) * t)) =
            ∫ t : ℝ, χ t * e ((N * lam / 2) * t ^ 2 + (-(N * (ℓ - b + lam * xs))) * t + 0) := by
          have : ∀ t : ℝ, N * lam * t ^ 2 / 2 - (N * (ℓ - b + lam * xs)) * t =
              (N * lam / 2) * t ^ 2 + (-(N * (ℓ - b + lam * xs))) * t + 0 := fun t => by ring
          simp_rw [this]
        have hIBP := hbound (N * lam / 2) (-(N * (ℓ - b + lam * xs))) 0 (N * |(ℓ : ℝ)| / 2) hm
          ?_ ?_
        · rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), hJeq]
          have hsqrt : Real.sqrt N ≤ N := (Real.sqrt_le_left hN'.le).2 (by nlinarith)
          calc Real.sqrt N * ‖∫ t : ℝ, χ t *
                e ((N * lam / 2) * t ^ 2 + (-(N * (ℓ - b + lam * xs))) * t + 0)‖
              ≤ Real.sqrt N * (K / (N * |(ℓ : ℝ)| / 2) ^ 2) := by gcongr
            _ ≤ N * (K / (N * |(ℓ : ℝ)| / 2) ^ 2) := by gcongr
            _ = 4 * K / N * (1 / (ℓ : ℝ) ^ 2) := by
              rw [div_pow, mul_pow, sq_abs]
              field_simp
              ring
        · rw [abs_div, abs_mul, abs_of_pos hN', abs_two]
          nlinarith [mul_nonneg (mul_nonneg hN'.le (abs_nonneg lam)) (sub_nonneg.2 hℓ1)]
        · intro x hx
          have h1 := hphase b hb x hx
          have h2 : |(ℓ : ℝ)| - |lam * (x - xs) + b| ≤ |lam * (x - xs) + b - ℓ| := by
            have := abs_sub_abs_le_abs_sub (ℓ : ℝ) (lam * (x - xs) + b)
            rwa [abs_sub_comm] at this
          rw [show 2 * (N * lam / 2) * x + -(N * (ℓ - b + lam * xs)) =
            N * (lam * (x - xs) + b - ℓ) by ring, abs_mul, abs_of_pos hN']
          have hLC : 2 * C0 ≤ |(ℓ : ℝ)| := hL.trans hℓR.le
          have hY : |(ℓ : ℝ)| / 2 ≤ |lam * (x - xs) + b - ℓ| := by linarith
          calc (N : ℝ) * |(ℓ : ℝ)| / 2 = N * (|(ℓ : ℝ)| / 2) := by ring
            _ ≤ N * |lam * (x - xs) + b - ℓ| := by gcongr
    · ring

end BourgainL1
