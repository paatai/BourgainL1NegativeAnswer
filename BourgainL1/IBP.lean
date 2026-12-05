import BourgainL1.Basic

/-!
# Non-stationary phase: two integrations by parts

If `χ` is `C²`, vanishes outside `[-R, R]`, and the quadratic phase
`φ(x) = αx² + βx + γ` satisfies `|φ'(x)| ≥ m > 0` on `[-R, R]`, then
`∫ χ e(φ) = (2πi)⁻² ∫ (χ''/φ'² - 3φ''χ'/φ'³ + 3φ''²χ/φ'⁴) e(φ)`, hence the bound below.
This is the integration by parts used in Section 5 ("Tails") and in the proof of Lemma 3.4.

We write `d = φ' = 2αx + β`, `c = 2πi`, `u₁ = χ/(c d)`, `u₂ = (χ' d - 2αχ)/(c² d³)` and
`w = (χ'' d² - 6αχ' d + 12α²χ)/(c² d⁴)`; then `((u₁ - u₂) e(φ))' = (χ - w) e(φ)` where `d ≠ 0`,
and `u₁, u₂` vanish at `±R`.
-/

open Complex Real MeasureTheory Filter Topology Set intervalIntegral
open scoped ContDiff

noncomputable section

namespace BourgainL1

private lemma ibp_eq_zero_of_Ioi {f : ℝ → ℂ} (hf : Continuous f) {a : ℝ}
    (h : ∀ x, a < x → f x = 0) : f a = 0 := by
  have hcl : IsClosed {x | f x = 0} := isClosed_eq hf continuous_const
  have : closure (Ioi a) ⊆ {x | f x = 0} := hcl.closure_subset_iff.2 fun x hx => h x hx
  exact this (by rw [closure_Ioi]; exact self_mem_Ici)

private lemma ibp_eq_zero_of_Iio {f : ℝ → ℂ} (hf : Continuous f) {a : ℝ}
    (h : ∀ x, x < a → f x = 0) : f a = 0 := by
  have hcl : IsClosed {x | f x = 0} := isClosed_eq hf continuous_const
  have : closure (Iio a) ⊆ {x | f x = 0} := hcl.closure_subset_iff.2 fun x hx => h x hx
  exact this (by rw [closure_Iio]; exact self_mem_Iic)

private lemma ibp_alg (χ0 χ1 χ2 D c a E : ℂ) (hD : D ≠ 0) (hc : c ≠ 0) :
    ((χ1 * (c * D) - χ0 * (c * a)) / (c * D) ^ 2 -
        ((χ2 * D + χ1 * a - a * χ1) * (c ^ 2 * D ^ 3) -
          (χ1 * D - a * χ0) * (c ^ 2 * ((3 : ℕ) * D ^ 2 * a))) / (c ^ 2 * D ^ 3) ^ 2) * E +
      (χ0 / (c * D) - (χ1 * D - a * χ0) / (c ^ 2 * D ^ 3)) * (c * D * E) =
    (χ0 - (χ2 * D ^ 2 - 3 * a * χ1 * D + 3 * a ^ 2 * χ0) / (c ^ 2 * D ^ 4)) * E := by
  push_cast
  field_simp
  ring

/-- Two integrations by parts against a non-stationary quadratic phase. -/
theorem norm_integral_mul_e_quadratic_le {χ : ℝ → ℂ} (hχ : ContDiff ℝ 2 χ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ x, R < |x| → χ x = 0) {α β γ m : ℝ} (hm : 0 < m)
    (hφ' : ∀ x, |x| ≤ R → m ≤ |2 * α * x + β|) {C₀ C₁ C₂ : ℝ}
    (h0 : ∀ x, ‖χ x‖ ≤ C₀) (h1 : ∀ x, ‖deriv χ x‖ ≤ C₁) (h2 : ∀ x, ‖deriv (deriv χ) x‖ ≤ C₂) :
    ‖∫ x : ℝ, χ x * e (α * x ^ 2 + β * x + γ)‖ ≤
      2 * R / (4 * π ^ 2) * (C₂ / m ^ 2 + 6 * |α| * C₁ / m ^ 3 + 12 * α ^ 2 * C₀ / m ^ 4) := by
  -- notation (opaque abbreviations)
  obtain ⟨χ', hχ'def⟩ : ∃ f : ℝ → ℂ, f = deriv χ := ⟨_, rfl⟩
  obtain ⟨χ'', hχ''def⟩ : ∃ f : ℝ → ℂ, f = deriv (deriv χ) := ⟨_, rfl⟩
  rw [← hχ'def] at h1
  rw [← hχ''def] at h2
  obtain ⟨E, hEdef⟩ : ∃ f : ℝ → ℂ, f = fun x => e (α * x ^ 2 + β * x + γ) := ⟨_, rfl⟩
  obtain ⟨d, hddef⟩ : ∃ f : ℝ → ℂ, f = fun x => ((2 * α * x + β : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ z : ℂ, z = 2 * π * I := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ z : ℂ, z = ((2 * α : ℝ) : ℂ) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hcdef]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hpi, Complex.I_ne_zero]
  -- regularity of `χ`
  have hχ1 : ContDiff ℝ 1 χ' := by
    have := hχ.iterate_deriv' 1 1
    rw [hχ'def]; simpa using this
  have hχc : Continuous χ := hχ.continuous
  have hχ'c : Continuous χ' := hχ1.continuous
  have hχ''c : Continuous χ'' := by
    have := hχ.iterate_deriv' 0 2
    rw [hχ''def]; simpa using this.continuous
  have hdχ : ∀ x, HasDerivAt χ (χ' x) x := fun x => by
    rw [hχ'def]; exact ((hχ.differentiable (by norm_num)) x).hasDerivAt
  have hdχ' : ∀ x, HasDerivAt χ' (χ'' x) x := fun x => by
    have : χ'' = deriv χ' := by rw [hχ''def, hχ'def]
    rw [this]; exact ((hχ1.differentiable (by norm_num)) x).hasDerivAt
  -- `χ`, `χ'` vanish at `±R`
  have hzero_Ioi : ∀ x, R < x → χ x = 0 := fun x hx =>
    hsupp x (by rw [abs_of_pos (by linarith)]; exact hx)
  have hzero_Iio : ∀ x, x < -R → χ x = 0 := fun x hx =>
    hsupp x (by rw [abs_of_neg (by linarith)]; linarith)
  have hχR : χ R = 0 := ibp_eq_zero_of_Ioi hχc hzero_Ioi
  have hχmR : χ (-R) = 0 := ibp_eq_zero_of_Iio hχc hzero_Iio
  have hχ'R : χ' R = 0 := by
    apply ibp_eq_zero_of_Ioi hχ'c
    intro x hx
    have : χ =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
      eventually_of_mem (Ioi_mem_nhds hx) fun y hy => hzero_Ioi y hy
    rw [hχ'def, this.deriv_eq]; simp
  have hχ'mR : χ' (-R) = 0 := by
    apply ibp_eq_zero_of_Iio hχ'c
    intro x hx
    have : χ =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
      eventually_of_mem (Iio_mem_nhds hx) fun y hy => hzero_Iio y hy
    rw [hχ'def, this.deriv_eq]; simp
  -- derivatives of `d` and `E`
  have hdd : ∀ x, HasDerivAt d a x := by
    intro x
    have h := (((hasDerivAt_id x).const_mul (2 * α)).add_const β).ofReal_comp
    rw [hddef, hadef]
    simpa using h
  have hdE : ∀ x, HasDerivAt E (c * d x * E x) x := by
    intro x
    have hφ : HasDerivAt (fun x : ℝ => α * x ^ 2 + β * x + γ) (2 * α * x + β) x := by
      have := (((hasDerivAt_pow 2 x).const_mul α).add ((hasDerivAt_id x).const_mul β)).add_const γ
      convert this using 1; simp; ring
    have := (hasDerivAt_e (α * x ^ 2 + β * x + γ)).scomp x hφ
    have hfun : E = e ∘ fun x => α * x ^ 2 + β * x + γ := by rw [hEdef]; rfl
    rw [hfun]
    convert this using 1
    simp only [hddef, hcdef, Complex.real_smul, Function.comp_apply]; push_cast; ring
  have hdc : Continuous d := by rw [hddef]; fun_prop
  have hEc : Continuous E := by rw [hEdef]; exact continuous_e.comp (by fun_prop)
  have hEn : ∀ x, ‖E x‖ = 1 := fun x => by rw [hEdef]; exact norm_e _
  -- `d ≠ 0` on `[-R, R]`
  have hd0 : ∀ x ∈ uIcc (-R) R, d x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have habs : |x| ≤ R := abs_le.2 ⟨hx.1, hx.2⟩
    have := hφ' x habs
    rw [hddef]
    simp only [ne_eq, Complex.ofReal_eq_zero]
    intro h; rw [h, abs_zero] at this; linarith
  -- the functions `u₁`, `u₂`, `w`, `G`
  obtain ⟨u₁, hu₁⟩ : ∃ f : ℝ → ℂ, f = fun x => χ x / (c * d x) := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂⟩ : ∃ f : ℝ → ℂ, f = fun x => (χ' x * d x - a * χ x) / (c ^ 2 * d x ^ 3) :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ f : ℝ → ℂ, f = fun x =>
      (χ'' x * d x ^ 2 - 3 * a * χ' x * d x + 3 * a ^ 2 * χ x) / (c ^ 2 * d x ^ 4) := ⟨_, rfl⟩
  -- `((u₁ - u₂) E)' = (χ - w) E` on `[-R, R]`
  have hGderiv : ∀ x ∈ uIcc (-R) R,
      HasDerivAt (fun x => (u₁ x - u₂ x) * E x) ((χ x - w x) * E x) x := by
    intro x hx
    have hdx := hd0 x hx
    have h1' : HasDerivAt u₁ ((χ' x * (c * d x) - χ x * (c * a)) / (c * d x) ^ 2) x := by
      rw [hu₁]; exact (hdχ x).div ((hdd x).const_mul c) (mul_ne_zero hc0 hdx)
    have hnum : HasDerivAt (fun x => χ' x * d x - a * χ x)
        (χ'' x * d x + χ' x * a - a * χ' x) x :=
      ((hdχ' x).mul (hdd x)).sub ((hdχ x).const_mul a)
    have hden : HasDerivAt (fun x => c ^ 2 * d x ^ 3) (c ^ 2 * ((3 : ℕ) * d x ^ 2 * a)) x :=
      ((hdd x).pow 3).const_mul (c ^ 2)
    have h2' : HasDerivAt u₂ (((χ'' x * d x + χ' x * a - a * χ' x) * (c ^ 2 * d x ^ 3) -
        (χ' x * d x - a * χ x) * (c ^ 2 * ((3 : ℕ) * d x ^ 2 * a))) / (c ^ 2 * d x ^ 3) ^ 2) x := by
      rw [hu₂]; exact hnum.div hden (mul_ne_zero (pow_ne_zero 2 hc0) (pow_ne_zero 3 hdx))
    have hprod := (h1'.sub h2').mul (hdE x)
    refine hprod.congr_deriv ?_
    have e1 : u₁ x = χ x / (c * d x) := by rw [hu₁]
    have e2 : u₂ x = (χ' x * d x - a * χ x) / (c ^ 2 * d x ^ 3) := by rw [hu₂]
    have e3 : w x = (χ'' x * d x ^ 2 - 3 * a * χ' x * d x + 3 * a ^ 2 * χ x) /
        (c ^ 2 * d x ^ 4) := by rw [hw]
    rw [Pi.sub_apply, e1, e2, e3]
    exact ibp_alg (χ x) (χ' x) (χ'' x) (d x) c a (E x) hdx hc0
  -- integrability on `[-R, R]`
  have hwcont : ContinuousOn w (uIcc (-R) R) := by
    have hn : Continuous fun x => χ'' x * d x ^ 2 - 3 * a * χ' x * d x + 3 * a ^ 2 * χ x :=
      ((hχ''c.mul (hdc.pow 2)).sub (((continuous_const.mul hχ'c)).mul hdc)).add
        (continuous_const.mul hχc)
    have hd' : Continuous fun x => c ^ 2 * d x ^ 4 := continuous_const.mul (hdc.pow 4)
    rw [hw]
    exact hn.continuousOn.div hd'.continuousOn fun x hx =>
      mul_ne_zero (pow_ne_zero 2 hc0) (pow_ne_zero 4 (hd0 x hx))
  have hint1 : IntervalIntegrable (fun x => χ x * E x) volume (-R) R :=
    (hχc.mul hEc).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x => w x * E x) volume (-R) R :=
    (hwcont.mul hEc.continuousOn).intervalIntegrable
  have hint3 : IntervalIntegrable (fun x => (χ x - w x) * E x) volume (-R) R := by
    have : (fun x => (χ x - w x) * E x) = fun x => χ x * E x - w x * E x := by
      funext x; ring
    rw [this]; exact hint1.sub hint2
  -- FTC: `∫_{-R}^{R} (χ - w) E = G R - G (-R) = 0`
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv hint3
  have hu₁R : u₁ R = 0 := by rw [hu₁]; simp [hχR]
  have hu₂R : u₂ R = 0 := by rw [hu₂]; simp [hχR, hχ'R]
  have hu₁mR : u₁ (-R) = 0 := by rw [hu₁]; simp [hχmR]
  have hu₂mR : u₂ (-R) = 0 := by rw [hu₂]; simp [hχmR, hχ'mR]
  simp only [hu₁R, hu₂R, hu₁mR, hu₂mR, sub_self, zero_mul] at hFTC
  have heq : ∫ x in (-R)..R, χ x * E x = ∫ x in (-R)..R, w x * E x := by
    have : ∫ x in (-R)..R, (χ x - w x) * E x =
        (∫ x in (-R)..R, χ x * E x) - ∫ x in (-R)..R, w x * E x := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [this] at hFTC
    exact sub_eq_zero.1 hFTC
  -- the integral over `ℝ` equals the integral over `[-R, R]`
  have hreal : ∫ x : ℝ, χ x * E x = ∫ x in (-R)..R, χ x * E x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · rcases hx.lt_or_eq with hx | hx
      · rw [hzero_Iio x hx, zero_mul]
      · rw [hx, hχmR, zero_mul]
    · rw [hzero_Ioi x hx, zero_mul]
  -- pointwise bound on `w`
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = (C₂ / m ^ 2 + 6 * |α| * C₁ / m ^ 3 + 12 * α ^ 2 * C₀ / m ^ 4) / (4 * π ^ 2) :=
    ⟨_, rfl⟩
  have hna : ‖a‖ = 2 * |α| := by
    rw [hadef, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  have hc2 : ‖c ^ 2‖ = 4 * π ^ 2 := by
    rw [norm_pow, hcdef]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]; ring
  have hwle : ∀ x ∈ Set.uIoc (-R) R, ‖w x * E x‖ ≤ B := by
    intro x hx
    have hx' : x ∈ uIcc (-R) R := uIoc_subset_uIcc hx
    have hdx := hd0 x hx'
    rw [uIcc_of_le (by linarith)] at hx'
    have hmx : m ≤ ‖d x‖ := by
      rw [hddef]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      exact hφ' x (abs_le.2 ⟨hx'.1, hx'.2⟩)
    have e3 : w x = (χ'' x * d x ^ 2 - 3 * a * χ' x * d x + 3 * a ^ 2 * χ x) /
        (c ^ 2 * d x ^ 4) := by rw [hw]
    rw [norm_mul, hEn, mul_one, e3, norm_div, norm_mul, hc2, norm_pow]
    have hdpos : 0 < ‖d x‖ := lt_of_lt_of_le hm hmx
    obtain ⟨D, hD⟩ : ∃ D, D = ‖d x‖ := ⟨_, rfl⟩
    rw [← hD] at hmx hdpos ⊢
    have hnum : ‖χ'' x * d x ^ 2 - 3 * a * χ' x * d x + 3 * a ^ 2 * χ x‖ ≤
        C₂ * D ^ 2 + 6 * |α| * C₁ * D + 12 * α ^ 2 * C₀ := by
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_
      · rw [norm_mul, norm_pow, ← hD]
        exact mul_le_mul_of_nonneg_right (h2 x) (by positivity)
      · rw [norm_mul, norm_mul, norm_mul, ← hD]
        have : ‖(3 : ℂ)‖ * ‖a‖ = 6 * |α| := by rw [hna]; simp; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 x) (by positivity))
          hdpos.le
      · rw [norm_mul, norm_mul, norm_pow]
        have : ‖(3 : ℂ)‖ * ‖a‖ ^ 2 = 12 * α ^ 2 := by
          rw [hna]; simp; rw [mul_pow, sq_abs]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (h0 x) (by positivity)
    have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans (h0 x)
    have hC1 : 0 ≤ C₁ := (norm_nonneg _).trans (h1 x)
    have hC2 : 0 ≤ C₂ := (norm_nonneg _).trans (h2 x)
    rw [div_le_iff₀ (by positivity), hB]
    have hD2 : m ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hm.le hmx 2
    have hD3 : m ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ hm.le hmx 3
    have hD4 : m ^ 4 ≤ D ^ 4 := pow_le_pow_left₀ hm.le hmx 4
    have key : C₂ * D ^ 2 + 6 * |α| * C₁ * D + 12 * α ^ 2 * C₀ ≤
        (C₂ / m ^ 2 + 6 * |α| * C₁ / m ^ 3 + 12 * α ^ 2 * C₀ / m ^ 4) * D ^ 4 := by
      have e1 : C₂ * D ^ 2 ≤ C₂ / m ^ 2 * D ^ 4 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : C₂ * D ^ 2 * m ^ 2 ≤ C₂ * D ^ 2 * D ^ 2 :=
          mul_le_mul_of_nonneg_left hD2 (by positivity)
        nlinarith
      have e2 : 6 * |α| * C₁ * D ≤ 6 * |α| * C₁ / m ^ 3 * D ^ 4 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : 6 * |α| * C₁ * D * m ^ 3 ≤ 6 * |α| * C₁ * D * D ^ 3 :=
          mul_le_mul_of_nonneg_left hD3 (by positivity)
        nlinarith
      have e3 : 12 * α ^ 2 * C₀ ≤ 12 * α ^ 2 * C₀ / m ^ 4 * D ^ 4 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hD4 (by positivity)
      linarith
    calc ‖χ'' x * d x ^ 2 - 3 * a * χ' x * d x + 3 * a ^ 2 * χ x‖
        ≤ C₂ * D ^ 2 + 6 * |α| * C₁ * D + 12 * α ^ 2 * C₀ := hnum
      _ ≤ (C₂ / m ^ 2 + 6 * |α| * C₁ / m ^ 3 + 12 * α ^ 2 * C₀ / m ^ 4) * D ^ 4 := key
      _ = (C₂ / m ^ 2 + 6 * |α| * C₁ / m ^ 3 + 12 * α ^ 2 * C₀ / m ^ 4) / (4 * π ^ 2) *
            (4 * π ^ 2 * D ^ 4) := by field_simp
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hwle
  have hEeq : (fun x => χ x * e (α * x ^ 2 + β * x + γ)) = fun x => χ x * E x := by rw [hEdef]
  rw [hEeq, hreal, heq]
  calc ‖∫ x in (-R)..R, w x * E x‖ ≤ B * |R - -R| := hbound
    _ = 2 * R / (4 * π ^ 2) * (C₂ / m ^ 2 + 6 * |α| * C₁ / m ^ 3 + 12 * α ^ 2 * C₀ / m ^ 4) := by
        rw [hB, show R - -R = 2 * R by ring, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * R)]
        ring

end BourgainL1
