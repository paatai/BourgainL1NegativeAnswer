import BourgainL1.Basic

/-!
# Lemma 3.3 (= AMM, Lemma 4.2): stationary phase for an integral

For `g ∈ C_c^∞(ℝ)` and `b ≠ 0`, as `T → ∞`, uniformly in `u ∈ ℝ`,
`∫ g(x) e(Tbx²/2 - ux) dx = e(sgn(b)/8 - u²/(2Tb)) / √(T|b|) · (g(u/(Tb)) + O_{g,b}(T⁻¹))`.

We prove the explicit form: for all `T > 0` and all `u`, the difference between the two sides is
at most `C / (T √T)` with `C` depending only on `g` and `b`
(the proof of Appendix A gives `C = π ∫ ξ² |ĝ(ξ)| dξ / |b|^{3/2}`).

## Proof outline (Appendix A)

With `β = Tb` and `ĝ = 𝓕 g` (a Schwartz function), `spi_key_identity` shows
`∫ g(x) e(βx²/2 - ux) dx = (i/β)^{1/2} ∫ ĝ(ξ) e(-(ξ - u)²/(2β)) dξ`, by regularizing the chirp
with `a = ε - iβ`: dominated convergence as `ε → 0⁺` on both sides (`spi_tendsto_regularized`,
`spi_tendsto_fourier_side`), and for `ε > 0` Fourier inversion, Fubini and the complex Gaussian
integral (`spi_gaussian_fubini`). Then `(i/β)^{1/2} = e(sgn β/8)/√|β|` (`spi_cpow_I_div`), and
`|e(t) - 1| ≤ 2π|t|` bounds the error (`spi_error_bound`).
-/

open Complex Real MeasureTheory Filter Topology
open scoped ContDiff FourierTransform SchwartzMap

noncomputable section

namespace BourgainL1

/-- `|e(t) - 1| ≤ 2π|t|`. -/
lemma spi_norm_e_sub_one_le (t : ℝ) : ‖e t - 1‖ ≤ 2 * π * |t| := by
  have h : e t = Complex.exp (I * ((2 * π * t : ℝ) : ℂ)) := by
    unfold e; congr 1; push_cast; ring
  rw [h]
  calc ‖Complex.exp (I * ((2 * π * t : ℝ) : ℂ)) - 1‖ ≤ ‖(2 * π * t : ℝ)‖ :=
        Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * π * |t| := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_two]

/-- The principal square root `(i/β)^{1/2} = e(sgn(β)/8) / √|β|` for real `β ≠ 0`. -/
lemma spi_cpow_I_div {β : ℝ} (hβ : β ≠ 0) :
    (I / β) ^ (1 / 2 : ℂ) = e (Real.sign β / 8) / (Real.sqrt |β| : ℂ) := by
  have hsqrt : ∀ r : ℝ, 0 < r → (Real.sqrt r : ℂ) = Complex.exp (Real.log r / 2) := by
    intro r hr
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
    push_cast; ring_nf
  rcases lt_or_gt_of_ne hβ with h | h
  · have h1 : I / (β : ℂ) = ((|β|⁻¹ : ℝ) : ℂ) * (-I) := by
      rw [abs_of_neg h]; push_cast
      have : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
      field_simp
    rw [h1, cpow_def_of_ne_zero (by simp [hβ]), log_ofReal_mul (by positivity) (by simp),
      log_neg_I, Real.sign_of_neg h, hsqrt _ (abs_pos.mpr hβ)]
    unfold e
    rw [← Complex.exp_sub]
    congr 1
    rw [Real.log_inv]; push_cast; ring
  · have h1 : I / (β : ℂ) = ((|β|⁻¹ : ℝ) : ℂ) * I := by
      rw [abs_of_pos h]; push_cast
      have : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
      field_simp
    rw [h1, cpow_def_of_ne_zero (by simp [hβ]), log_ofReal_mul (by positivity) I_ne_zero,
      log_I, Real.sign_of_pos h, hsqrt _ (abs_pos.mpr hβ)]
    unfold e
    rw [← Complex.exp_sub]
    congr 1
    rw [Real.log_inv]; push_cast; ring

/-- If `g(x) = ∫ G(ξ) e(ξx) dξ`, then replacing `e(ξx₀)` by `e(ξx₀) e(-ξ²/(2β))` in the
inversion integral at `x₀` changes it by at most `π/|β| ∫ ξ² |G(ξ)| dξ`. -/
lemma spi_error_bound {g G : ℝ → ℂ} (hGi : Integrable G) (hGc : Continuous G)
    (hG2 : Integrable (fun ξ : ℝ => ξ ^ 2 * ‖G ξ‖))
    (hinv : ∀ x, g x = ∫ ξ, G ξ * e (ξ * x)) {β : ℝ} (hβ : β ≠ 0) (x0 : ℝ) :
    ‖(∫ ξ, G ξ * e (ξ * x0) * e (-ξ ^ 2 / (2 * β))) - g x0‖
      ≤ π / |β| * ∫ ξ, ξ ^ 2 * ‖G ξ‖ := by
  have hc : Continuous (fun ξ : ℝ => e (ξ * x0)) :=
    continuous_e.comp (continuous_id.mul continuous_const)
  have hc2 : Continuous (fun ξ : ℝ => e (-ξ ^ 2 / (2 * β))) := continuous_e.comp (by fun_prop)
  have hi1 : Integrable (fun ξ => G ξ * e (ξ * x0) * e (-ξ ^ 2 / (2 * β))) := by
    refine hGi.norm.mono' ((hGc.mul hc).mul hc2).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, norm_e, norm_e, mul_one, mul_one]
  have hi2 : Integrable (fun ξ => G ξ * e (ξ * x0)) := by
    refine hGi.norm.mono' (hGc.mul hc).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_e, mul_one]
  rw [hinv x0, ← integral_sub hi1 hi2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hG2.const_mul _) (Eventually.of_forall fun ξ => ?_)
  have h1 : G ξ * e (ξ * x0) * e (-ξ ^ 2 / (2 * β)) - G ξ * e (ξ * x0)
      = G ξ * e (ξ * x0) * (e (-ξ ^ 2 / (2 * β)) - 1) := by ring
  rw [h1, norm_mul, norm_mul, norm_e, mul_one]
  have hb : 0 < |β| := abs_pos.mpr hβ
  calc ‖G ξ‖ * ‖e (-ξ ^ 2 / (2 * β)) - 1‖ ≤ ‖G ξ‖ * (2 * π * |-ξ ^ 2 / (2 * β)|) := by
        gcongr; exact spi_norm_e_sub_one_le _
    _ = π / |β| * (ξ ^ 2 * ‖G ξ‖) := by
        rw [abs_div, abs_neg, abs_mul, abs_two, abs_of_nonneg (sq_nonneg ξ)]
        field_simp

/-- The chirp integral `∫ g(x) e(βx²/2 - ux) dx` is the limit as `ε → 0⁺` of the integrals
regularized by the Gaussian factor `exp(-πεx²)`, i.e. with `exp(-π(ε - iβ)x² - 2πiux)`. -/
lemma spi_tendsto_regularized {g : ℝ → ℂ} (hgi : Integrable g) (β u : ℝ) :
    Tendsto (fun ε : ℝ =>
        ∫ x : ℝ, g x * cexp (-π * ((ε : ℂ) - I * β) * x ^ 2 + (-2 * π * I * u) * x + 0))
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, g x * e (β * x ^ 2 / 2 - u * x))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖) ?_ ?_ hgi.norm ?_
  · exact Eventually.of_forall fun ε =>
      hgi.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable
        (((continuous_const.mul (Complex.continuous_ofReal.pow 2)).add
          (continuous_const.mul Complex.continuous_ofReal)).add continuous_const).cexp)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : -π * ((ε : ℂ) - I * β) * x ^ 2 + (-2 * π * I * u) * x + 0
        = ((-π * ε * x ^ 2 : ℝ) : ℂ) + ((π * β * x ^ 2 - 2 * π * u * x : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero]
    have := Real.pi_pos
    have : 0 ≤ π * ε * x ^ 2 := by positivity
    linarith
  · refine Eventually.of_forall fun x => ?_
    refine Tendsto.const_mul _ ?_
    -- `fun_prop` is very slow on the constant factor `(x : ℂ) ^ 2` here.
    have hc : Continuous (fun ε : ℝ =>
        cexp (-π * ((ε : ℂ) - I * β) * x ^ 2 + (-2 * π * I * u) * x + 0)) :=
      ((((continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)).mul
        continuous_const).add continuous_const).add continuous_const).cexp
    have h0 : cexp (-π * (((0 : ℝ) : ℂ) - I * β) * x ^ 2 + (-2 * π * I * u) * x + 0)
        = e (β * x ^ 2 / 2 - u * x) := by
      unfold e; congr 1; push_cast; ring
    rw [← h0]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- For `Re a > 0`: inserting the Fourier inversion formula `g(x) = ∫ G(ξ) e(ξx) dξ`, swapping
the integrals and evaluating the Gaussian integral gives
`∫ g(x) exp(-πax² - 2πiux) dx = a^{-1/2} ∫ G(ξ) exp(-π(ξ - u)²/a) dξ`. -/
lemma spi_gaussian_fubini {g G : ℝ → ℂ} (hGi : Integrable G) (hGc : Continuous G)
    (hinv : ∀ x, g x = ∫ ξ, G ξ * e (ξ * x)) {a : ℂ} (ha : 0 < a.re) (u : ℝ) :
    ∫ x : ℝ, g x * cexp (-π * a * x ^ 2 + (-2 * π * I * u) * x + 0)
      = a⁻¹ ^ (1 / 2 : ℂ) * ∫ ξ : ℝ, G ξ * cexp (-π * (ξ - u) ^ 2 / a) := by
  have hane : a ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at ha; exact lt_irrefl _ ha
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hre : (-π * a).re < 0 := by
    have : (-π * a).re = -π * a.re := by simp
    rw [this]
    have := Real.pi_pos
    nlinarith
  have hki : Integrable (fun x : ℝ => cexp (-π * a * x ^ 2 + (-2 * π * I * u) * x + 0)) :=
    integrable_cexp_quadratic' hre _ _
  have hkc : Continuous (fun x : ℝ => cexp (-π * a * x ^ 2 + (-2 * π * I * u) * x + 0)) :=
    (((continuous_const.mul (Complex.continuous_ofReal.pow 2)).add
      (continuous_const.mul Complex.continuous_ofReal)).add continuous_const).cexp
  have hprod : Integrable (Function.uncurry fun (x ξ : ℝ) =>
      G ξ * e (ξ * x) * cexp (-π * a * x ^ 2 + (-2 * π * I * u) * x + 0))
      (volume.prod volume) := by
    refine (hki.norm.mul_prod hGi.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (((hGc.comp continuous_snd).mul
        (continuous_e.comp (continuous_snd.mul continuous_fst))).mul
          (hkc.comp continuous_fst)).aestronglyMeasurable
    · simp only [Function.uncurry]
      rw [norm_mul, norm_mul, norm_e, mul_one, mul_comm]
  -- `integral_congr_ae` rather than `congr 1`: the latter tries `rfl` on unequal `cexp` terms.
  calc ∫ x : ℝ, g x * cexp (-π * a * x ^ 2 + (-2 * π * I * u) * x + 0)
      = ∫ x : ℝ, ∫ ξ : ℝ, G ξ * e (ξ * x) * cexp (-π * a * x ^ 2 + (-2 * π * I * u) * x + 0) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        beta_reduce
        rw [hinv x, integral_mul_const]
    _ = ∫ ξ : ℝ, ∫ x : ℝ, G ξ * e (ξ * x) * cexp (-π * a * x ^ 2 + (-2 * π * I * u) * x + 0) :=
        integral_integral_swap hprod
    _ = ∫ ξ : ℝ, G ξ * ∫ x : ℝ, cexp (-π * a * x ^ 2 + 2 * π * I * (ξ - u) * x + 0) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        beta_reduce
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        beta_reduce
        have : e (ξ * x) * cexp (-π * a * x ^ 2 + (-2 * π * I * u) * x + 0)
            = cexp (-π * a * x ^ 2 + 2 * π * I * (ξ - u) * x + 0) := by
          unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [mul_assoc, this]
    _ = ∫ ξ : ℝ, G ξ * (a⁻¹ ^ (1 / 2 : ℂ) * cexp (-π * (ξ - u) ^ 2 / a)) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        beta_reduce
        have h1 : (π : ℂ) / -(-π * a) = a⁻¹ := by field_simp
        have h2 : (0 : ℂ) - (2 * π * I * (ξ - u)) ^ 2 / (4 * (-π * a))
            = -π * (ξ - u) ^ 2 / a := by
          field_simp
          ring_nf
          rw [I_sq]
          ring
        rw [integral_cexp_quadratic hre, h1, h2]
    _ = a⁻¹ ^ (1 / 2 : ℂ) * ∫ ξ : ℝ, G ξ * cexp (-π * (ξ - u) ^ 2 / a) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        beta_reduce
        ring

/-- The Fourier side of the regularization converges as `ε → 0⁺`, with `a = ε - iβ → -iβ`:
`a^{-1/2} → (i/β)^{1/2}` and `exp(-π(ξ - u)²/a) → e(-(ξ - u)²/(2β))`. -/
lemma spi_tendsto_fourier_side {G : ℝ → ℂ} (hGi : Integrable G) (hGc : Continuous G)
    {β : ℝ} (hβ : β ≠ 0) (u : ℝ) :
    Tendsto (fun ε : ℝ => ((ε : ℂ) - I * β)⁻¹ ^ (1 / 2 : ℂ) *
        ∫ ξ : ℝ, G ξ * cexp (-π * (ξ - u) ^ 2 / ((ε : ℂ) - I * β)))
      (𝓝[>] 0) (𝓝 ((I / β) ^ (1 / 2 : ℂ) * ∫ ξ : ℝ, G ξ * e (-(ξ - u) ^ 2 / (2 * β)))) := by
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have ha_ne : ∀ ε : ℝ, (ε : ℂ) - I * β ≠ 0 := by
    intro ε h
    have := congrArg Complex.im h
    simp at this
    exact hβ this
  have ha_cont : Continuous (fun ε : ℝ => (ε : ℂ) - I * β) := by fun_prop
  have ha0 : (((0 : ℝ) : ℂ) - I * β)⁻¹ = I / β := by
    rw [Complex.ofReal_zero, zero_sub]
    field_simp
    rw [I_sq]
  refine Tendsto.mul ?_ ?_
  · have hslit : (((0 : ℝ) : ℂ) - I * β)⁻¹ ∈ slitPlane := by
      rw [ha0, mem_slitPlane_iff]; right; simp [hβ]
    rw [← ha0]
    exact ((continuousAt_cpow_const hslit).tendsto.comp
      ((ha_cont.continuousAt.inv₀ (ha_ne 0)).tendsto)).mono_left nhdsWithin_le_nhds
  · refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖G ξ‖) ?_ ?_ hGi.norm ?_
    · exact Eventually.of_forall fun ε => (hGc.mul ((continuous_const.mul
        ((Complex.continuous_ofReal.sub continuous_const).pow 2)).div_const _).cexp
        ).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine Eventually.of_forall fun ξ => ?_
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have : -π * ((ξ : ℂ) - u) ^ 2 / ((ε : ℂ) - I * β)
          = ((-π * (ξ - u) ^ 2 : ℝ) : ℂ) * ((ε : ℂ) - I * β)⁻¹ := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.inv_re]
      have hre : ((ε : ℂ) - I * β).re = ε := by simp
      rw [hre]
      have := Real.pi_pos
      have h1 : -π * (ξ - u) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (ξ - u)]
      have h2 : 0 ≤ ε / Complex.normSq ((ε : ℂ) - I * β) :=
        div_nonneg hε.le (Complex.normSq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    · refine Eventually.of_forall fun ξ => ?_
      refine Tendsto.const_mul _ ?_
      have hc : ContinuousAt (fun ε : ℝ => cexp (-π * ((ξ : ℂ) - u) ^ 2 / ((ε : ℂ) - I * β))) 0 :=
        (continuousAt_const.div ha_cont.continuousAt (ha_ne 0)).cexp
      have h0 : cexp (-π * ((ξ : ℂ) - u) ^ 2 / (((0 : ℝ) : ℂ) - I * β))
          = e (-(ξ - u) ^ 2 / (2 * β)) := by
        unfold e; congr 1; push_cast
        field_simp
        ring_nf
        rw [I_sq]
        ring
      rw [← h0]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- The chirp integral in terms of the Fourier transform: if `g(x) = ∫ G(ξ) e(ξx) dξ` with `g`,
`G` integrable, then `∫ g(x) e(βx²/2 - ux) dx = (i/β)^{1/2} ∫ G(ξ) e(-(ξ - u)²/(2β)) dξ`. -/
lemma spi_key_identity {g G : ℝ → ℂ} (hgi : Integrable g) (hGi : Integrable G)
    (hGc : Continuous G) (hinv : ∀ x, g x = ∫ ξ, G ξ * e (ξ * x)) {β : ℝ} (hβ : β ≠ 0) (u : ℝ) :
    ∫ x, g x * e (β * x ^ 2 / 2 - u * x)
      = (I / β) ^ (1 / 2 : ℂ) * ∫ ξ, G ξ * e (-(ξ - u) ^ 2 / (2 * β)) := by
  have hB : ∀ ε : ℝ, 0 < ε →
      ∫ x : ℝ, g x * cexp (-π * ((ε : ℂ) - I * β) * x ^ 2 + (-2 * π * I * u) * x + 0)
        = ((ε : ℂ) - I * β)⁻¹ ^ (1 / 2 : ℂ) *
          ∫ ξ : ℝ, G ξ * cexp (-π * (ξ - u) ^ 2 / ((ε : ℂ) - I * β)) := by
    intro ε hε
    exact spi_gaussian_fubini hGi hGc hinv (by simpa using hε) u
  exact tendsto_nhds_unique
    ((spi_tendsto_regularized hgi β u).congr' (eventually_nhdsWithin_of_forall hB))
    (spi_tendsto_fourier_side hGi hGc hβ u)

/-- Fourier inversion `g(x) = ∫ ĝ(ξ) e(ξx) dξ` for `g ∈ C_c^∞(ℝ)`. -/
lemma spi_fourier_inv {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : ℝ) :
    g x = ∫ ξ, 𝓕 g ξ * e (ξ * x) := by
  have h := (hgc.toSchwartzMap hg).continuous.fourierInv_fourier_eq
    (hgc.toSchwartzMap hg).integrable (𝓕 (hgc.toSchwartzMap hg)).integrable
  have hcoe : ⇑(hgc.toSchwartzMap hg) = g := rfl
  rw [hcoe] at h
  have hx := congrFun h x
  rw [fourierInv_eq] at hx
  rw [← hx]
  congr 1
  ext ξ
  rw [Circle.smul_def, smul_eq_mul, Real.inner_apply, e_eq_fourierChar, mul_comm]

/-- **Lemma 3.3** (AMM, Lemma 4.2). -/
theorem stationary_phase_integral {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    {b : ℝ} (hb : b ≠ 0) :
    ∃ C : ℝ, ∀ T : ℝ, 0 < T → ∀ u : ℝ,
      ‖(∫ x : ℝ, g x * e (T * b * x ^ 2 / 2 - u * x)) -
          e (Real.sign b / 8 - u ^ 2 / (2 * T * b)) / (Real.sqrt (T * |b|) : ℂ) * g (u / (T * b))‖
        ≤ C / (T * Real.sqrt T) := by
  have hcoe : ⇑(hgc.toSchwartzMap hg) = g := rfl
  have hGcoe : ((𝓕 (hgc.toSchwartzMap hg) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = 𝓕 g := by
    rw [SchwartzMap.fourier_coe, hcoe]
  have hgi : Integrable g := hcoe ▸ (hgc.toSchwartzMap hg).integrable
  have hGi : Integrable (𝓕 g) := hGcoe ▸ (𝓕 (hgc.toSchwartzMap hg)).integrable
  have hGc : Continuous (𝓕 g) := hGcoe ▸ (𝓕 (hgc.toSchwartzMap hg)).continuous
  have hG2 : Integrable (fun ξ : ℝ => ξ ^ 2 * ‖𝓕 g ξ‖) := by
    have h := (𝓕 (hgc.toSchwartzMap hg)).integrable_pow_mul volume 2
    rw [hGcoe] at h
    refine h.congr (Eventually.of_forall fun ξ => ?_)
    simp only [Real.norm_eq_abs, sq_abs]
  set M := ∫ ξ, ξ ^ 2 * ‖𝓕 g ξ‖
  refine ⟨π * M / (|b| * Real.sqrt |b|), fun T hT u => ?_⟩
  have hβ : T * b ≠ 0 := mul_ne_zero hT.ne' hb
  have hsign : Real.sign (T * b) = Real.sign b := by
    rcases lt_or_gt_of_ne hb with h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hT h)]
    · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hT h)]
  have habs : |T * b| = T * |b| := by rw [abs_mul, abs_of_pos hT]
  rw [spi_key_identity hgi hGi hGc (spi_fourier_inv hg hgc) hβ u, spi_cpow_I_div hβ, hsign,
    habs]
  set x0 := u / (T * b) with hx0
  have hsplit : ∀ ξ : ℝ, 𝓕 g ξ * e (-(ξ - u) ^ 2 / (2 * (T * b)))
      = e (-u ^ 2 / (2 * T * b)) * (𝓕 g ξ * e (ξ * x0) * e (-ξ ^ 2 / (2 * (T * b)))) := by
    intro ξ
    rw [mul_comm (e _), mul_assoc, mul_assoc, ← e_add, ← e_add]
    congr 2
    rw [hx0]
    field_simp
    ring
  simp_rw [hsplit]
  rw [integral_const_mul]
  have herr := spi_error_bound hGi hGc hG2 (spi_fourier_inv hg hgc) hβ x0
  set J := ∫ ξ, 𝓕 g ξ * e (ξ * x0) * e (-ξ ^ 2 / (2 * (T * b)))
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hsb : 0 < Real.sqrt |b| := Real.sqrt_pos.mpr (abs_pos.mpr hb)
  have hsTb : Real.sqrt (T * |b|) = Real.sqrt T * Real.sqrt |b| :=
    Real.sqrt_mul hT.le _
  have hfactor : e (Real.sign b / 8) / (Real.sqrt (T * |b|) : ℂ) * (e (-u ^ 2 / (2 * T * b)) * J)
      - e (Real.sign b / 8 - u ^ 2 / (2 * T * b)) / (Real.sqrt (T * |b|) : ℂ) * g x0
      = e (Real.sign b / 8) * e (-u ^ 2 / (2 * T * b)) / (Real.sqrt (T * |b|) : ℂ)
        * (J - g x0) := by
    rw [sub_eq_add_neg (Real.sign b / 8), e_add, neg_div]
    ring
  rw [hfactor, norm_mul, norm_div, norm_mul, norm_e, norm_e, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc 1 * 1 / Real.sqrt (T * |b|) * ‖J - g x0‖
      ≤ 1 * 1 / Real.sqrt (T * |b|) * (π / |T * b| * M) := by
        gcongr
    _ = π * M / (|b| * Real.sqrt |b|) / (T * Real.sqrt T) := by
        rw [habs, hsTb]
        field_simp

end BourgainL1
