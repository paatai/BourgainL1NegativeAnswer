import Mathlib

/-!
# Basic definitions

`e x = exp(2πix)`, exponential sums `P_S(θ) = ∑_{s∈S} e(sθ)`, and elementary facts:
periodicity, `|e x| = 1`, orthogonality of the characters `θ ↦ e(kθ)` on `[0,1]`.

The torus `𝕋 = ℝ/ℤ` with its Lebesgue probability measure is represented by the interval
`[0,1]`: for a `1`-periodic function `f`, `∫_𝕋 f = ∫_0^1 f`.
-/

open Complex Real MeasureTheory intervalIntegral Finset Filter Topology

noncomputable section

namespace BourgainL1

/-- The additive character `e(x) = exp(2πix)`. -/
def e (x : ℝ) : ℂ := Complex.exp (2 * π * I * x)

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

@[simp] lemma e_zero : e 0 = 1 := by simp [e]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  simp

lemma e_ne_zero (x : ℝ) : e x ≠ 0 := Complex.exp_ne_zero _

lemma e_int (n : ℤ) : e n = 1 := by
  unfold e
  rw [show 2 * π * I * ((n : ℝ) : ℂ) = n * (2 * π * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma e_add_int (x : ℝ) (n : ℤ) : e (x + n) = e x := by rw [e_add, e_int, mul_one]

lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by rw [sub_eq_add_neg, e_add]

lemma e_neg_mul_self (x : ℝ) : e (-x) * e x = 1 := by
  rw [← e_add]; simp

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma e_eq_fourierChar (x : ℝ) : e x = (Real.fourierChar x : ℂ) := by
  rw [Real.fourierChar_apply, e]; congr 1; push_cast; ring

lemma e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, e_add, ih]

lemma continuous_e : Continuous e := by
  unfold e; fun_prop

lemma hasDerivAt_e (x : ℝ) : HasDerivAt e (2 * π * I * e x) x := by
  have h : HasDerivAt (fun y : ℝ => 2 * π * I * (y : ℂ)) (2 * π * I) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (2 * π * I)
  have h2 := h.cexp
  unfold e
  convert h2 using 1
  ring

/-- `∫_0^1 e(kθ) dθ = [k = 0]` for an integer `k`. -/
lemma integral_e_int_mul (k : ℤ) :
    ∫ θ in (0:ℝ)..1, e (k * θ) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * π * I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have : (fun θ : ℝ => e (k * θ)) = fun θ : ℝ => Complex.exp ((2 * π * I * k) * θ) := by
      funext θ; unfold e; congr 1; push_cast; ring
    rw [this, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * I * k) = 1 := by
      rw [show 2 * π * I * (k:ℂ) = k * (2 * π * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h1,
      sub_self, zero_div]

/-- The pairing `s · y = ∑_i s_i y_i` of `s ∈ ℤ^ι` with `y ∈ ℝ^ι`. -/
def dotZ {ι : Type*} [Fintype ι] (s : ι → ℤ) (y : ι → ℝ) : ℝ := ∑ i, (s i : ℝ) * y i

section dotZ

variable {ι : Type*} [Fintype ι]

@[simp] lemma dotZ_zero_left (y : ι → ℝ) : dotZ (0 : ι → ℤ) y = 0 := by simp [dotZ]

@[simp] lemma dotZ_zero_right (s : ι → ℤ) : dotZ s (0 : ι → ℝ) = 0 := by simp [dotZ]

lemma dotZ_neg_left (s : ι → ℤ) (y : ι → ℝ) : dotZ (-s) y = -dotZ s y := by
  simp [dotZ, Finset.sum_neg_distrib]

lemma dotZ_sub_left (s s' : ι → ℤ) (y : ι → ℝ) : dotZ (s - s') y = dotZ s y - dotZ s' y := by
  simp [dotZ, sub_mul, Finset.sum_sub_distrib]

lemma dotZ_add_left (s s' : ι → ℤ) (y : ι → ℝ) : dotZ (s + s') y = dotZ s y + dotZ s' y := by
  simp [dotZ, add_mul, Finset.sum_add_distrib]

lemma dotZ_add_right (s : ι → ℤ) (y y' : ι → ℝ) : dotZ s (y + y') = dotZ s y + dotZ s y' := by
  simp [dotZ, mul_add, Finset.sum_add_distrib]

lemma dotZ_smul_right (s : ι → ℤ) (c : ℝ) (y : ι → ℝ) : dotZ s (c • y) = c * dotZ s y := by
  simp only [dotZ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end dotZ

/-- The exponential sum `P_S(θ) = ∑_{s ∈ S} e(sθ)`. -/
def expSum (S : Finset ℤ) (θ : ℝ) : ℂ := ∑ s ∈ S, e (s * θ)

lemma continuous_expSum (S : Finset ℤ) : Continuous (expSum S) := by
  unfold expSum
  exact continuous_finsetSum _ fun s _ => continuous_e.comp (continuous_const.mul continuous_id)

/-- Orthogonality: for integer frequencies,
`∫_0^1 (∑_{s∈S} a_s e(sθ)) · conj(∑_{s∈T} b_s e(sθ)) dθ = ∑_{s∈S∩T} a_s conj(b_s)`. -/
lemma integral_trigPoly_mul_conj (S T : Finset ℤ) (a b : ℤ → ℂ) :
    ∫ θ in (0:ℝ)..1, (∑ s ∈ S, a s * e (s * θ)) * (starRingEnd ℂ) (∑ s ∈ T, b s * e (s * θ))
      = ∑ s ∈ S ∩ T, a s * (starRingEnd ℂ) (b s) := by
  classical
  have hexp : ∀ θ : ℝ, (∑ s ∈ S, a s * e (s * θ)) * (starRingEnd ℂ) (∑ s ∈ T, b s * e (s * θ))
      = ∑ s ∈ S, ∑ t ∈ T, (a s * (starRingEnd ℂ) (b t)) * e (((s - t : ℤ) : ℝ) * θ) := by
    intro θ
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, conj_e]
    have : ((s - t : ℤ) : ℝ) * θ = s * θ + -(t * θ) := by push_cast; ring
    rw [this, e_add]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  · have : ∀ s ∈ S, ∫ θ in (0:ℝ)..1, ∑ t ∈ T, (a s * (starRingEnd ℂ) (b t)) *
        e (((s - t : ℤ) : ℝ) * θ) = if s ∈ T then a s * (starRingEnd ℂ) (b s) else 0 := by
      intro s _
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, integral_e_int_mul, sub_eq_zero]
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
      · intro t _
        exact (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
          ).intervalIntegrable _ _
    rw [Finset.sum_congr rfl this, Finset.sum_ite_mem]
  · intro s _
    exact (continuous_finsetSum _ fun t _ => continuous_const.mul
      (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-- Parseval for trigonometric polynomials on `[0,1]`. -/
lemma integral_norm_sq_trigPoly (S : Finset ℤ) (a : ℤ → ℂ) :
    ∫ θ in (0:ℝ)..1, ‖∑ s ∈ S, a s * e (s * θ)‖ ^ 2 = ∑ s ∈ S, ‖a s‖ ^ 2 := by
  have h := integral_trigPoly_mul_conj S S a a
  simp_rw [Complex.mul_conj, Finset.inter_self] at h
  have h2 : ∀ θ : ℝ, (((‖∑ s ∈ S, a s * e (s * θ)‖ ^ 2 : ℝ)) : ℂ)
      = ((Complex.normSq (∑ s ∈ S, a s * e (s * θ)) : ℝ) : ℂ) := by
    intro θ; rw [Complex.normSq_eq_norm_sq]
  have h3 : ((∫ θ in (0:ℝ)..1, ‖∑ s ∈ S, a s * e (s * θ)‖ ^ 2 : ℝ) : ℂ)
      = ((∑ s ∈ S, ‖a s‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [h2]
    rw [h]; push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.normSq_eq_norm_sq]; push_cast; ring
  exact_mod_cast h3

/-- Cauchy–Schwarz on `[0,1]`: `(∫_0^1 |f|)^2 ≤ ∫_0^1 |f|^2` for continuous `f`. -/
lemma sq_integral_norm_le_integral_norm_sq {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ θ in (0:ℝ)..1, ‖f θ‖) ^ 2 ≤ ∫ θ in (0:ℝ)..1, ‖f θ‖ ^ 2 := by
  have hcont : Continuous fun θ => ‖f θ‖ := hf.norm
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ θ in (0:ℝ)..1, ‖f θ‖ := ⟨_, rfl⟩
  rw [← hc]
  have hnn : 0 ≤ ∫ θ in (0:ℝ)..1, (‖f θ‖ - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun θ _ => sq_nonneg _
  have hexp : ∫ θ in (0:ℝ)..1, (‖f θ‖ - c) ^ 2
      = (∫ θ in (0:ℝ)..1, ‖f θ‖ ^ 2) - 2 * c * (∫ θ in (0:ℝ)..1, ‖f θ‖) + c ^ 2 := by
    have : (fun θ => (‖f θ‖ - c) ^ 2) = fun θ => (‖f θ‖ ^ 2 - 2 * c * ‖f θ‖) + c ^ 2 := by
      funext θ; ring
    rw [this, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul]
    · simp
    · exact (hcont.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul hcont).intervalIntegrable _ _
    · exact ((hcont.pow 2).sub (continuous_const.mul hcont)).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  rw [hexp, ← hc] at hnn
  nlinarith

/-- `∫_0^1 |P_T| ≤ √|T|`. -/
lemma integral_norm_expSum_le_sqrt (T : Finset ℤ) :
    ∫ θ in (0:ℝ)..1, ‖expSum T θ‖ ≤ Real.sqrt T.card := by
  have h1 := sq_integral_norm_le_integral_norm_sq (continuous_expSum T)
  have h2 : ∫ θ in (0:ℝ)..1, ‖expSum T θ‖ ^ 2 = T.card := by
    have := integral_norm_sq_trigPoly T (fun _ => 1)
    simp only [one_mul, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact this
  rw [h2] at h1
  have hnn : 0 ≤ ∫ θ in (0:ℝ)..1, ‖expSum T θ‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun θ _ => norm_nonneg _
  exact Real.le_sqrt_of_sq_le h1

end BourgainL1
