import BourgainL1.Model
import BourgainL1.StationarySum
import BourgainL1.Bump

/-!
# Section 5: the auxiliary polynomial (Proposition 5.1, modifications (M2), (M3))

The proof follows Section 5 of the paper, with the frequency set `A = {(s, u) : s ∈ 𝒮, u ∈ U_s}`
in `ℤ^{Fin d ⊕ J}` (`J` = elements of `𝒮` with `s · γ > 0`) and the truncated polynomial defined
directly by its coefficients `F̂(s, u) = c_s ∏_j I_{s,j}(u_j) / (1 + δ)`, where
`I_{s,j}(w) = ∫ g(x) e(B (s·b_j) x²/2 - w x) dx`.

* Step 1 (`AuxPolyProof.aux_curvature`): `b_j = b_j^0 + τ b_j^1` with `b_j^0 ⊥ s_j` generic and
  `τ → 0⁺`, giving `(1-δ)τ c_s²/ν_s ≤ ∏_j |s·b_j| ≤ (1+δ)τ c_s²/ν_s`.
* Step 2 (section `OneDim`): for `h(x) = g(x) e(Bbx²/2)` and its truncated Fourier series
  `H(x) = ∑_{|w| ≤ B|b|/2} I_b(w) e(wx)`, the Fourier expansion `hasSum_fourier_of_support` and two
  integrations by parts (`norm_integral_mul_e_quadratic_le`, `|I_b(w)| ≤ K/w²` for `|w| > B|b|/2`)
  give `|h - H| ≤ ∑_{w ∉ W} K/w² → 0` on `[-1/2, 1/2]`; Lemma 3.3 gives `|I_b(w)| ≲ (B|b|)^{-1/2}`;
  Parseval gives `∑_{w ∈ W} |I_b(w)|² ≥ ∫ g² - 2ε` once `|h - H| ≤ ε` on `[-1/2, 1/2]`.
* Steps 3–4 (section `Assembly`): the range bound compares
  `T_B(y, z) = ∑_s c_s e(s·y) ∏_j H_{s,j}(z_j)` with
  `G(y, z) = ∏_j g(z_j) · q(y + (B/2) ∑_j z_j² b_j)` on the cube (by periodicity), and realness
  of `T_B` comes from the symmetry `(s, u) ↦ (-s, -u)`; energy, `λ_a`, and the coefficient bound
  are as in the paper.
-/

open Complex Real Finset Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BourgainL1

/-- `K_δ = ((1+δ)³/(1-δ))^{1/2}`. -/
def Kδ (δ : ℝ) : ℝ := Real.sqrt ((1 + δ) ^ 3 / (1 - δ))

/-- The data produced by Proposition 5.1: a real trigonometric polynomial
`F(y) = ∑_{a ∈ A} F̂(a) e(a·y)` on `𝕋^ι` (so `F̂` vanishes off `A`, item (ii)), a number `M` and a
vector `v ∈ ℝ^ι`, with `λ_a = a·v`, such that
(i) `(1-δ)ρ(1-ρ) ≤ M ≤ ρ(1-ρ)`;
`A = {±a_1,…,±a_r}` with `a_i ≠ 0` pairwise nonparallel and `r ≥ 2`;
(iii) `-ρ ≤ F ≤ 1-ρ` and `‖F‖₂² = ∑_a |F̂(a)|² ≥ (1-3δ)² M` (Parseval);
(iv) `λ_a ≠ 0` and `∑_{a∈A} |λ_a| ≤ 1/(1+δ)`;
(v) `|F̂(a)| ≤ K_δ √(M |λ_a|)`. -/
structure AuxPoly (ρ δ : ℝ) (ι : Type) [Fintype ι] where
  A : Finset (ι → ℤ)
  Fhat : (ι → ℤ) → ℂ
  M : ℝ
  v : ι → ℝ
  M_lower : (1 - δ) * (ρ * (1 - ρ)) ≤ M
  M_upper : M ≤ ρ * (1 - ρ)
  zero_notMem : (0 : ι → ℤ) ∉ A
  neg_mem : ∀ a ∈ A, -a ∈ A
  parallel : ∀ a ∈ A, ∀ a' ∈ A, AMM.Parallel a a' → a = a' ∨ a = -a'
  two_directions : ∃ a ∈ A, ∃ a' ∈ A, ¬ AMM.Parallel a a'
  range : ∀ y : ι → ℝ, ∃ x : ℝ, ∑ a ∈ A, Fhat a * e (dotZ a y) = x ∧ -ρ ≤ x ∧ x ≤ 1 - ρ
  energy : (1 - 3 * δ) ^ 2 * M ≤ ∑ a ∈ A, ‖Fhat a‖ ^ 2
  lam_ne : ∀ a ∈ A, dotZ a v ≠ 0
  lam_sum : ∑ a ∈ A, |dotZ a v| ≤ 1 / (1 + δ)
  coef : ∀ a ∈ A, ‖Fhat a‖ ≤ Kδ δ * Real.sqrt (M * |dotZ a v|)

namespace AuxPolyProof

/-! ### Generic lemmas -/

/-- For finitely many nonzero vectors `n_k ∈ ℝ^d` there is `x` with `n_k · x ≠ 0` for all `k`. -/
lemma aux_exists_forall_sum_mul_ne_zero {d : ℕ} {α : Type*} (S : Finset α) (n : α → Fin d → ℝ)
    (hn : ∀ k ∈ S, n k ≠ 0) : ∃ x : Fin d → ℝ, ∀ k ∈ S, ∑ i, n k i * x i ≠ 0 := by
  classical
  let f : α → (Fin d → ℝ) →ₗ[ℝ] ℝ := fun k =>
    { toFun := fun x => ∑ i, n k i * x i
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  let p : S → Submodule ℝ (Fin d → ℝ) := fun k => LinearMap.ker (f k)
  have hp : ∀ k, p k ≠ ⊤ := by
    intro k htop
    have hmem : n k ∈ p k := htop ▸ Submodule.mem_top
    have h0 : ∑ i, n k i * n k i = 0 := hmem
    have : n k = 0 := by
      funext i
      have hnn : ∀ i ∈ Finset.univ, 0 ≤ n k i * n k i := fun i _ => mul_self_nonneg _
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i (Finset.mem_univ _)
      simpa using this
    exact hn k k.2 this
  have hcard : (Finset.univ : Finset S).card < ENat.card ℝ := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.natCast_lt_top _
  obtain ⟨x, -, hx⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ p hp hcard)
  refine ⟨x, fun k hk h => hx ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨⟨k, hk⟩, Finset.mem_univ _, h⟩

/-- Telescoping bound for products of complex numbers. -/
lemma aux_norm_prod_sub_prod_le {α : Type*} (S : Finset α) (a b : α → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) (hab : ∀ i ∈ S, ‖b i - a i‖ ≤ ε) :
    ‖∏ i ∈ S, b i - ∏ i ∈ S, a i‖ ≤ S.card * ε * (1 + ε) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.card_insert_of_notMem hk]
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have hbS : ‖∏ i ∈ S, b i‖ ≤ (1 + ε) ^ S.card := by
      rw [norm_prod]
      calc ∏ i ∈ S, ‖b i‖ ≤ ∏ _i ∈ S, (1 + ε) := by
            refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i hi => ?_
            have h1 := ha i (Finset.mem_insert_of_mem hi)
            have h2 := hab i (Finset.mem_insert_of_mem hi)
            calc ‖b i‖ = ‖(b i - a i) + a i‖ := by ring_nf
              _ ≤ ‖b i - a i‖ + ‖a i‖ := norm_add_le _ _
              _ ≤ 1 + ε := by linarith
        _ = (1 + ε) ^ S.card := by simp
    have hak := ha k (Finset.mem_insert_self _ _)
    have habk := hab k (Finset.mem_insert_self _ _)
    have hpow : (1 + ε) ^ S.card ≤ (1 + ε) ^ (S.card + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    have hpos : 0 ≤ (1 + ε) ^ S.card := pow_nonneg (by linarith) _
    calc ‖b k * ∏ i ∈ S, b i - a k * ∏ i ∈ S, a i‖
        = ‖(b k - a k) * ∏ i ∈ S, b i + a k * (∏ i ∈ S, b i - ∏ i ∈ S, a i)‖ := by ring_nf
      _ ≤ ‖b k - a k‖ * ‖∏ i ∈ S, b i‖ + ‖a k‖ * ‖∏ i ∈ S, b i - ∏ i ∈ S, a i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ ε * (1 + ε) ^ S.card + 1 * (S.card * ε * (1 + ε) ^ S.card) := by
          gcongr
      _ ≤ ((S.card + 1 : ℕ) : ℝ) * ε * (1 + ε) ^ (S.card + 1) := by
          push_cast
          have : ε * (1 + ε) ^ S.card ≤ ε * (1 + ε) ^ (S.card + 1) :=
            mul_le_mul_of_nonneg_left hpow hε
          have : (S.card : ℝ) * ε * (1 + ε) ^ S.card ≤ S.card * ε * (1 + ε) ^ (S.card + 1) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          nlinarith

/-- A trigonometric polynomial with integer frequencies is `1`-periodic. -/
lemma aux_trig_add_int (W : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) (n : ℤ) :
    ∑ w ∈ W, a w * e (w * (x + n)) = ∑ w ∈ W, a w * e (w * x) := by
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [show (w : ℝ) * (x + n) = w * x + ((w * n : ℤ) : ℝ) by push_cast; ring, e_add_int]

lemma aux_trig_sub_round (W : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) :
    ∑ w ∈ W, a w * e (w * x) = ∑ w ∈ W, a w * e (w * (x - round x)) := by
  rw [← aux_trig_add_int W a (x - round x) (round x), sub_add_cancel]

/-- Parseval on `[-1/2, 1/2]`. -/
lemma aux_parseval_half (W : Finset ℤ) (a : ℤ → ℂ) :
    ∫ x in (-1/2 : ℝ)..(1/2), ‖∑ w ∈ W, a w * e (w * x)‖ ^ 2 = ∑ w ∈ W, ‖a w‖ ^ 2 := by
  have hper : Function.Periodic (fun x : ℝ => ‖∑ w ∈ W, a w * e (w * x)‖ ^ 2) 1 := by
    intro x
    simp only
    have := aux_trig_add_int W a x 1
    push_cast at this
    rw [this]
  have h := hper.intervalIntegral_add_eq (-1/2) 0
  rw [show (-1/2 : ℝ) + 1 = 1/2 by norm_num, zero_add] at h
  rw [h]
  exact integral_norm_sq_trigPoly W a

lemma aux_dotZ_sum_right {d : ℕ} {β : Type*} (s : Fin d → ℤ) (T : Finset β)
    (f : β → Fin d → ℝ) : dotZ s (∑ j ∈ T, f j) = ∑ j ∈ T, dotZ s (f j) := by
  simp only [dotZ, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma aux_dotZ_sumElim {d : ℕ} {κ : Type*} [Fintype κ] (s : Fin d → ℤ) (u : κ → ℤ)
    (y : Fin d ⊕ κ → ℝ) :
    dotZ (Sum.elim s u) y = dotZ s (fun i => y (Sum.inl i)) + ∑ j, (u j : ℝ) * y (Sum.inr j) := by
  simp [dotZ, Fintype.sum_sum_type]

/-! ### Step 2: one-dimensional estimates for the chirp `g(x) e(Bbx²/2)` -/

/-- Hypotheses on the bump function `g` used in Step 2. -/
structure AuxBump (g : ℝ → ℝ) (R : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  nonneg : ∀ x, 0 ≤ g x
  le_one : ∀ x, g x ≤ 1
  vanish : ∀ x, R ≤ |x| → g x = 0
  R_nonneg : 0 ≤ R
  R_lt : R < 1 / 2
  compact : HasCompactSupport g

/-- `I_b(w) = ∫ g(x) e(Bbx²/2 - wx) dx`. -/
def aux_I (g : ℝ → ℝ) (B b w : ℝ) : ℂ := ∫ x : ℝ, (g x : ℂ) * e (B * b * x ^ 2 / 2 - w * x)

/-- `h_b(x) = g(x) e(Bbx²/2)`. -/
def aux_h (g : ℝ → ℝ) (B b x : ℝ) : ℂ := (g x : ℂ) * e (B * b * x ^ 2 / 2)

/-- `⌊B|b|/2⌋`. -/
def aux_N (B b : ℝ) : ℕ := ⌊B * |b| / 2⌋₊

/-- The frequency window `{w ∈ ℤ : |w| ≤ B|b|/2}`. -/
def aux_W (B b : ℝ) : Finset ℤ := Finset.Icc (-(aux_N B b : ℤ)) (aux_N B b)

/-- The truncated Fourier series of `h_b`. -/
def aux_H (g : ℝ → ℝ) (B b x : ℝ) : ℂ := ∑ w ∈ aux_W B b, aux_I g B b w * e (w * x)

/-- The tail `∑_{w ∉ W} K / w²`. -/
def aux_tail (K B b : ℝ) : ℝ := ∑' w : {w : ℤ // w ∉ aux_W B b}, K / ((w : ℤ) : ℝ) ^ 2

section OneDim

variable {g : ℝ → ℝ} {R : ℝ}

lemma aux_contDiff_e : ContDiff ℝ ∞ e := by
  unfold e
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

lemma AuxBump.contDiff_ofReal (hg : AuxBump g R) : ContDiff ℝ ∞ (fun x => (g x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hg.smooth

lemma AuxBump.hasCompactSupport_ofReal (hg : AuxBump g R) :
    HasCompactSupport (fun x => (g x : ℂ)) :=
  hg.compact.comp_left Complex.ofReal_zero

lemma aux_h_contDiff (hg : AuxBump g R) (B b : ℝ) : ContDiff ℝ ∞ (aux_h g B b) := by
  unfold aux_h
  exact hg.contDiff_ofReal.mul (aux_contDiff_e.comp (by fun_prop))

lemma aux_norm_h (hg : AuxBump g R) (B b x : ℝ) : ‖aux_h g B b x‖ = g x := by
  simp [aux_h, norm_e, abs_of_nonneg (hg.nonneg x)]

lemma aux_hasSum_h (hg : AuxBump g R) (B b : ℝ) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    HasSum (fun w : ℤ => aux_I g B b w * e (w * z)) (aux_h g B b z) := by
  have hsupp : ∀ x, 1 / 2 ≤ |x| → aux_h g B b x = 0 := by
    intro x hx
    unfold aux_h
    rw [hg.vanish x (by linarith [hg.R_lt]), Complex.ofReal_zero, zero_mul]
  have h := hasSum_fourier_of_support (aux_h_contDiff hg B b) hsupp hz
  have hI : ∀ w : ℤ, (∫ x : ℝ, aux_h g B b x * e (-(w * x))) = aux_I g B b w := by
    intro w
    unfold aux_I aux_h
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [mul_assoc, ← e_add, sub_eq_add_neg]
  simp_rw [hI] at h
  exact h

lemma aux_ibp_arith {R C₀ C₁ C₂ c u α : ℝ} (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hc : 0 < c) (hu : 0 < u) (hα : |α| ≤ u) :
    2 * R / (4 * π ^ 2) * (C₂ / (c * u) ^ 2 + 6 * |α| * C₁ / (c * u) ^ 3 +
        12 * α ^ 2 * C₀ / (c * u) ^ 4)
      ≤ 2 * R / (4 * π ^ 2) * (C₂ / c ^ 2 + 6 * C₁ / c ^ 3 + 12 * C₀ / c ^ 4) / u ^ 2 := by
  have hα2 : α ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hα 2
  have hcu : 0 < c * u := mul_pos hc hu
  calc 2 * R / (4 * π ^ 2) * (C₂ / (c * u) ^ 2 + 6 * |α| * C₁ / (c * u) ^ 3 +
        12 * α ^ 2 * C₀ / (c * u) ^ 4)
      ≤ 2 * R / (4 * π ^ 2) * (C₂ / (c * u) ^ 2 + 6 * u * C₁ / (c * u) ^ 3 +
        12 * u ^ 2 * C₀ / (c * u) ^ 4) := by
        gcongr
    _ = 2 * R / (4 * π ^ 2) * (C₂ / c ^ 2 + 6 * C₁ / c ^ 3 + 12 * C₀ / c ^ 4) / u ^ 2 := by
        field_simp

/-- Two integrations by parts: `|I_b(w)| ≤ K / w²` for `|w| > B|b|/2`, uniformly in `B ≥ 0`, `b`. -/
lemma aux_I_le_of_large (hg : AuxBump g R) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B : ℝ, 0 ≤ B → ∀ b : ℝ,
    ∀ w : ℤ, B * |b| / 2 < |(w : ℝ)| → ‖aux_I g B b w‖ ≤ K / (w : ℝ) ^ 2 := by
  have hχ : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := hg.contDiff_ofReal
  have hχc : HasCompactSupport (fun x => (g x : ℂ)) := hg.hasCompactSupport_ofReal
  have hχ1 : ContDiff ℝ ∞ (deriv (fun x => (g x : ℂ))) := hχ.iterate_deriv 1
  obtain ⟨C₀, hC₀⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨C₁, hC₁⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support hχc.deriv
  obtain ⟨C₂, hC₂⟩ :=
    (hχ1.continuous_deriv (by simp)).bounded_above_of_compact_support hχc.deriv.deriv
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have hR0 := hg.R_nonneg
  have hc : 0 < 1 - 2 * R := by linarith [hg.R_lt]
  refine ⟨2 * R / (4 * π ^ 2) * (C₂ / (1 - 2 * R) ^ 2 + 6 * C₁ / (1 - 2 * R) ^ 3 +
    12 * C₀ / (1 - 2 * R) ^ 4), by positivity, ?_⟩
  intro B hB b w hw
  have hu : 0 < |(w : ℝ)| := lt_of_le_of_lt (by positivity) hw
  have hm : 0 < (1 - 2 * R) * |(w : ℝ)| := mul_pos hc hu
  have hBb : B * |b| ≤ 2 * |(w : ℝ)| := by linarith
  have hφ' : ∀ x, |x| ≤ R → (1 - 2 * R) * |(w : ℝ)| ≤ |2 * (B * b / 2) * x + -(w : ℝ)| := by
    intro x hx
    have h1 : |B * b * x| ≤ B * |b| * R := by
      rw [abs_mul, abs_mul, abs_of_nonneg hB]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    have h2 : B * |b| * R ≤ 2 * |(w : ℝ)| * R := mul_le_mul_of_nonneg_right hBb hR0
    have h3 : |(w : ℝ)| - |B * b * x| ≤ |2 * (B * b / 2) * x + -(w : ℝ)| := by
      have : 2 * (B * b / 2) * x + -(w : ℝ) = -((w : ℝ) - B * b * x) := by ring
      rw [this, abs_neg]
      exact abs_sub_abs_le_abs_sub _ _
    nlinarith
  have hsupp : ∀ x, R < |x| → (fun x => (g x : ℂ)) x = 0 := by
    intro x hx
    simp only
    rw [hg.vanish x hx.le, Complex.ofReal_zero]
  have key := norm_integral_mul_e_quadratic_le (hχ.of_le (by simp)) hR0 hsupp
    (γ := 0) hm hφ' hC₀ hC₁ hC₂
  have hint : aux_I g B b w =
      ∫ x : ℝ, (fun x => (g x : ℂ)) x * e (B * b / 2 * x ^ 2 + -(w : ℝ) * x + 0) := by
    unfold aux_I
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    congr 2
    ring
  rw [hint]
  refine key.trans ?_
  have hα : |B * b / 2| ≤ |(w : ℝ)| := by
    rw [abs_div, abs_mul, abs_of_nonneg hB]
    norm_num
    linarith
  rw [← sq_abs (w : ℝ)]
  exact aux_ibp_arith hR0 hC₀0 hC₁0 hc hu hα

lemma aux_summable_inv_sq (K : ℝ) : Summable (fun w : ℤ => K / (w : ℝ) ^ 2) := by
  have := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left K
  simpa [div_eq_mul_inv] using this

lemma aux_lt_of_notMem_W {B b : ℝ} {w : ℤ} (hw : w ∉ aux_W B b) :
    B * |b| / 2 < |(w : ℝ)| := by
  have h1 : B * |b| / 2 < (aux_N B b : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : (aux_N B b : ℝ) + 1 ≤ |(w : ℝ)| := by
    simp only [aux_W, Finset.mem_Icc, not_and_or, not_le] at hw
    rcases hw with hw | hw
    · have h3 : (w : ℝ) ≤ -(aux_N B b : ℝ) - 1 := by
        have : w ≤ -(aux_N B b : ℤ) - 1 := by omega
        exact_mod_cast this
      rw [abs_of_neg (by linarith [(Nat.cast_nonneg (aux_N B b) : (0 : ℝ) ≤ _)])]
      linarith
    · have h3 : (aux_N B b : ℝ) + 1 ≤ (w : ℝ) := by
        have : (aux_N B b : ℤ) + 1 ≤ w := by omega
        exact_mod_cast this
      rw [abs_of_pos (by linarith [(Nat.cast_nonneg (aux_N B b) : (0 : ℝ) ≤ _)])]
      exact h3
  linarith

lemma aux_h_sub_H_le (hg : AuxBump g R) {K : ℝ}
    (hK : ∀ B : ℝ, 0 ≤ B → ∀ b : ℝ, ∀ w : ℤ, B * |b| / 2 < |(w : ℝ)| →
      ‖aux_I g B b w‖ ≤ K / (w : ℝ) ^ 2)
    {B : ℝ} (hB : 0 ≤ B) (b : ℝ) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    ‖aux_h g B b z - aux_H g B b z‖ ≤ aux_tail K B b := by
  have hs := aux_hasSum_h hg B b hz
  have h1 := hs.summable.sum_add_tsum_subtype_compl (aux_W B b)
  rw [hs.tsum_eq] at h1
  have h2 : aux_h g B b z - aux_H g B b z =
      ∑' w : {w : ℤ // w ∉ aux_W B b}, aux_I g B b w * e (w * z) := by
    rw [← h1]
    unfold aux_H
    ring
  rw [h2]
  have hsum : Summable (fun w : {w : ℤ // w ∉ aux_W B b} => K / ((w : ℤ) : ℝ) ^ 2) :=
    (aux_summable_inv_sq K).subtype _
  refine tsum_of_norm_bounded hsum.hasSum fun w => ?_
  rw [norm_mul, norm_e, mul_one]
  exact hK B hB b w (aux_lt_of_notMem_W w.2)

lemma aux_tendsto_tail (K : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Tendsto (fun B => aux_tail K B b) atTop (𝓝 0) := by
  have h1 := tendsto_tsum_compl_atTop_zero (fun w : ℤ => K / (w : ℝ) ^ 2)
  have h3 : Tendsto (fun B : ℝ => B * |b| / 2) atTop atTop :=
    (tendsto_id.atTop_mul_const (abs_pos.2 hb)).atTop_div_const two_pos
  have h4 : Tendsto (fun B : ℝ => ((aux_N B b : ℕ) : ℤ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp h3)
  have h2 : Tendsto (fun B : ℝ => aux_W B b) atTop atTop :=
    tendsto_Icc_neg_atTop_atTop.comp h4
  exact h1.comp h2

/-- Stationary phase: `|I_b(w)| ≤ (1+η)/√(B|b|)` uniformly in `w`, for `B` large. -/
lemma aux_I_le_eventually (hg : AuxBump g R) {b : ℝ} (hb : b ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ B in atTop, ∀ w : ℝ, ‖aux_I g B b w‖ ≤ (1 + η) / Real.sqrt (B * |b|) := by
  obtain ⟨C, hC⟩ := stationary_phase_integral hg.contDiff_ofReal hg.hasCompactSupport_ofReal hb
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (C * Real.sqrt |b| / η)]
    with B hB0 hBC
  intro w
  have h := hC B hB0 w
  have hbpos : 0 < |b| := abs_pos.2 hb
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hB0
  have hsb : 0 < Real.sqrt |b| := Real.sqrt_pos.2 hbpos
  have hsBb : Real.sqrt (B * |b|) = Real.sqrt B * Real.sqrt |b| := Real.sqrt_mul hB0.le _
  have hsBb_pos : 0 < Real.sqrt (B * |b|) := by rw [hsBb]; positivity
  set main := e (Real.sign b / 8 - w ^ 2 / (2 * B * b)) / (Real.sqrt (B * |b|) : ℂ) *
    ((g (w / (B * b)) : ℝ) : ℂ) with hmain_def
  have hmain : ‖main‖ ≤ 1 / Real.sqrt (B * |b|) := by
    rw [hmain_def, norm_mul, norm_div, norm_e, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (hg.nonneg _)]
    calc 1 / Real.sqrt (B * |b|) * g (w / (B * b)) ≤ 1 / Real.sqrt (B * |b|) * 1 := by
          gcongr
          exact hg.le_one _
      _ = 1 / Real.sqrt (B * |b|) := mul_one _
  have h2 : ‖aux_I g B b w‖ ≤ 1 / Real.sqrt (B * |b|) + C / (B * Real.sqrt B) := by
    have : ‖aux_I g B b w‖ ≤ ‖aux_I g B b w - main‖ + ‖main‖ := norm_le_norm_sub_add _ _
    unfold aux_I at this ⊢
    linarith
  have h3 : C / (B * Real.sqrt B) ≤ η / Real.sqrt (B * |b|) := by
    have hCB : C * Real.sqrt |b| / B ≤ η := by
      rw [div_le_iff₀ hB0]
      rw [div_le_iff₀ hη] at hBC
      linarith
    calc C / (B * Real.sqrt B) = C * Real.sqrt |b| / B / Real.sqrt (B * |b|) := by
          rw [hsBb]
          field_simp
      _ ≤ η / Real.sqrt (B * |b|) := by gcongr
  calc ‖aux_I g B b w‖ ≤ 1 / Real.sqrt (B * |b|) + η / Real.sqrt (B * |b|) := by linarith
    _ = (1 + η) / Real.sqrt (B * |b|) := by ring

/-- Energy of the truncated series: `∑_{w ∈ W} |I_b(w)|² ≥ ∫ g² - 2τ`. -/
lemma aux_sum_sq_I_ge (hg : AuxBump g R) (B b : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ z, |z| ≤ 1 / 2 → ‖aux_h g B b z - aux_H g B b z‖ ≤ τ) :
    (∫ x, g x ^ 2) - 2 * τ ≤ ∑ w ∈ aux_W B b, ‖aux_I g B b w‖ ^ 2 := by
  have hP : ∫ x in (-1/2 : ℝ)..(1/2), ‖aux_H g B b x‖ ^ 2 =
      ∑ w ∈ aux_W B b, ‖aux_I g B b w‖ ^ 2 := aux_parseval_half _ _
  have hcontH : Continuous fun x => ‖aux_H g B b x‖ ^ 2 := by
    unfold aux_H
    refine (continuous_norm.comp ?_).pow 2
    exact continuous_finsetSum _ fun w _ =>
      continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  have hcontg : Continuous fun x => g x ^ 2 := hg.smooth.continuous.pow 2
  have h1 : ∫ x in (-1/2 : ℝ)..(1/2), (g x ^ 2 - 2 * τ) ≤
      ∫ x in (-1/2 : ℝ)..(1/2), ‖aux_H g B b x‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((hcontg.sub continuous_const).intervalIntegrable _ _) (hcontH.intervalIntegrable _ _) ?_
    intro x hx
    have hx' : |x| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
    have h2 := hτ x hx'
    have hn := aux_norm_h hg B b x
    have hH : g x - τ ≤ ‖aux_H g B b x‖ := by
      have := norm_sub_norm_le (aux_h g B b x) (aux_H g B b x)
      linarith
    have hg0 := hg.nonneg x
    have hg1 := hg.le_one x
    have hHn := norm_nonneg (aux_H g B b x)
    rcases le_or_gt (g x) τ with hgt | hgt
    · nlinarith
    · nlinarith
  have h2 : ∫ x in (-1/2 : ℝ)..(1/2), (g x ^ 2 - 2 * τ) = (∫ x, g x ^ 2) - 2 * τ := by
    rw [intervalIntegral.integral_sub (hcontg.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const]
    have h3 : ∫ x in (-1/2 : ℝ)..(1/2), g x ^ 2 = ∫ x, g x ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have : 1 / 2 ≤ |x| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hx | hx
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hg.vanish x (by linarith [hg.R_lt])]
      ring
    rw [h3]
    norm_num
  linarith

lemma aux_conj_I (g : ℝ → ℝ) (B b w : ℝ) :
    (starRingEnd ℂ) (aux_I g B b w) = aux_I g B (-b) (-w) := by
  unfold aux_I
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_ofReal, conj_e]
  congr 2
  ring

lemma aux_W_neg (B b : ℝ) : aux_W B (-b) = aux_W B b := by
  simp [aux_W, aux_N, abs_neg]

lemma aux_neg_mem_W {B b : ℝ} {w : ℤ} (hw : w ∈ aux_W B b) : -w ∈ aux_W B b := by
  simp only [aux_W, Finset.mem_Icc] at hw ⊢
  omega

lemma aux_zero_mem_W (B b : ℝ) : (0 : ℤ) ∈ aux_W B b := by
  simp [aux_W]

lemma aux_conj_H (g : ℝ → ℝ) (B b x : ℝ) :
    (starRingEnd ℂ) (aux_H g B b x) = aux_H g B (-b) x := by
  unfold aux_H
  rw [map_sum, aux_W_neg]
  refine Finset.sum_nbij' (fun w => -w) (fun w => -w) (fun w hw => aux_neg_mem_W hw)
    (fun w hw => aux_neg_mem_W hw) (fun w _ => neg_neg w) (fun w _ => neg_neg w) fun w _ => ?_
  rw [map_mul, aux_conj_I, conj_e]
  push_cast
  congr 2
  ring

lemma aux_H_sub_round (g : ℝ → ℝ) (B b x : ℝ) :
    aux_H g B b x = aux_H g B b (x - round x) :=
  aux_trig_sub_round _ _ x

lemma aux_card_W (B b : ℝ) : ((aux_W B b).card : ℝ) = 2 * aux_N B b + 1 := by
  simp only [aux_W, Int.card_Icc]
  have : ((aux_N B b : ℤ) + 1 - -(aux_N B b : ℤ)).toNat = 2 * aux_N B b + 1 := by omega
  rw [this]
  push_cast
  ring

lemma aux_card_W_le {B b : ℝ} (hB : 0 ≤ B) : ((aux_W B b).card : ℝ) ≤ B * |b| + 1 := by
  rw [aux_card_W]
  have := Nat.floor_le (show 0 ≤ B * |b| / 2 by positivity)
  simp only [aux_N] at *
  linarith

end OneDim

/-! ### Step 1: curvatures -/

/-- An integer vector viewed in `ℝ^d`. -/
def aux_toR {d : ℕ} (s : Fin d → ℤ) : Fin d → ℝ := fun i => (s i : ℝ)

lemma aux_dotZ_sub_right {d : ℕ} (s : Fin d → ℤ) (y y' : Fin d → ℝ) :
    dotZ s (y - y') = dotZ s y - dotZ s y' := by
  simp [dotZ, mul_sub, Finset.sum_sub_distrib]

lemma aux_dotZ_self_pos {d : ℕ} {s : Fin d → ℤ} (hs : s ≠ 0) : 0 < dotZ s (aux_toR s) := by
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra h
    exact hs (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  unfold dotZ aux_toR
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => (s i : ℝ) * (s i : ℝ))
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
  have : (s i : ℝ) ≠ 0 := by exact_mod_cast hi
  exact mul_self_pos.2 this

lemma aux_ne_zero_of_dotZ_ne_zero {d : ℕ} {s : Fin d → ℤ} {γ : Fin d → ℝ} (h : dotZ s γ ≠ 0) :
    s ≠ 0 := by
  rintro rfl
  simp at h

/-- **Step 1 (curvatures).** -/
lemma aux_curvature {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (𝒮 : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℝ) (hc0 : ∀ s ∈ 𝒮, c s ≠ 0) (hneg : ∀ s ∈ 𝒮, -s ∈ 𝒮 ∧ c (-s) = c s)
    (hpar : ∀ s ∈ 𝒮, ∀ s' ∈ 𝒮, AMM.Parallel s s' → s = s' ∨ s = -s')
    (γ : Fin d → ℝ) (hγ : ∀ s ∈ 𝒮, dotZ s γ ≠ 0) :
    ∃ (bv : ↥(𝒮.filter fun s => 0 < dotZ s γ) → Fin d → ℝ) (τ : ℝ), 0 < τ ∧
      ∀ s ∈ 𝒮, (1 - δ) * τ * c s ^ 2 / |dotZ s γ| ≤ ∏ j, |dotZ s (bv j)| ∧
        ∏ j, |dotZ s (bv j)| ≤ (1 + δ) * τ * c s ^ 2 / |dotZ s γ| := by
  classical
  set J := 𝒮.filter fun s => 0 < dotZ s γ with hJ
  have hJ𝒮 : ∀ s ∈ J, s ∈ 𝒮 := fun s hs => (Finset.mem_filter.1 hs).1
  have hJpos : ∀ s ∈ J, 0 < dotZ s γ := fun s hs => (Finset.mem_filter.1 hs).2
  have hJne : ∀ s ∈ J, s ≠ 0 := fun s hs => aux_ne_zero_of_dotZ_ne_zero (hγ s (hJ𝒮 s hs))
  -- the vectors `n_{j,l} = |s_j|² s_l - (s_l·s_j) s_j`
  set P := (J ×ˢ J).filter fun p => p.1 ≠ p.2 with hP
  let n : (Fin d → ℤ) × (Fin d → ℤ) → Fin d → ℝ := fun p =>
    (dotZ p.1 (aux_toR p.1)) • aux_toR p.2 - (dotZ p.2 (aux_toR p.1)) • aux_toR p.1
  have hn : ∀ p ∈ P, n p ≠ 0 := by
    intro p hp hzero
    simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hj, hl⟩, hjl⟩ := hp
    have hpos := aux_dotZ_self_pos (hJne _ hj)
    have hparal : AMM.Parallel p.2 p.1 := by
      refine ⟨dotZ p.2 (aux_toR p.1) / dotZ p.1 (aux_toR p.1), fun i => ?_⟩
      have := congrFun hzero i
      simp only [n, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, aux_toR] at this
      field_simp
      linarith
    rcases hpar _ (hJ𝒮 _ hl) _ (hJ𝒮 _ hj) hparal with h | h
    · exact hjl h.symm
    · have h1 := hJpos _ hl
      have h2 := hJpos _ hj
      rw [h, dotZ_neg_left] at h1
      linarith
  obtain ⟨x, hx⟩ := aux_exists_forall_sum_mul_ne_zero P n hn
  -- `b_j^0 = |s_j|² x - (s_j·x) s_j`
  let b0 : (Fin d → ℤ) → Fin d → ℝ := fun j => (dotZ j (aux_toR j)) • x - (dotZ j x) • aux_toR j
  have hb0_self : ∀ j, dotZ j (b0 j) = 0 := by
    intro j
    simp only [b0, aux_dotZ_sub_right, dotZ_smul_right]
    ring
  have hb0_ne : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → dotZ l (b0 j) ≠ 0 := by
    intro j hj l hl hjl
    have hmem : (j, l) ∈ P := by
      simp only [hP, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hj, hl⟩, hjl⟩
    have := hx _ hmem
    have heq : dotZ l (b0 j) = ∑ i, n (j, l) i * x i := by
      simp only [b0, n, aux_dotZ_sub_right, dotZ_smul_right, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      simp only [dotZ, aux_toR]
      rw [show ∑ i, (l i : ℝ) * x i = ∑ i, x i * (l i : ℝ) from
        Finset.sum_congr rfl fun i _ => mul_comm _ _]
      ring
    rw [heq]
    exact this
  -- `P_s = ∏_{l ≠ s} |s · b_l^0|`
  let Pr : (Fin d → ℤ) → ℝ := fun s => ∏ l ∈ J.erase s, |dotZ s (b0 l)|
  have hPr : ∀ s ∈ J, 0 < Pr s := by
    intro s hs
    refine Finset.prod_pos fun l hl => ?_
    have hl' := Finset.mem_erase.1 hl
    exact abs_pos.2 (hb0_ne l hl'.2 s hs hl'.1)
  -- `κ_j = c_j² / (ν_j P_j)` and `b_j^1 = κ_j s_j / |s_j|²`
  let kap : (Fin d → ℤ) → ℝ := fun j => c j ^ 2 / (|dotZ j γ| * Pr j)
  have hkap : ∀ j ∈ J, 0 < kap j := by
    intro j hj
    have := hc0 j (hJ𝒮 j hj)
    have := hPr j hj
    have := hJpos j hj
    simp only [kap]
    positivity
  have hkapPr : ∀ j ∈ J, kap j * Pr j = c j ^ 2 / |dotZ j γ| := by
    intro j hj
    have := (hPr j hj).ne'
    simp only [kap]
    field_simp
  let b1 : (Fin d → ℤ) → Fin d → ℝ := fun j => (kap j / dotZ j (aux_toR j)) • aux_toR j
  have hb1_self : ∀ j ∈ J, dotZ j (b1 j) = kap j := by
    intro j hj
    have := (aux_dotZ_self_pos (hJne j hj)).ne'
    simp only [b1, dotZ_smul_right]
    field_simp
  -- `φ_s(τ) = ∏_{l ≠ s} |s · (b_l^0 + τ b_l^1)|`
  let φ : (Fin d → ℤ) → ℝ → ℝ := fun s τ =>
    ∏ l ∈ J.erase s, |dotZ s (b0 l) + τ * dotZ s (b1 l)|
  have hφcont : ∀ s, Continuous (φ s) := by
    intro s
    exact continuous_finsetProd _ fun l _ =>
      (continuous_const.add (continuous_id.mul continuous_const)).abs
  have hφ0 : ∀ s, φ s 0 = Pr s := by
    intro s
    simp [φ, Pr]
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (∀ s ∈ J, (1 - δ) * Pr s < φ s τ ∧ φ s τ < (1 + δ) * Pr s)
      ∧ 0 < τ := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine (Filter.eventually_all_finset J).2 fun s hs => ?_
    have h1 := (hφcont s).tendsto 0
    rw [hφ0] at h1
    have hp := hPr s hs
    exact h1.eventually (Ioo_mem_nhds (by nlinarith) (by nlinarith))
  obtain ⟨τ, hτJ, hτ⟩ := hev.exists
  refine ⟨fun j => b0 j + τ • b1 j, τ, hτ, ?_⟩
  -- the product for `s ∈ J`
  have hprod : ∀ s ∈ J, ∏ j : ↥J, |dotZ s (b0 j + τ • b1 j)| = τ * kap s * φ s τ := by
    intro s hs
    rw [Finset.prod_coe_sort J (fun j => |dotZ s (b0 j + τ • b1 j)|),
      ← Finset.mul_prod_erase J _ hs]
    simp only [dotZ_add_right, dotZ_smul_right, hb0_self, hb1_self s hs, zero_add]
    rw [abs_of_pos (mul_pos hτ (hkap s hs))]
  have hJbound : ∀ s ∈ J, (1 - δ) * τ * c s ^ 2 / |dotZ s γ| ≤
      ∏ j : ↥J, |dotZ s (b0 j + τ • b1 j)| ∧
      ∏ j : ↥J, |dotZ s (b0 j + τ • b1 j)| ≤ (1 + δ) * τ * c s ^ 2 / |dotZ s γ| := by
    intro s hs
    rw [hprod s hs]
    obtain ⟨h1, h2⟩ := hτJ s hs
    have hk := hkap s hs
    have hkP := hkapPr s hs
    have e1 : (1 - δ) * τ * c s ^ 2 / |dotZ s γ| = τ * kap s * ((1 - δ) * Pr s) := by
      rw [mul_div_assoc, mul_assoc, ← hkP]
      ring
    have e2 : (1 + δ) * τ * c s ^ 2 / |dotZ s γ| = τ * kap s * ((1 + δ) * Pr s) := by
      rw [mul_div_assoc, mul_assoc, ← hkP]
      ring
    rw [e1, e2]
    have hτk : 0 < τ * kap s := mul_pos hτ hk
    exact ⟨mul_le_mul_of_nonneg_left h1.le hτk.le, mul_le_mul_of_nonneg_left h2.le hτk.le⟩
  intro s hs
  rcases lt_or_gt_of_ne (hγ s hs) with hneg' | hpos'
  · -- `-s ∈ J`
    have hms : -s ∈ J := Finset.mem_filter.2 ⟨(hneg s hs).1, by rw [dotZ_neg_left]; linarith⟩
    have h := hJbound (-s) hms
    simp only [dotZ_neg_left, abs_neg, (hneg s hs).2] at h
    exact h
  · exact hJbound s (Finset.mem_filter.2 ⟨hs, hpos'⟩)

/-! ### Steps 3 and 4: truncation, normalisation, support and velocity -/

section Assembly

variable {d : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The box `U_s = ∏_j [-⌊B|s·b_j|/2⌋, ⌊B|s·b_j|/2⌋]`. -/
def aux_U (bv : κ → Fin d → ℝ) (B : ℝ) (s : Fin d → ℤ) : Finset (κ → ℤ) :=
  Fintype.piFinset fun j => aux_W B (dotZ s (bv j))

/-- The frequency set `A = {(s, u) : s ∈ 𝒮, u ∈ U_s}`. -/
def aux_A (𝒮 : Finset (Fin d → ℤ)) (bv : κ → Fin d → ℝ) (B : ℝ) : Finset (Fin d ⊕ κ → ℤ) :=
  𝒮.biUnion fun s => (aux_U bv B s).image fun u => Sum.elim s u

/-- The coefficients `F̂(s, u) = c_s ∏_j I_{s,j}(u_j) / (1 + δ)`. -/
def aux_Fhat (g : ℝ → ℝ) (c : (Fin d → ℤ) → ℝ) (bv : κ → Fin d → ℝ) (B δ : ℝ)
    (a : Fin d ⊕ κ → ℤ) : ℂ :=
  (c (fun i => a (Sum.inl i)) : ℂ) *
    (∏ j, aux_I g B (dotZ (fun i => a (Sum.inl i)) (bv j)) (a (Sum.inr j))) /
      ((1 + δ : ℝ) : ℂ)

/-- `T_B(y, z) = ∑_s c_s e(s·y) ∏_j H_{s,j}(z_j)`. -/
def aux_T (g : ℝ → ℝ) (c : (Fin d → ℤ) → ℝ) (𝒮 : Finset (Fin d → ℤ)) (bv : κ → Fin d → ℝ)
    (B : ℝ) (y : Fin d → ℝ) (z : κ → ℝ) : ℂ :=
  ∑ s ∈ 𝒮, (c s : ℂ) * e (dotZ s y) * ∏ j, aux_H g B (dotZ s (bv j)) (z j)

lemma aux_sum_A {M : Type*} [AddCommMonoid M] (𝒮 : Finset (Fin d → ℤ)) (bv : κ → Fin d → ℝ)
    (B : ℝ) (f : (Fin d ⊕ κ → ℤ) → M) :
    ∑ a ∈ aux_A 𝒮 bv B, f a = ∑ s ∈ 𝒮, ∑ u ∈ aux_U bv B s, f (Sum.elim s u) := by
  unfold aux_A
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_image]
    intro u _ u' _ h
    funext j
    simpa using congrFun h (Sum.inr j)
  · intro s _ s' _ hss'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha ha'
    simp only [Finset.mem_image] at ha ha'
    obtain ⟨u, _, rfl⟩ := ha
    obtain ⟨u', _, h⟩ := ha'
    apply hss'
    funext i
    simpa using (congrFun h (Sum.inl i)).symm

lemma aux_mem_A {𝒮 : Finset (Fin d → ℤ)} {bv : κ → Fin d → ℝ} {B : ℝ} {a : Fin d ⊕ κ → ℤ} :
    a ∈ aux_A 𝒮 bv B ↔ ∃ s ∈ 𝒮, ∃ u ∈ aux_U bv B s, Sum.elim s u = a := by
  simp [aux_A, Finset.mem_biUnion, Finset.mem_image]

omit [DecidableEq κ] in
lemma aux_Fhat_elim (g : ℝ → ℝ) (c : (Fin d → ℤ) → ℝ) (bv : κ → Fin d → ℝ) (B δ : ℝ)
    (s : Fin d → ℤ) (u : κ → ℤ) :
    aux_Fhat g c bv B δ (Sum.elim s u) =
      (c s : ℂ) * (∏ j, aux_I g B (dotZ s (bv j)) (u j)) / ((1 + δ : ℝ) : ℂ) := rfl

lemma aux_range_eq (g : ℝ → ℝ) (c : (Fin d → ℤ) → ℝ) (𝒮 : Finset (Fin d → ℤ))
    (bv : κ → Fin d → ℝ) (B δ : ℝ) (y : Fin d ⊕ κ → ℝ) :
    ∑ a ∈ aux_A 𝒮 bv B, aux_Fhat g c bv B δ a * e (dotZ a y) =
      aux_T g c 𝒮 bv B (fun i => y (Sum.inl i)) (fun j => y (Sum.inr j)) /
        ((1 + δ : ℝ) : ℂ) := by
  rw [aux_sum_A, aux_T, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∀ u : κ → ℤ, aux_Fhat g c bv B δ (Sum.elim s u) * e (dotZ (Sum.elim s u) y) =
      (c s : ℂ) * e (dotZ s (fun i => y (Sum.inl i))) / ((1 + δ : ℝ) : ℂ) *
        ∏ j, (aux_I g B (dotZ s (bv j)) (u j) * e (u j * y (Sum.inr j))) := by
    intro u
    rw [aux_Fhat_elim, aux_dotZ_sumElim, e_add, e_sum, Finset.prod_mul_distrib]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  unfold aux_U aux_H
  rw [Finset.prod_univ_sum]
  ring

omit [DecidableEq κ] in
lemma aux_T_conj (g : ℝ → ℝ) (c : (Fin d → ℤ) → ℝ) (𝒮 : Finset (Fin d → ℤ))
    (hneg : ∀ s ∈ 𝒮, -s ∈ 𝒮 ∧ c (-s) = c s) (bv : κ → Fin d → ℝ) (B : ℝ) (y : Fin d → ℝ)
    (z : κ → ℝ) : (starRingEnd ℂ) (aux_T g c 𝒮 bv B y z) = aux_T g c 𝒮 bv B y z := by
  unfold aux_T
  rw [map_sum]
  refine Finset.sum_nbij' (fun s => -s) (fun s => -s) (fun s hs => (hneg s hs).1)
    (fun s hs => (hneg s hs).1) (fun s _ => neg_neg s) (fun s _ => neg_neg s) fun s hs => ?_
  rw [map_mul, map_mul, map_prod, Complex.conj_ofReal, conj_e]
  simp_rw [aux_conj_H]
  rw [(hneg s hs).2]
  simp only [dotZ_neg_left]

omit [DecidableEq κ] in
lemma aux_T_round (g : ℝ → ℝ) (c : (Fin d → ℤ) → ℝ) (𝒮 : Finset (Fin d → ℤ))
    (bv : κ → Fin d → ℝ) (B : ℝ) (y : Fin d → ℝ) (z : κ → ℝ) :
    aux_T g c 𝒮 bv B y z = aux_T g c 𝒮 bv B y (fun j => z j - round (z j)) := by
  unfold aux_T
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_congr rfl fun j _ => aux_H_sub_round g B (dotZ s (bv j)) (z j)]

omit [DecidableEq κ] in
lemma aux_prod_h (g : ℝ → ℝ) (bv : κ → Fin d → ℝ) (B : ℝ) (s : Fin d → ℤ) (z : κ → ℝ) :
    ∏ j, aux_h g B (dotZ s (bv j)) (z j) =
      ((∏ j, g (z j) : ℝ) : ℂ) * e (dotZ s (∑ j, (B * z j ^ 2 / 2) • bv j)) := by
  unfold aux_h
  rw [Finset.prod_mul_distrib, aux_dotZ_sum_right, e_sum, Complex.ofReal_prod]
  have : ∀ j, B * dotZ s (bv j) * z j ^ 2 / 2 = dotZ s ((B * z j ^ 2 / 2) • bv j) := by
    intro j
    rw [dotZ_smul_right]
    ring
  simp_rw [this]

omit [DecidableEq κ] in
lemma aux_T_close {g : ℝ → ℝ} {R : ℝ} (hg : AuxBump g R) (c : (Fin d → ℤ) → ℝ)
    (𝒮 : Finset (Fin d → ℤ)) (bv : κ → Fin d → ℝ) {K : ℝ}
    (hK : ∀ B : ℝ, 0 ≤ B → ∀ b : ℝ, ∀ w : ℤ, B * |b| / 2 < |(w : ℝ)| →
      ‖aux_I g B b w‖ ≤ K / (w : ℝ) ^ 2)
    {B : ℝ} (hB : 0 ≤ B) {ε : ℝ} (hε : 0 ≤ ε)
    (htail : ∀ s ∈ 𝒮, ∀ j, aux_tail K B (dotZ s (bv j)) ≤ ε) (y : Fin d → ℝ) {z : κ → ℝ}
    (hz : ∀ j, |z j| ≤ 1 / 2) :
    ‖aux_T g c 𝒮 bv B y z - ((∏ j, g (z j) : ℝ) : ℂ) *
        ∑ s ∈ 𝒮, (c s : ℂ) * e (dotZ s (y + ∑ j, (B * z j ^ 2 / 2) • bv j))‖
      ≤ (∑ s ∈ 𝒮, |c s|) * (Fintype.card κ * ε * (1 + ε) ^ Fintype.card κ) := by
  unfold aux_T
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  have h1 : ((∏ j, g (z j) : ℝ) : ℂ) * ((c s : ℂ) * e (dotZ s (y + ∑ j, (B * z j ^ 2 / 2) • bv j)))
      = (c s : ℂ) * e (dotZ s y) * ∏ j, aux_h g B (dotZ s (bv j)) (z j) := by
    rw [aux_prod_h, dotZ_add_right, e_add]
    ring
  rw [h1, ← mul_sub, norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h2 := aux_norm_prod_sub_prod_le Finset.univ
    (fun j => aux_h g B (dotZ s (bv j)) (z j)) (fun j => aux_H g B (dotZ s (bv j)) (z j)) hε
    (fun j _ => by rw [aux_norm_h hg]; exact hg.le_one _)
    (fun j _ => by
      rw [norm_sub_rev]
      exact (aux_h_sub_H_le hg hK hB _ (hz j)).trans (htail s hs j))
  simpa using h2

lemma aux_tail_nonneg {K : ℝ} (hK : 0 ≤ K) (B b : ℝ) : 0 ≤ aux_tail K B b :=
  tsum_nonneg fun _ => div_nonneg hK (sq_nonneg _)

lemma aux_energy_eq (g : ℝ → ℝ) (c : (Fin d → ℤ) → ℝ) (𝒮 : Finset (Fin d → ℤ))
    (bv : κ → Fin d → ℝ) (B δ : ℝ) (hδ : 0 < δ) :
    ∑ a ∈ aux_A 𝒮 bv B, ‖aux_Fhat g c bv B δ a‖ ^ 2 =
      ∑ s ∈ 𝒮, c s ^ 2 / (1 + δ) ^ 2 *
        ∏ j, ∑ w ∈ aux_W B (dotZ s (bv j)), ‖aux_I g B (dotZ s (bv j)) w‖ ^ 2 := by
  rw [aux_sum_A]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∀ u : κ → ℤ, ‖aux_Fhat g c bv B δ (Sum.elim s u)‖ ^ 2 =
      c s ^ 2 / (1 + δ) ^ 2 * ∏ j, ‖aux_I g B (dotZ s (bv j)) (u j)‖ ^ 2 := by
    intro u
    rw [aux_Fhat_elim, norm_div, norm_mul, norm_prod, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 1 + δ), div_pow,
      mul_pow, sq_abs, ← Finset.prod_pow]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  unfold aux_U
  rw [Finset.prod_univ_sum]

omit [DecidableEq κ] in
lemma aux_dotZ_v (γ : Fin d → ℝ) (L : ℝ) (s : Fin d → ℤ) (u : κ → ℤ) :
    dotZ (Sum.elim s u) (Sum.elim (fun i => γ i / L) (0 : κ → ℝ)) = dotZ s γ / L := by
  rw [aux_dotZ_sumElim]
  simp [dotZ, Finset.sum_div, mul_div_assoc]

lemma aux_card_U_le {bv : κ → Fin d → ℝ} {B η : ℝ} (hB : 0 < B) {s : Fin d → ℤ}
    (hbη : ∀ j, 1 / (B * |dotZ s (bv j)|) ≤ η) (hb : ∀ j, dotZ s (bv j) ≠ 0) :
    ((aux_U bv B s).card : ℝ) ≤
      (1 + η) ^ Fintype.card κ * (B ^ Fintype.card κ * ∏ j, |dotZ s (bv j)|) := by
  unfold aux_U
  rw [Fintype.card_piFinset]
  push_cast
  calc ∏ j, ((aux_W B (dotZ s (bv j))).card : ℝ)
      ≤ ∏ j : κ, ((1 + η) * (B * |dotZ s (bv j)|)) := by
        refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
        refine (aux_card_W_le hB.le).trans ?_
        have hpos : 0 < B * |dotZ s (bv j)| := mul_pos hB (abs_pos.2 (hb j))
        have := hbη j
        rw [div_le_iff₀ hpos] at this
        nlinarith
    _ = (1 + η) ^ Fintype.card κ * (B ^ Fintype.card κ * ∏ j, |dotZ s (bv j)|) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_const, Finset.card_univ]

omit [DecidableEq κ] in
lemma aux_prod_I_sq_le {g : ℝ → ℝ} {bv : κ → Fin d → ℝ} {B η : ℝ} (hB : 0 < B) {s : Fin d → ℤ}
    (hb : ∀ j, dotZ s (bv j) ≠ 0)
    (hI : ∀ j, ∀ w : ℝ, ‖aux_I g B (dotZ s (bv j)) w‖ ≤ (1 + η) / Real.sqrt (B * |dotZ s (bv j)|))
    (u : κ → ℤ) :
    ∏ j, ‖aux_I g B (dotZ s (bv j)) (u j)‖ ^ 2 ≤
      ((1 + η) ^ Fintype.card κ) ^ 2 / (B ^ Fintype.card κ * ∏ j, |dotZ s (bv j)|) := by
  calc ∏ j, ‖aux_I g B (dotZ s (bv j)) (u j)‖ ^ 2
      ≤ ∏ j : κ, ((1 + η) ^ 2 / (B * |dotZ s (bv j)|)) := by
        refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
        have hpos : 0 < B * |dotZ s (bv j)| := mul_pos hB (abs_pos.2 (hb j))
        calc ‖aux_I g B (dotZ s (bv j)) (u j)‖ ^ 2
            ≤ ((1 + η) / Real.sqrt (B * |dotZ s (bv j)|)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hI j (u j)) 2
          _ = (1 + η) ^ 2 / (B * |dotZ s (bv j)|) := by
              rw [div_pow, Real.sq_sqrt hpos.le]
    _ = ((1 + η) ^ Fintype.card κ) ^ 2 / (B ^ Fintype.card κ * ∏ j, |dotZ s (bv j)|) := by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_const, Finset.card_univ, ← pow_mul, ← pow_mul, mul_comm 2]

/-- **The assembly.** Given the model data, curvature data, a bump `g` and suitable parameters
`ε, η, B`, the truncated and normalised polynomial satisfies all items of Proposition 5.1. -/
theorem aux_main {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20)
    {𝒮 : Finset (Fin d → ℤ)} {c : (Fin d → ℤ) → ℝ}
    (hM1 : (1 - δ) * (ρ * (1 - ρ)) ≤ ∑ s ∈ 𝒮, c s ^ 2) (hM2 : ∑ s ∈ 𝒮, c s ^ 2 ≤ ρ * (1 - ρ))
    (hneg : ∀ s ∈ 𝒮, -s ∈ 𝒮 ∧ c (-s) = c s) (h0 : (0 : Fin d → ℤ) ∉ 𝒮)
    (hpar : ∀ s ∈ 𝒮, ∀ s' ∈ 𝒮, AMM.Parallel s s' → s = s' ∨ s = -s')
    (htwo : ∃ s ∈ 𝒮, ∃ s' ∈ 𝒮, ¬ AMM.Parallel s s')
    (hq : ∀ y : Fin d → ℝ, ∃ x : ℝ, ∑ s ∈ 𝒮, (c s : ℂ) * e (dotZ s y) = x ∧ -ρ ≤ x ∧ x ≤ 1 - ρ)
    {γ : Fin d → ℝ} (hγ : ∀ s ∈ 𝒮, dotZ s γ ≠ 0)
    {bv : κ → Fin d → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hcurv : ∀ s ∈ 𝒮, (1 - δ) * τ * c s ^ 2 / |dotZ s γ| ≤ ∏ j, |dotZ s (bv j)| ∧
        ∏ j, |dotZ s (bv j)| ≤ (1 + δ) * τ * c s ^ 2 / |dotZ s γ|)
    (hb : ∀ s ∈ 𝒮, ∀ j, dotZ s (bv j) ≠ 0)
    {g : ℝ → ℝ} {R : ℝ} (hg : AuxBump g R) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ B : ℝ, 0 ≤ B → ∀ b : ℝ, ∀ w : ℤ, B * |b| / 2 < |(w : ℝ)| →
      ‖aux_I g B b w‖ ≤ K / (w : ℝ) ^ 2)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : (∑ s ∈ 𝒮, |c s|) * (Fintype.card κ * ε * (1 + ε) ^ Fintype.card κ) ≤
      δ * min ρ (1 - ρ))
    (hIg : 0 ≤ (∫ x, g x ^ 2) - 2 * ε)
    (hpow : (1 - 2 * δ) ^ 2 ≤ ((∫ x, g x ^ 2) - 2 * ε) ^ Fintype.card κ)
    {η : ℝ} (hη : 0 ≤ η) (hηD : (1 + η) ^ Fintype.card κ ≤ 1 + δ)
    {B : ℝ} (hB : 0 < B)
    (htail : ∀ s ∈ 𝒮, ∀ j, aux_tail K B (dotZ s (bv j)) ≤ ε)
    (hI : ∀ s ∈ 𝒮, ∀ j, ∀ w : ℝ,
      ‖aux_I g B (dotZ s (bv j)) w‖ ≤ (1 + η) / Real.sqrt (B * |dotZ s (bv j)|))
    (hbη : ∀ s ∈ 𝒮, ∀ j, 1 / (B * |dotZ s (bv j)|) ≤ η) :
    Nonempty (AuxPoly ρ δ (Fin d ⊕ κ)) := by
  set M := ∑ s ∈ 𝒮, c s ^ 2 with hM_def
  set D := Fintype.card κ with hD_def
  have hMpos : 0 < M := by
    have : 0 < (1 - δ) * (ρ * (1 - ρ)) := by
      have : 0 < 1 - ρ := by linarith
      have : 0 < 1 - δ := by linarith
      positivity
    linarith
  set L := τ * B ^ D * (1 + δ) ^ 3 * M with hL_def
  have hLpos : 0 < L := by positivity
  set A := aux_A 𝒮 bv B with hA_def
  set v : Fin d ⊕ κ → ℝ := Sum.elim (fun i => γ i / L) (0 : κ → ℝ) with hv_def
  have hΔpos : ∀ s ∈ 𝒮, 0 < ∏ j, |dotZ s (bv j)| :=
    fun s hs => Finset.prod_pos fun j _ => abs_pos.2 (hb s hs j)
  refine ⟨{
    A := A
    Fhat := aux_Fhat g c bv B δ
    M := M
    v := v
    M_lower := hM1
    M_upper := hM2
    zero_notMem := ?_
    neg_mem := ?_
    parallel := ?_
    two_directions := ?_
    range := ?_
    energy := ?_
    lam_ne := ?_
    lam_sum := ?_
    coef := ?_ }⟩
  · -- `0 ∉ A`
    intro h
    obtain ⟨s, hs, u, -, hsu⟩ := aux_mem_A.1 h
    apply h0
    have : s = 0 := funext fun i => by simpa using congrFun hsu (Sum.inl i)
    rwa [this] at hs
  · -- `A = -A`
    intro a ha
    obtain ⟨s, hs, u, hu, rfl⟩ := aux_mem_A.1 ha
    refine aux_mem_A.2 ⟨-s, (hneg s hs).1, -u, ?_, ?_⟩
    · simp only [aux_U, Fintype.mem_piFinset] at hu ⊢
      intro j
      rw [dotZ_neg_left, aux_W_neg]
      exact aux_neg_mem_W (hu j)
    · funext x
      cases x <;> simp
  · -- parallel frequencies are equal or opposite
    intro a ha a' ha' hpa
    obtain ⟨s, hs, u, -, rfl⟩ := aux_mem_A.1 ha
    obtain ⟨s', hs', u', -, rfl⟩ := aux_mem_A.1 ha'
    obtain ⟨t, ht⟩ := hpa
    have hss' : AMM.Parallel s s' := ⟨t, fun i => by simpa using ht (Sum.inl i)⟩
    have hs0 : s ≠ 0 := fun h => h0 (h ▸ hs)
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra h
      exact hs0 (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
    have hsi : (s i : ℝ) ≠ 0 := by exact_mod_cast hi
    rcases hpar s hs s' hs' hss' with h | h
    · left
      subst h
      have ht1 : t = 1 := by
        have := ht (Sum.inl i)
        simp only [Sum.elim_inl] at this
        have : (t - 1) * (s i : ℝ) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact absurd h hsi
      funext x
      cases x with
      | inl i => rfl
      | inr j =>
        have := ht (Sum.inr j)
        simp only [Sum.elim_inr, ht1, one_mul] at this
        simpa using this
    · right
      have hs' : s' = -s := by rw [h, neg_neg]
      have hs'i : (s' i : ℝ) = -(s i : ℝ) := by rw [hs']; simp
      have ht1 : t = -1 := by
        have := ht (Sum.inl i)
        simp only [Sum.elim_inl] at this
        rw [hs'i] at this
        have : (t + 1) * (s i : ℝ) = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact absurd h' hsi
      funext x
      cases x with
      | inl i => simp [h]
      | inr j =>
        have := ht (Sum.inr j)
        simp only [Sum.elim_inr, ht1, neg_one_mul] at this
        simp only [Sum.elim_inr, Pi.neg_apply]
        exact_mod_cast this
  · -- two nonparallel frequencies
    obtain ⟨s, hs, s', hs', hnp⟩ := htwo
    have h0U : ∀ s, (0 : κ → ℤ) ∈ aux_U bv B s := by
      intro s
      simp only [aux_U, Fintype.mem_piFinset]
      exact fun j => aux_zero_mem_W _ _
    refine ⟨Sum.elim s 0, aux_mem_A.2 ⟨s, hs, 0, h0U s, rfl⟩, Sum.elim s' 0,
      aux_mem_A.2 ⟨s', hs', 0, h0U s', rfl⟩, ?_⟩
    rintro ⟨t, ht⟩
    exact hnp ⟨t, fun i => by simpa using ht (Sum.inl i)⟩
  · -- range
    intro y
    rw [aux_range_eq]
    set y' : Fin d → ℝ := fun i => y (Sum.inl i)
    set z : κ → ℝ := fun j => y (Sum.inr j)
    set T := aux_T g c 𝒮 bv B y' z with hT_def
    have hreal : ((T.re : ℝ) : ℂ) = T := by
      rw [← Complex.conj_eq_iff_re]
      exact aux_T_conj g c 𝒮 hneg bv B y' z
    set z' : κ → ℝ := fun j => z j - round (z j)
    have hz' : ∀ j, |z' j| ≤ 1 / 2 := fun j => abs_sub_round _
    have hT' : T = aux_T g c 𝒮 bv B y' z' := aux_T_round g c 𝒮 bv B y' z
    obtain ⟨xq, hxq, hxq1, hxq2⟩ := hq (y' + ∑ j, (B * z' j ^ 2 / 2) • bv j)
    have hclose := aux_T_close hg c 𝒮 bv hK hB.le hε htail y' hz'
    rw [hxq, ← hT'] at hclose
    set Pg := ∏ j, g (z' j) with hPg
    have h1 : T - ((Pg : ℝ) : ℂ) * (xq : ℂ) = ((T.re - Pg * xq : ℝ) : ℂ) := by
      rw [← hreal]
      push_cast
      simp
    rw [h1, Complex.norm_real, Real.norm_eq_abs] at hclose
    have hclose' : |T.re - Pg * xq| ≤ δ * min ρ (1 - ρ) := hclose.trans hsmall
    have hP0 : 0 ≤ Pg := Finset.prod_nonneg fun j _ => hg.nonneg _
    have hP1 : Pg ≤ 1 := Finset.prod_le_one₀ (fun j _ => hg.nonneg _) fun j _ => hg.le_one _
    have h3 : -ρ ≤ Pg * xq := by nlinarith
    have h4 : Pg * xq ≤ 1 - ρ := by nlinarith
    have hm1 : min ρ (1 - ρ) ≤ ρ := min_le_left _ _
    have hm2 : min ρ (1 - ρ) ≤ 1 - ρ := min_le_right _ _
    have hab := abs_le.1 hclose'
    have hδpos : (0 : ℝ) < 1 + δ := by linarith
    refine ⟨T.re / (1 + δ), ?_, ?_, ?_⟩
    · rw [Complex.ofReal_div, hreal]
    · rw [le_div_iff₀ hδpos]
      nlinarith
    · rw [div_le_iff₀ hδpos]
      nlinarith
  · -- energy
    rw [aux_energy_eq g c 𝒮 bv B δ hδ0]
    have hprod : ∀ s ∈ 𝒮, (1 - 2 * δ) ^ 2 ≤
        ∏ j, ∑ w ∈ aux_W B (dotZ s (bv j)), ‖aux_I g B (dotZ s (bv j)) w‖ ^ 2 := by
      intro s hs
      refine hpow.trans ?_
      rw [show ((∫ x, g x ^ 2) - 2 * ε) ^ D = ∏ _j : κ, ((∫ x, g x ^ 2) - 2 * ε) by
        rw [Finset.prod_const, Finset.card_univ]]
      refine Finset.prod_le_prod₀ (fun _ _ => hIg) fun j _ => ?_
      have := aux_sum_sq_I_ge hg B (dotZ s (bv j)) (aux_tail_nonneg hK0 B _)
        (fun z hz => aux_h_sub_H_le hg hK hB.le _ hz)
      linarith [htail s hs j]
    have hδ' : (1 - 3 * δ) ^ 2 ≤ (1 - 2 * δ) ^ 2 / (1 + δ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 0 ≤ (1 - 3 * δ) * (1 + δ) := by
        have : 0 ≤ 1 - 3 * δ := by linarith
        positivity
      have h2 : (1 - 3 * δ) * (1 + δ) ≤ 1 - 2 * δ := by nlinarith
      calc (1 - 3 * δ) ^ 2 * (1 + δ) ^ 2 = ((1 - 3 * δ) * (1 + δ)) ^ 2 := by ring
        _ ≤ (1 - 2 * δ) ^ 2 := pow_le_pow_left₀ h1 h2 2
    rw [hM_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    calc (1 - 3 * δ) ^ 2 * c s ^ 2 ≤ (1 - 2 * δ) ^ 2 / (1 + δ) ^ 2 * c s ^ 2 :=
          mul_le_mul_of_nonneg_right hδ' (sq_nonneg _)
      _ = c s ^ 2 / (1 + δ) ^ 2 * (1 - 2 * δ) ^ 2 := by ring
      _ ≤ c s ^ 2 / (1 + δ) ^ 2 *
          ∏ j, ∑ w ∈ aux_W B (dotZ s (bv j)), ‖aux_I g B (dotZ s (bv j)) w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hprod s hs) (by positivity)
  · -- `λ_a ≠ 0`
    intro a ha
    obtain ⟨s, hs, u, -, rfl⟩ := aux_mem_A.1 ha
    rw [hv_def, aux_dotZ_v]
    exact div_ne_zero (hγ s hs) hLpos.ne'
  · -- `∑ |λ_a| ≤ 1/(1+δ)`
    rw [aux_sum_A]
    simp_rw [hv_def, aux_dotZ_v, Finset.sum_const, nsmul_eq_mul]
    have hterm : ∀ s ∈ 𝒮, ((aux_U bv B s).card : ℝ) * |dotZ s γ / L| ≤
        c s ^ 2 / ((1 + δ) * M) := by
      intro s hs
      have hν : 0 < |dotZ s γ| := abs_pos.2 (hγ s hs)
      have hcard := aux_card_U_le hB (hbη s hs) (hb s hs)
      have hcu := (hcurv s hs).2
      rw [abs_div, abs_of_pos hLpos]
      have hBD : 0 < B ^ D := by positivity
      calc ((aux_U bv B s).card : ℝ) * (|dotZ s γ| / L)
          ≤ ((1 + η) ^ D * (B ^ D * ∏ j, |dotZ s (bv j)|)) * (|dotZ s γ| / L) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ ((1 + δ) * (B ^ D * ((1 + δ) * τ * c s ^ 2 / |dotZ s γ|))) * (|dotZ s γ| / L) := by
            gcongr
        _ = c s ^ 2 / ((1 + δ) * M) := by
            rw [hL_def]
            field_simp
    calc ∑ s ∈ 𝒮, ((aux_U bv B s).card : ℝ) * |dotZ s γ / L|
        ≤ ∑ s ∈ 𝒮, c s ^ 2 / ((1 + δ) * M) := Finset.sum_le_sum hterm
      _ = 1 / (1 + δ) := by
          rw [← Finset.sum_div, ← hM_def]
          field_simp
  · -- coefficient bound
    intro a ha
    obtain ⟨s, hs, u, -, rfl⟩ := aux_mem_A.1 ha
    rw [hv_def, aux_dotZ_v]
    have hν : 0 < |dotZ s γ| := abs_pos.2 (hγ s hs)
    have hΔ := hΔpos s hs
    have hBD : 0 < B ^ D := by positivity
    have hcl := (hcurv s hs).1
    have hδ1' : 0 < 1 - δ := by linarith
    have hsq : ‖aux_Fhat g c bv B δ (Sum.elim s u)‖ ^ 2 ≤
        (1 + δ) ^ 3 / (1 - δ) * (M * |dotZ s γ / L|) := by
      rw [aux_Fhat_elim, norm_div, norm_mul, norm_prod, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 1 + δ), div_pow,
        mul_pow, sq_abs, ← Finset.prod_pow]
      have hP := aux_prod_I_sq_le hB (hb s hs) (hI s hs) u
      have hηD2 : ((1 + η) ^ D) ^ 2 ≤ (1 + δ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hηD 2
      calc (c s ^ 2 * ∏ j, ‖aux_I g B (dotZ s (bv j)) (u j)‖ ^ 2) / (1 + δ) ^ 2
          ≤ (c s ^ 2 * (((1 + η) ^ D) ^ 2 / (B ^ D * ∏ j, |dotZ s (bv j)|))) / (1 + δ) ^ 2 := by
            gcongr
        _ ≤ (c s ^ 2 * ((1 + δ) ^ 2 / (B ^ D * ∏ j, |dotZ s (bv j)|))) / (1 + δ) ^ 2 := by
            gcongr
        _ = c s ^ 2 / (B ^ D * ∏ j, |dotZ s (bv j)|) := by
            field_simp
        _ ≤ (1 + δ) ^ 3 / (1 - δ) * (M * |dotZ s γ / L|) := by
            rw [abs_div, abs_of_pos hLpos, hL_def, div_le_iff₀ (by positivity)]
            rw [div_le_iff₀ hν] at hcl
            field_simp
            nlinarith
    have hK : Kδ δ * Real.sqrt (M * |dotZ s γ / L|) =
        Real.sqrt ((1 + δ) ^ 3 / (1 - δ) * (M * |dotZ s γ / L|)) := by
      rw [Kδ, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (1 + δ) ^ 3 / (1 - δ))]
    rw [hK]
    exact Real.le_sqrt_of_sq_le hsq

end Assembly

/-! ### Choice of the parameters `γ, b_j, τ, g, ε, η, B` -/

theorem aux_exists_auxPoly {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 20) : ∃ (ι : Type) (_ : Fintype ι), Nonempty (AuxPoly ρ δ ι) := by
  classical
  obtain ⟨d, 𝒮, c, hM1, hM2, hc0, hneg, h0, hpar, htwo, hq⟩ := exists_model hρ0 hρ1 hδ0
  -- Step 1: a direction `γ` with `s · γ ≠ 0` on `𝒮`, then the curvature vectors
  obtain ⟨γ, hγ'⟩ := aux_exists_forall_sum_mul_ne_zero 𝒮 (fun s => aux_toR s) fun s hs h => h0 (by
    have : s = 0 := funext fun i => by simpa [aux_toR] using congrFun h i
    rwa [this] at hs)
  have hγ : ∀ s ∈ 𝒮, dotZ s γ ≠ 0 := hγ'
  obtain ⟨bv, τ, hτ, hcurv⟩ := aux_curvature hδ0 𝒮 c hc0 hneg hpar γ hγ
  set D := Fintype.card ↥(𝒮.filter fun s => 0 < dotZ s γ) with hD
  have hb : ∀ s ∈ 𝒮, ∀ j, dotZ s (bv j) ≠ 0 := by
    intro s hs j hzero
    have hpos : 0 < ∏ j, |dotZ s (bv j)| := by
      refine lt_of_lt_of_le ?_ (hcurv s hs).1
      have := hc0 s hs
      have := abs_pos.2 (hγ s hs)
      have : 0 < 1 - δ := by linarith
      positivity
    have : ∏ j, |dotZ s (bv j)| = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hzero, abs_zero])
    linarith
  -- Step 2: the bump function
  have hD1 : (0 : ℝ) < D + 1 := by positivity
  set r : ℝ := 1 / 2 - δ / (4 * (D + 1)) with hr
  set R : ℝ := 1 / 2 - δ / (8 * (D + 1)) with hR
  have hδD : δ / (8 * (D + 1)) < δ / (4 * (D + 1)) := by
    apply div_lt_div_of_pos_left hδ0 (by positivity)
    linarith
  have hδD' : δ / (4 * (D + 1)) ≤ δ / 4 := by
    apply div_le_div_of_nonneg_left hδ0.le (by norm_num)
    have : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    linarith
  have hr0 : 0 < r := by
    have : 0 < δ / (8 * (D + 1)) := by positivity
    simp only [hr]
    linarith
  have hrR : r < R := by simp only [hr, hR]; linarith
  have hR0 : 0 < R := hr0.trans hrR
  have hR1 : R < 1 / 2 := by
    have : 0 < δ / (8 * (D + 1)) := by positivity
    simp only [hR]
    linarith
  obtain ⟨g, hg_smooth, hg01, -, hg0, hgc, hgint⟩ := exists_bump 0 r R hr0 hrR
  have hg : AuxBump g R :=
    ⟨hg_smooth, fun x => (hg01 x).1, fun x => (hg01 x).2,
      fun x hx => hg0 x (by simpa using hx), hR0.le, hR1, hgc⟩
  set Ig := ∫ x, g x ^ 2 with hIg
  have hIgpos : 0 < Ig := by linarith
  have hIgD : (1 - 2 * δ) ^ 2 < Ig ^ D := by
    have hbern : 1 + (D : ℝ) * (-(δ / (2 * (D + 1)))) ≤ (1 + -(δ / (2 * (D + 1)))) ^ D := by
      refine one_add_mul_le_pow ?_ D
      have : δ / (2 * (D + 1)) ≤ δ / 2 := by
        apply div_le_div_of_nonneg_left hδ0.le (by norm_num)
        have : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
        linarith
      linarith
    have h2r : 1 + -(δ / (2 * (D + 1))) = 2 * r := by
      simp only [hr]
      field_simp
      ring
    have hDfrac : (D : ℝ) * (δ / (2 * (D + 1))) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc (1 - 2 * δ) ^ 2 < 1 - δ / 2 := by nlinarith
      _ ≤ 1 + (D : ℝ) * (-(δ / (2 * (D + 1)))) := by linarith
      _ ≤ (2 * r) ^ D := by rw [← h2r]; exact hbern
      _ ≤ Ig ^ D := pow_le_pow_left₀ (by linarith) hgint D
  -- the tail constant
  obtain ⟨K, hK0, hK⟩ := aux_I_le_of_large hg
  -- choice of `ε`
  have hm : 0 < δ * min ρ (1 - ρ) := mul_pos hδ0 (lt_min hρ0 (by linarith))
  obtain ⟨ε, ⟨hε1, hε2, hε3⟩, hεpos⟩ : ∃ ε : ℝ,
      ((∑ s ∈ 𝒮, |c s|) * (D * ε * (1 + ε) ^ D) < δ * min ρ (1 - ρ) ∧
        0 < Ig - 2 * ε ∧ (1 - 2 * δ) ^ 2 < (Ig - 2 * ε) ^ D) ∧ 0 < ε := by
    have h1 : Tendsto (fun ε : ℝ => (∑ s ∈ 𝒮, |c s|) * (D * ε * (1 + ε) ^ D)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun ε : ℝ => (∑ s ∈ 𝒮, |c s|) * (D * ε * (1 + ε) ^ D) := by
        fun_prop
      simpa using hc.tendsto 0
    have h2 : Tendsto (fun ε : ℝ => Ig - 2 * ε) (𝓝 0) (𝓝 Ig) := by
      have hc : Continuous fun ε : ℝ => Ig - 2 * ε := by fun_prop
      simpa using hc.tendsto 0
    have h3 : Tendsto (fun ε : ℝ => (Ig - 2 * ε) ^ D) (𝓝 0) (𝓝 (Ig ^ D)) := h2.pow D
    have e1 := h1.eventually_lt_const hm
    have e2 := h2.eventually_const_lt hIgpos
    have e3 := h3.eventually_const_lt hIgD
    exact (((e1.and (e2.and e3)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  -- choice of `η`
  obtain ⟨η, hηD, hηpos⟩ : ∃ η : ℝ, (1 + η) ^ D < 1 + δ ∧ 0 < η := by
    have h1 : Tendsto (fun η : ℝ => (1 + η) ^ D) (𝓝 0) (𝓝 1) := by
      have hc : Continuous fun η : ℝ => (1 + η) ^ D := by fun_prop
      simpa using hc.tendsto 0
    have e := h1.eventually_lt_const (by linarith : (1 : ℝ) < 1 + δ)
    exact ((e.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  -- choice of `B`
  obtain ⟨B, hB, htail, hI, hbη⟩ : ∃ B : ℝ, 0 < B ∧
      (∀ s ∈ 𝒮, ∀ j, aux_tail K B (dotZ s (bv j)) ≤ ε) ∧
      (∀ s ∈ 𝒮, ∀ j, ∀ w : ℝ,
        ‖aux_I g B (dotZ s (bv j)) w‖ ≤ (1 + η) / Real.sqrt (B * |dotZ s (bv j)|)) ∧
      (∀ s ∈ 𝒮, ∀ j, 1 / (B * |dotZ s (bv j)|) ≤ η) := by
    have e0 : ∀ᶠ B in atTop, (0 : ℝ) < B := eventually_gt_atTop 0
    have e1 : ∀ᶠ B in atTop, ∀ s ∈ 𝒮, ∀ j, aux_tail K B (dotZ s (bv j)) ≤ ε := by
      rw [Filter.eventually_all_finset]
      intro s hs
      rw [Filter.eventually_all]
      intro j
      exact ((aux_tendsto_tail K (hb s hs j)).eventually_lt_const hεpos).mono fun B h => h.le
    have e2 : ∀ᶠ B in atTop, ∀ s ∈ 𝒮, ∀ j, ∀ w : ℝ,
        ‖aux_I g B (dotZ s (bv j)) w‖ ≤ (1 + η) / Real.sqrt (B * |dotZ s (bv j)|) := by
      rw [Filter.eventually_all_finset]
      intro s hs
      rw [Filter.eventually_all]
      intro j
      exact aux_I_le_eventually hg (hb s hs j) hηpos
    have e3 : ∀ᶠ B in atTop, ∀ s ∈ 𝒮, ∀ j, 1 / (B * |dotZ s (bv j)|) ≤ η := by
      rw [Filter.eventually_all_finset]
      intro s hs
      rw [Filter.eventually_all]
      intro j
      have hbpos : 0 < |dotZ s (bv j)| := abs_pos.2 (hb s hs j)
      filter_upwards [eventually_ge_atTop (1 / (η * |dotZ s (bv j)|)), eventually_gt_atTop 0]
        with B hB1 hB0
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hB1
      nlinarith
    exact (e0.and (e1.and (e2.and e3))).exists
  exact ⟨Fin d ⊕ ↥(𝒮.filter fun s => 0 < dotZ s γ), inferInstance,
    aux_main hρ0 hρ1 hδ0 hδ1 hM1 hM2 hneg h0 hpar htwo hq hγ hτ hcurv hb hg hK0 hK hεpos.le
      hε1.le hε2.le hε3.le hηpos.le hηD.le hB htail hI hbη⟩

end AuxPolyProof

/-- **Proposition 5.1.** -/
theorem exists_auxPoly {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (AuxPoly ρ δ ι) :=
  AuxPolyProof.aux_exists_auxPoly hρ0 hρ1 hδ0 hδ1

end BourgainL1
