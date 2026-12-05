import BourgainL1.Statements

/-!
# Section 4: the model polynomial (Lemma 4.1, modification (M1))

`U_0 = ρ`, `U_j(y) = U_{j-1} + U_{j-1}(1 - U_{j-1}) cos(2π y_j)` on `𝕋^j`, `F_j = U_j - ρ`,
`V_j = ∫ F_j²`.

## Formalization

A real trigonometric polynomial on `𝕋^j` is represented by its Fourier coefficients, an element of
`TrigPoly j = AddMonoidAlgebra ℝ (Fin j → ℤ)` (finitely supported functions `ℤ^j →₀ ℝ` with the
convolution product). Evaluation `p ↦ ∑_s p̂(s) e(s·y)` is the `ℝ`-algebra homomorphism
`evalTP y : TrigPoly j →ₐ[ℝ] ℂ`. As in `BourgainL1.Basic`, `𝕋^j` with its Haar probability
measure is represented by the cube `cube j = [0,1]^j`.

The coefficients `Uhat ρ j` of `U_j` are defined by the recursion
`Û_{j+1} = ι₀ Û_j + ½ ι₊ f̂_j + ½ ι₋ f̂_j`, where `f_j = U_j (1 - U_j)` and `ι_σ` sends the
frequency `s ∈ ℤ^j` to `(s, σ) ∈ ℤ^{j+1}` (this is `cos 2πy_{j+1} = ½(e(y_{j+1}) + e(-y_{j+1}))`).
`Fhat ρ j = Û_j - ρ·δ_0` are the coefficients of `F_j` (`Model.coeff_Fhat_eq_integral`:
`F̂_j(s) = ∫ F_j e(-s·y)`) and `V ρ j = ∑_s F̂_j(s)²` (`Model.V_eq_integral`: `V_j = ∫ F_j²`).

Lemma 4.1:
* (a) `Model.U_eq_sum`, `Model.F_eq_sum` (trigonometric polynomials), `Model.U_mem_Icc`,
  `Model.F_mem_Icc`;
* (b) `Model.integral_F` (`∫ F_j = 0`), equivalently `Model.coeff_Fhat_zero` (`F̂_j(0) = 0`);
* (c) `Model.V_monotone`, `Model.V_le`, `Model.gap_le`;
* (d) `Model.Fhat_lastNonzero`;
* (e) `Model.Fhat_support_eq` (the paper's formulation), and the consequences used later:
  `Model.isSymm_Fhat`, `Model.Fhat_parallel`, `Model.Fhat_two_directions`;
* all items together: `Model.lemma_model`.
-/

open Complex Real Finset Filter Topology

noncomputable section

namespace BourgainL1

/-- The model iteration of Lemma 4.1: `U_0 = ρ` and
`U_j(y_1,…,y_j) = U_{j-1} + U_{j-1}(1 - U_{j-1}) cos(2π y_j)` with
`U_{j-1} = U_{j-1}(y_1,…,y_{j-1})`. -/
def U (ρ : ℝ) : (j : ℕ) → (Fin j → ℝ) → ℝ
  | 0 => fun _ => ρ
  | j + 1 => fun y =>
      U ρ j (Fin.init y) + U ρ j (Fin.init y) * (1 - U ρ j (Fin.init y)) *
        Real.cos (2 * π * y (Fin.last j))

namespace Model

/-! ### Trigonometric polynomials on `𝕋^j` -/

/-- Real trigonometric polynomials on `𝕋^j`, given by their Fourier coefficients `ℤ^j →₀ ℝ`
(accessed with `.coeff`); multiplication is convolution of coefficients. -/
abbrev TrigPoly (j : ℕ) := AddMonoidAlgebra ℝ (Fin j → ℤ)

/-- `s ↦ (s, σ)`, `ℤ^j → ℤ^{j+1}`. -/
def snocZ {j : ℕ} (σ : ℤ) (s : Fin j → ℤ) : Fin (j + 1) → ℤ := Fin.snoc s σ

@[simp] lemma snocZ_last {j : ℕ} (σ : ℤ) (s : Fin j → ℤ) : snocZ σ s (Fin.last j) = σ := by
  simp [snocZ]

@[simp] lemma init_snocZ {j : ℕ} (σ : ℤ) (s : Fin j → ℤ) : Fin.init (snocZ σ s) = s := by
  simp [snocZ]

lemma snocZ_injective {j : ℕ} (σ : ℤ) : Function.Injective (snocZ (j := j) σ) := by
  intro s t h
  have := congrArg Fin.init h
  simpa using this

lemma snocZ_init_self {j : ℕ} (t : Fin (j + 1) → ℤ) :
    snocZ (t (Fin.last j)) (Fin.init t) = t := by
  simp [snocZ, Fin.snoc_init_self]

/-- `p(y_1,…,y_j) ↦ p(y_1,…,y_j) e(σ y_{j+1})`: the frequency `s` becomes `(s, σ)`. -/
def liftLast {j : ℕ} (σ : ℤ) (p : TrigPoly j) : TrigPoly (j + 1) :=
  AddMonoidAlgebra.mapDomain (snocZ σ) p

lemma coeff_liftLast {j : ℕ} (σ : ℤ) (p : TrigPoly j) (t : Fin (j + 1) → ℤ) :
    (liftLast σ p).coeff t = if t (Fin.last j) = σ then p.coeff (Fin.init t) else 0 := by
  unfold liftLast
  rw [AddMonoidAlgebra.coeff_mapDomain]
  split_ifs with h
  · conv_lhs => rw [← snocZ_init_self t, h]
    exact Finsupp.mapDomain_apply_of_injective (snocZ_injective σ) _ _
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨s, rfl⟩
    exact h (snocZ_last σ s)

/-- The character `s ↦ e(s·y)` of `ℤ^j`. -/
def charZ {j : ℕ} (y : Fin j → ℝ) : Multiplicative (Fin j → ℤ) →* ℂ where
  toFun s := e (dotZ s.toAdd y)
  map_one' := by simp
  map_mul' s t := by simp [toAdd_mul, dotZ_add_left, e_add]

/-- Evaluation of a trigonometric polynomial at `y ∈ ℝ^j`: `p ↦ ∑_s p̂(s) e(s·y)`. -/
def evalTP {j : ℕ} (y : Fin j → ℝ) : TrigPoly j →ₐ[ℝ] ℂ :=
  AddMonoidAlgebra.lift ℝ ℂ (Fin j → ℤ) (charZ y)

lemma evalTP_apply {j : ℕ} (y : Fin j → ℝ) (p : TrigPoly j) :
    evalTP y p = ∑ s ∈ p.coeff.support, (p.coeff s : ℂ) * e (dotZ s y) := by
  rw [evalTP, AddMonoidAlgebra.lift_apply]
  simp [Finsupp.sum, charZ, Complex.real_smul]

lemma dotZ_snocZ {j : ℕ} (σ : ℤ) (s : Fin j → ℤ) (y : Fin (j + 1) → ℝ) :
    dotZ (snocZ σ s) y = dotZ s (Fin.init y) + σ * y (Fin.last j) := by
  simp [dotZ, Fin.sum_univ_castSucc, snocZ, Fin.init]

lemma evalTP_liftLast {j : ℕ} (σ : ℤ) (p : TrigPoly j) (y : Fin (j + 1) → ℝ) :
    evalTP y (liftLast σ p) = evalTP (Fin.init y) p * e (σ * y (Fin.last j)) := by
  rw [evalTP, AddMonoidAlgebra.lift_apply, evalTP, AddMonoidAlgebra.lift_apply, liftLast,
    AddMonoidAlgebra.coeff_mapDomain, Finsupp.sum_mapDomain_index]
  · simp [Finsupp.sum, Finset.sum_mul, charZ, dotZ_snocZ, e_add, mul_assoc]
  · simp
  · intros; simp [add_smul]

lemma cos_two_pi_mul_eq_e (x : ℝ) : Complex.cos (2 * π * x) = (e x + e (-x)) / 2 := by
  rw [Complex.cos, e, e]
  congr 2 <;> congr 1 <;> push_cast <;> ring

/-! ### Symmetric coefficients (real-valued polynomials) -/

/-- `p ↦ p(-y)`, i.e. `p̂ ↦ p̂(-·)`; a ring homomorphism. -/
def negHom (j : ℕ) : TrigPoly j →+* TrigPoly j :=
  AddMonoidAlgebra.mapDomainRingHom ℝ (negAddMonoidHom : (Fin j → ℤ) →+ (Fin j → ℤ))

lemma coeff_negHom {j : ℕ} (p : TrigPoly j) (t : Fin j → ℤ) :
    (negHom j p).coeff t = p.coeff (-t) := by
  have hinj : Function.Injective (negAddMonoidHom : (Fin j → ℤ) →+ (Fin j → ℤ)) := neg_injective
  have ht : t = negAddMonoidHom (-t) := by simp
  rw [negHom, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
  conv_lhs => rw [ht]
  exact Finsupp.mapDomain_apply_of_injective hinj _ _

/-- `p̂(-s) = p̂(s)` for all `s`. -/
def IsSymm {j : ℕ} (p : TrigPoly j) : Prop := ∀ s, p.coeff (-s) = p.coeff s

lemma isSymm_iff_negHom {j : ℕ} (p : TrigPoly j) : IsSymm p ↔ negHom j p = p := by
  constructor
  · intro h
    ext t
    rw [coeff_negHom, h]
  · intro h s
    rw [← coeff_negHom, h]

lemma IsSymm.mul {j : ℕ} {p q : TrigPoly j} (hp : IsSymm p) (hq : IsSymm q) :
    IsSymm (p * q) := by
  rw [isSymm_iff_negHom] at *; rw [map_mul, hp, hq]

lemma IsSymm.sub {j : ℕ} {p q : TrigPoly j} (hp : IsSymm p) (hq : IsSymm q) :
    IsSymm (p - q) := by
  rw [isSymm_iff_negHom] at *; rw [map_sub, hp, hq]

lemma isSymm_one {j : ℕ} : IsSymm (1 : TrigPoly j) := by
  rw [isSymm_iff_negHom, map_one]

/-! ### The energy `∑_s p̂(s)²` -/

/-- `∑_s p̂(s)²` (`= ∫ p²` by Parseval). -/
def sqSum {j : ℕ} (p : TrigPoly j) : ℝ := p.coeff.sum fun _ r => r ^ 2

lemma sqSum_nonneg {j : ℕ} (p : TrigPoly j) : 0 ≤ sqSum p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqSum_liftLast {j : ℕ} (σ : ℤ) (p : TrigPoly j) : sqSum (liftLast σ p) = sqSum p := by
  rw [sqSum, liftLast, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.sum_mapDomain_index_inj (snocZ_injective σ)]
  rfl

lemma sqSum_smul {j : ℕ} (c : ℝ) (p : TrigPoly j) : sqSum (c • p) = c ^ 2 * sqSum p := by
  rw [sqSum, AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ => by simp), sqSum,
    Finsupp.mul_sum]
  simp [mul_pow]

lemma sqSum_add_of_disjoint {j : ℕ} {p q : TrigPoly j}
    (h : Disjoint p.coeff.support q.coeff.support) : sqSum (p + q) = sqSum p + sqSum q := by
  rw [sqSum, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index_of_disjoint h]
  rfl

lemma sqSum_single {j : ℕ} (s : Fin j → ℤ) (c : ℝ) :
    sqSum (AddMonoidAlgebra.single s c : TrigPoly j) = c ^ 2 := by
  rw [sqSum, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

lemma sq_coeff_le_sqSum {j : ℕ} (p : TrigPoly j) (s : Fin j → ℤ) : p.coeff s ^ 2 ≤ sqSum p := by
  by_cases hs : s ∈ p.coeff.support
  · exact Finset.single_le_sum (f := fun s => p.coeff s ^ 2) (fun _ _ => sq_nonneg _) hs
  · rw [Finsupp.notMem_support_iff.mp hs, sq, zero_mul]
    exact sqSum_nonneg p

lemma sqSum_dim_zero (p : TrigPoly 0) : sqSum p = p.coeff 0 ^ 2 := by
  rw [sqSum, Finsupp.sum_of_support_subset p.coeff (s := {0})
    (fun s _ => by simp [Subsingleton.elim s 0]) _ (fun _ _ => by simp)]
  simp

lemma mem_support_liftLast {j : ℕ} {σ : ℤ} {p : TrigPoly j} {t : Fin (j + 1) → ℤ}
    (ht : t ∈ (liftLast σ p).coeff.support) : t (Fin.last j) = σ := by
  rw [Finsupp.mem_support_iff, coeff_liftLast] at ht
  by_contra h
  exact ht (by simp [h])

lemma disjoint_liftLast {j : ℕ} {σ τ : ℤ} (hστ : σ ≠ τ) (p q : TrigPoly j) (a b : ℝ) :
    Disjoint (a • liftLast σ p).coeff.support (b • liftLast τ q).coeff.support := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  have h1 := mem_support_liftLast (Finsupp.support_smul ht)
  have h2 := mem_support_liftLast (Finsupp.support_smul ht')
  exact hστ (h1.symm.trans h2)

/-- The constant coefficient of `p * p` for symmetric `p` (`∫ p² = ∑ p̂²`). -/
lemma coeff_mul_self_zero {j : ℕ} {p : TrigPoly j} (hp : IsSymm p) :
    (p * p).coeff 0 = sqSum p := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left, sqSum]
  refine Finsupp.sum_congr fun s _ => ?_
  rw [add_zero, hp, sq]

/-! ### Integrals over `𝕋^j`

As in `BourgainL1.Basic`, the torus `𝕋^j` with its Haar probability measure is represented by the
unit cube `[0,1]^j` with Lebesgue measure: `∫_{𝕋^j} f = ∫_{[0,1]^j} f` for `1`-periodic `f`. -/

/-- The unit cube `[0,1]^j`. -/
def cube (j : ℕ) : Set (Fin j → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1

lemma integral_Icc_e_int_mul (k : ℤ) :
    ∫ x in Set.Icc (0 : ℝ) 1, e (k * x) = if k = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_e_int_mul]

/-- Orthogonality of characters: `∫_{𝕋^j} e(s·y) dy = [s = 0]`. -/
lemma integral_cube_e {j : ℕ} (s : Fin j → ℤ) :
    ∫ y in cube j, e (dotZ s y) = if s = 0 then 1 else 0 := by
  rw [cube, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  have : ∀ y : Fin j → ℝ, e (dotZ s y) = ∏ i, e (s i * y i) := fun y => by rw [dotZ, e_sum]
  simp_rw [this]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun i x => e (s i * x))]
  simp_rw [integral_Icc_e_int_mul]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma integrableOn_cube_e {j : ℕ} (c : ℂ) (s : Fin j → ℤ) :
    MeasureTheory.IntegrableOn (fun y => c * e (dotZ s y)) (cube j) := by
  apply ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  apply Continuous.continuousOn
  exact continuous_const.mul (continuous_e.comp (by unfold dotZ; fun_prop))

lemma integrableOn_cube_evalTP {j : ℕ} (p : TrigPoly j) :
    MeasureTheory.IntegrableOn (fun y => evalTP y p) (cube j) := by
  simp_rw [evalTP_apply]
  exact MeasureTheory.integrable_finsetSum _ fun s _ => integrableOn_cube_e _ s

/-- `p̂(s) = ∫_{𝕋^j} p(y) e(-s·y) dy`: the coefficients of `p` are its Fourier coefficients. -/
lemma integral_cube_evalTP_mul_e {j : ℕ} (p : TrigPoly j) (s : Fin j → ℤ) :
    ∫ y in cube j, evalTP y p * e (-dotZ s y) = p.coeff s := by
  classical
  have h : ∀ y, evalTP y p * e (-dotZ s y) =
      ∑ t ∈ p.coeff.support, (p.coeff t : ℂ) * e (dotZ (t - s) y) := by
    intro y
    rw [evalTP_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [dotZ_sub_left, sub_eq_add_neg, e_add, mul_assoc]
  simp_rw [h]
  rw [MeasureTheory.integral_finsetSum _ (fun t _ => integrableOn_cube_e _ (t - s))]
  simp_rw [MeasureTheory.integral_const_mul, integral_cube_e, sub_eq_zero, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hs
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hs]
    simp

/-- `∫_{𝕋^j} p = p̂(0)`. -/
lemma integral_cube_evalTP {j : ℕ} (p : TrigPoly j) : ∫ y in cube j, evalTP y p = p.coeff 0 := by
  simpa using integral_cube_evalTP_mul_e p 0

/-- The mean `p̂(0)` of a pointwise nonnegative trigonometric polynomial is nonnegative. -/
lemma coeff_zero_nonneg_of_evalTP {j : ℕ} (p : TrigPoly j) (hp : ∀ y, 0 ≤ (evalTP y p).re) :
    0 ≤ p.coeff 0 := by
  have h := congrArg RCLike.re (integral_cube_evalTP p)
  rw [← integral_re (integrableOn_cube_evalTP p)] at h
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
  rw [← h]
  exact MeasureTheory.integral_nonneg fun y => hp y

/-! ### The Fourier coefficients of `U_j` and `F_j` -/

/-- The Fourier coefficients `Û_j` of `U_j`: `Û_0 = ρ δ_0` and
`Û_{j+1} = ι₀ Û_j + ½ ι₊ f̂_j + ½ ι₋ f̂_j` with `f_j = U_j (1 - U_j)`, where `ι_σ` maps the
frequency `s` to `(s, σ)`. -/
def Uhat (ρ : ℝ) : (j : ℕ) → TrigPoly j
  | 0 => AddMonoidAlgebra.single 0 ρ
  | j + 1 =>
      liftLast 0 (Uhat ρ j) + (1 / 2 : ℝ) • liftLast 1 (Uhat ρ j * (1 - Uhat ρ j)) +
        (1 / 2 : ℝ) • liftLast (-1) (Uhat ρ j * (1 - Uhat ρ j))

/-- The Fourier coefficients of `f_j = U_j (1 - U_j)`. -/
def fhat (ρ : ℝ) (j : ℕ) : TrigPoly j := Uhat ρ j * (1 - Uhat ρ j)

/-- The Fourier coefficients `F̂_j` of `F_j = U_j - ρ`. -/
def Fhat (ρ : ℝ) (j : ℕ) : TrigPoly j := Uhat ρ j - AddMonoidAlgebra.single 0 ρ

/-- `V_j = ∑_s F̂_j(s)²`, which is `∫_{𝕋^j} F_j²` by Parseval. -/
def V (ρ : ℝ) (j : ℕ) : ℝ := sqSum (Fhat ρ j)

lemma Uhat_zero (ρ : ℝ) : Uhat ρ 0 = AddMonoidAlgebra.single 0 ρ := rfl

lemma Uhat_succ (ρ : ℝ) (j : ℕ) : Uhat ρ (j + 1) =
    liftLast 0 (Uhat ρ j) + (1 / 2 : ℝ) • liftLast 1 (fhat ρ j) +
      (1 / 2 : ℝ) • liftLast (-1) (fhat ρ j) := rfl

/-- `Û_{j+1}(s', 0) = Û_j(s')`, `Û_{j+1}(s', ±1) = ½ f̂_j(s')`, `Û_{j+1}(s', σ) = 0` for
`|σ| ≥ 2`. -/
lemma coeff_Uhat_succ (ρ : ℝ) (j : ℕ) (t : Fin (j + 1) → ℤ) :
    (Uhat ρ (j + 1)).coeff t =
      (if t (Fin.last j) = 0 then (Uhat ρ j).coeff (Fin.init t) else 0) +
      (if t (Fin.last j) = 1 then (fhat ρ j).coeff (Fin.init t) / 2 else 0) +
      (if t (Fin.last j) = -1 then (fhat ρ j).coeff (Fin.init t) / 2 else 0) := by
  rw [Uhat_succ]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul, Finsupp.add_apply,
    Finsupp.smul_apply, coeff_liftLast, smul_eq_mul]
  split_ifs <;> ring

lemma evalTP_Uhat (ρ : ℝ) (j : ℕ) (y : Fin j → ℝ) : evalTP y (Uhat ρ j) = (U ρ j y : ℂ) := by
  induction j with
  | zero => simp [Uhat, U, evalTP, charZ, dotZ]
  | succ j ih =>
    rw [Uhat_succ, map_add, map_add, map_smul, map_smul, evalTP_liftLast, evalTP_liftLast,
      evalTP_liftLast, fhat, map_mul, map_sub, map_one, ih]
    simp only [U]
    push_cast
    rw [cos_two_pi_mul_eq_e, Complex.real_smul, Complex.real_smul]
    simp only [zero_mul, e_zero, mul_one, one_mul, neg_mul]
    push_cast
    ring

lemma evalTP_fhat (ρ : ℝ) (j : ℕ) (y : Fin j → ℝ) :
    evalTP y (fhat ρ j) = ((U ρ j y * (1 - U ρ j y) : ℝ) : ℂ) := by
  rw [fhat, map_mul, map_sub, map_one, evalTP_Uhat]
  push_cast
  ring

lemma evalTP_Fhat (ρ : ℝ) (j : ℕ) (y : Fin j → ℝ) :
    evalTP y (Fhat ρ j) = ((U ρ j y - ρ : ℝ) : ℂ) := by
  rw [Fhat, map_sub, evalTP_Uhat, evalTP, AddMonoidAlgebra.lift_single]
  simp [charZ, Complex.real_smul]

lemma coeff_Fhat (ρ : ℝ) (j : ℕ) (s : Fin j → ℤ) :
    (Fhat ρ j).coeff s = (Uhat ρ j).coeff s - if s = 0 then ρ else 0 := by
  rw [Fhat, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  simp [eq_comm]

lemma isSymm_Uhat (ρ : ℝ) (j : ℕ) : IsSymm (Uhat ρ j) := by
  induction j with
  | zero => intro s; rw [Subsingleton.elim s 0, neg_zero]
  | succ j ih =>
    have hf : IsSymm (fhat ρ j) := ih.mul (isSymm_one.sub ih)
    intro t
    rw [coeff_Uhat_succ, coeff_Uhat_succ]
    have h1 : (-t) (Fin.last j) = -(t (Fin.last j)) := rfl
    have h2 : Fin.init (-t) = -(Fin.init t) := rfl
    rw [h1, h2, ih, hf]
    have e0 : (-t (Fin.last j) = 0) ↔ (t (Fin.last j) = 0) := neg_eq_zero
    have e1 : (-t (Fin.last j) = 1) ↔ (t (Fin.last j) = -1) := neg_eq_iff_eq_neg
    have e2 : (-t (Fin.last j) = -1) ↔ (t (Fin.last j) = 1) := neg_inj
    simp only [e0, e1, e2]
    ring

lemma isSymm_fhat (ρ : ℝ) (j : ℕ) : IsSymm (fhat ρ j) :=
  (isSymm_Uhat ρ j).mul (isSymm_one.sub (isSymm_Uhat ρ j))

/-- `Û_j(s) = ∫_{𝕋^j} U_j(y) e(-s·y) dy`: `Uhat ρ j` are the Fourier coefficients of `U_j`. -/
theorem coeff_Uhat_eq_integral (ρ : ℝ) (j : ℕ) (s : Fin j → ℤ) :
    ((Uhat ρ j).coeff s : ℂ) = ∫ y in cube j, (U ρ j y : ℂ) * e (-dotZ s y) := by
  rw [← integral_cube_evalTP_mul_e]
  simp_rw [evalTP_Uhat]

/-- `F̂_j(s) = ∫_{𝕋^j} F_j(y) e(-s·y) dy`: `Fhat ρ j` are the Fourier coefficients of
`F_j = U_j - ρ`. -/
theorem coeff_Fhat_eq_integral (ρ : ℝ) (j : ℕ) (s : Fin j → ℤ) :
    ((Fhat ρ j).coeff s : ℂ) = ∫ y in cube j, ((U ρ j y - ρ : ℝ) : ℂ) * e (-dotZ s y) := by
  rw [← integral_cube_evalTP_mul_e]
  simp_rw [evalTP_Fhat]

/-! ### Lemma 4.1 (a): `U_j` is a real trigonometric polynomial with values in `[0, 1]` -/

/-- **Lemma 4.1(a)**: `U_j(y) = ∑_s Û_j(s) e(s·y)`, a trigonometric polynomial with real
coefficients `Û_j : ℤ^j →₀ ℝ`, which are symmetric (`isSymm_Uhat`), so `U_j` is real. -/
theorem U_eq_sum (ρ : ℝ) (j : ℕ) (y : Fin j → ℝ) :
    (U ρ j y : ℂ) = ∑ s ∈ (Uhat ρ j).coeff.support, ((Uhat ρ j).coeff s : ℂ) * e (dotZ s y) := by
  rw [← evalTP_Uhat, evalTP_apply]

/-- **Lemma 4.1(a)**: `F_j(y) = U_j(y) - ρ = ∑_s F̂_j(s) e(s·y)`. -/
theorem F_eq_sum (ρ : ℝ) (j : ℕ) (y : Fin j → ℝ) :
    ((U ρ j y - ρ : ℝ) : ℂ) =
      ∑ s ∈ (Fhat ρ j).coeff.support, ((Fhat ρ j).coeff s : ℂ) * e (dotZ s y) := by
  rw [← evalTP_Fhat, evalTP_apply]

/-- **Lemma 4.1(a)**: `0 ≤ U_j ≤ 1`. -/
theorem U_mem_Icc {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (j : ℕ) (y : Fin j → ℝ) :
    0 ≤ U ρ j y ∧ U ρ j y ≤ 1 := by
  induction j with
  | zero => exact ⟨hρ0, hρ1⟩
  | succ j ih =>
    obtain ⟨h0, h1⟩ := ih (Fin.init y)
    have hc1 := Real.neg_one_le_cos (2 * π * y (Fin.last j))
    have hc2 := Real.cos_le_one (2 * π * y (Fin.last j))
    simp only [U]
    set u := U ρ j (Fin.init y)
    set c := Real.cos (2 * π * y (Fin.last j))
    have hf : 0 ≤ u * (1 - u) := mul_nonneg h0 (by linarith)
    have k1 := mul_le_mul_of_nonneg_left hc1 hf
    have k2 := mul_le_mul_of_nonneg_left hc2 hf
    constructor <;> nlinarith

/-- **Lemma 4.1(a)**: `-ρ ≤ F_j ≤ 1 - ρ`. -/
theorem F_mem_Icc {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (j : ℕ) (y : Fin j → ℝ) :
    -ρ ≤ U ρ j y - ρ ∧ U ρ j y - ρ ≤ 1 - ρ := by
  obtain ⟨h0, h1⟩ := U_mem_Icc hρ0 hρ1 j y
  constructor <;> linarith

/-! ### Lemma 4.1 (b): `∫ F_j = 0` -/

@[simp] lemma init_zero_int {j : ℕ} : Fin.init (0 : Fin (j + 1) → ℤ) = 0 := rfl

/-- **Lemma 4.1(b)**: `∫ U_j = Û_j(0) = ρ`. -/
theorem coeff_Uhat_zero (ρ : ℝ) (j : ℕ) : (Uhat ρ j).coeff 0 = ρ := by
  induction j with
  | zero => simp [Uhat_zero]
  | succ j ih => rw [coeff_Uhat_succ]; simp [ih]

/-- **Lemma 4.1(b)**: `∫ F_j = F̂_j(0) = 0`. -/
theorem coeff_Fhat_zero (ρ : ℝ) (j : ℕ) : (Fhat ρ j).coeff 0 = 0 := by
  rw [coeff_Fhat, coeff_Uhat_zero, ite_eq_left rfl, sub_self]

/-- **Lemma 4.1(b)**: `∫_{𝕋^j} U_j = ρ`. -/
theorem integral_U (ρ : ℝ) (j : ℕ) : ∫ y in cube j, U ρ j y = ρ := by
  have h := integral_cube_evalTP (Uhat ρ j)
  simp_rw [evalTP_Uhat, coeff_Uhat_zero] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- **Lemma 4.1(b)**: `∫_{𝕋^j} F_j = 0`. -/
theorem integral_F (ρ : ℝ) (j : ℕ) : ∫ y in cube j, (U ρ j y - ρ) = 0 := by
  have h := integral_cube_evalTP (Fhat ρ j)
  simp_rw [evalTP_Fhat, coeff_Fhat_zero] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

lemma isSymm_Fhat (ρ : ℝ) (j : ℕ) : IsSymm (Fhat ρ j) := by
  intro s
  rw [coeff_Fhat, coeff_Fhat, isSymm_Uhat]
  simp only [neg_eq_zero]

/-! ### Lemma 4.1 (c): the energies `V_j` -/

/-- `∫ U_j² = ρ² + V_j`. -/
lemma sqSum_Uhat_eq (ρ : ℝ) (j : ℕ) : sqSum (Uhat ρ j) = ρ ^ 2 + V ρ j := by
  have h : Uhat ρ j = Fhat ρ j + AddMonoidAlgebra.single 0 ρ := by rw [Fhat, sub_add_cancel]
  have hdisj : Disjoint (Fhat ρ j).coeff.support
      (AddMonoidAlgebra.single 0 ρ : TrigPoly j).coeff.support := by
    rw [AddMonoidAlgebra.coeff_single]
    refine Finset.disjoint_of_subset_right Finsupp.support_single_subset ?_
    rw [Finset.disjoint_singleton_right, Finsupp.mem_support_iff, not_not]
    exact coeff_Fhat_zero ρ j
  rw [h, sqSum_add_of_disjoint hdisj, sqSum_single, V]
  ring

/-- `∫ U_{j+1}² = ∫ U_j² + ½ ∫ f_j²`: the three pieces of `Û_{j+1}` have disjoint supports
(last coordinate `0`, `1`, `-1`). -/
lemma sqSum_Uhat_succ (ρ : ℝ) (j : ℕ) :
    sqSum (Uhat ρ (j + 1)) = sqSum (Uhat ρ j) + sqSum (fhat ρ j) / 2 := by
  rw [Uhat_succ, sqSum_add_of_disjoint, sqSum_add_of_disjoint, sqSum_liftLast, sqSum_smul,
    sqSum_smul, sqSum_liftLast, sqSum_liftLast]
  · ring
  · simpa using disjoint_liftLast (by decide : (0 : ℤ) ≠ 1) (Uhat ρ j) (fhat ρ j) 1 (1 / 2)
  · rw [AddMonoidAlgebra.coeff_add]
    refine Finset.disjoint_of_subset_left Finsupp.support_add ?_
    rw [Finset.disjoint_union_left]
    constructor
    · simpa using disjoint_liftLast (by decide : (0 : ℤ) ≠ -1) (Uhat ρ j) (fhat ρ j) 1 (1 / 2)
    · exact disjoint_liftLast (by decide : (1 : ℤ) ≠ -1) _ _ _ _

lemma V_zero (ρ : ℝ) : V ρ 0 = 0 := by
  simp [V, Fhat, Uhat_zero, sqSum]

/-- `V_{j+1} = V_j + ½ ∫ U_j² (1 - U_j)²`. -/
lemma V_succ (ρ : ℝ) (j : ℕ) : V ρ (j + 1) = V ρ j + sqSum (fhat ρ j) / 2 := by
  have h1 := sqSum_Uhat_succ ρ j
  rw [sqSum_Uhat_eq, sqSum_Uhat_eq] at h1
  linarith

/-- Parseval: `V_j = ∫_{𝕋^j} F_j²`. -/
theorem V_eq_integral (ρ : ℝ) (j : ℕ) : V ρ j = ∫ y in cube j, (U ρ j y - ρ) ^ 2 := by
  have h := integral_cube_evalTP (Fhat ρ j * Fhat ρ j)
  rw [coeff_mul_self_zero (isSymm_Fhat ρ j)] at h
  have : ∀ y, evalTP y (Fhat ρ j * Fhat ρ j) = (((U ρ j y - ρ) ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [map_mul, evalTP_Fhat]
    push_cast
    ring
  simp_rw [this] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h.symm

/-- `∫ U_j (1 - U_j) = ρ - ∫ U_j²`. -/
lemma coeff_fhat_zero (ρ : ℝ) (j : ℕ) : (fhat ρ j).coeff 0 = ρ - sqSum (Uhat ρ j) := by
  rw [fhat, mul_sub, mul_one, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    coeff_mul_self_zero (isSymm_Uhat ρ j), coeff_Uhat_zero]

/-- `∫ U_j (1 - U_j) = ρ(1-ρ) - V_j`. -/
lemma coeff_fhat_zero_eq (ρ : ℝ) (j : ℕ) : (fhat ρ j).coeff 0 = ρ * (1 - ρ) - V ρ j := by
  rw [coeff_fhat_zero, sqSum_Uhat_eq]
  ring

/-- `∫ U_j (1 - U_j) ≥ 0`, as `0 ≤ U_j ≤ 1`. -/
lemma coeff_fhat_zero_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (j : ℕ) :
    0 ≤ (fhat ρ j).coeff 0 := by
  apply coeff_zero_nonneg_of_evalTP
  intro y
  rw [evalTP_fhat, Complex.ofReal_re]
  obtain ⟨h0, h1⟩ := U_mem_Icc hρ0 hρ1 j y
  exact mul_nonneg h0 (by linarith)

/-- **Lemma 4.1(c)**: `V_j` is nondecreasing in `j`. -/
theorem V_monotone (ρ : ℝ) : Monotone (V ρ) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [V_succ]
  linarith [sqSum_nonneg (fhat ρ j)]

/-- **Lemma 4.1(c)**: `V_j ≤ ρ(1-ρ)`. -/
theorem V_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (j : ℕ) : V ρ j ≤ ρ * (1 - ρ) := by
  have := coeff_fhat_zero_nonneg hρ0 hρ1 j
  rw [coeff_fhat_zero_eq] at this
  linarith

/-- `e_{j+1} ≤ e_j - e_j²/2` for `e_j = ρ(1-ρ) - V_j` (Cauchy–Schwarz:
`∫ f_j² ≥ (∫ f_j)² = e_j²`). -/
lemma gap_succ_le (ρ : ℝ) (j : ℕ) :
    ρ * (1 - ρ) - V ρ (j + 1) ≤ (ρ * (1 - ρ) - V ρ j) - (ρ * (1 - ρ) - V ρ j) ^ 2 / 2 := by
  rw [V_succ]
  have := sq_coeff_le_sqSum (fhat ρ j) 0
  rw [coeff_fhat_zero_eq] at this
  linarith

/-- **Lemma 4.1(c)**: `ρ(1-ρ) - V_j ≤ (1/(ρ(1-ρ)) + j/2)⁻¹`. -/
theorem gap_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (j : ℕ) :
    ρ * (1 - ρ) - V ρ j ≤ (1 / (ρ * (1 - ρ)) + j / 2)⁻¹ := by
  have hq : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
  have hq1 : ρ * (1 - ρ) ≤ 1 / 4 := by nlinarith [sq_nonneg (ρ - 1 / 2)]
  have ha : 4 ≤ 1 / (ρ * (1 - ρ)) := by rw [le_div_iff₀ hq]; linarith
  induction j with
  | zero => simp [V_zero]
  | succ j ih =>
    set x := ρ * (1 - ρ) - V ρ j
    set A := 1 / (ρ * (1 - ρ)) + (j : ℝ) / 2
    have hx0 : 0 ≤ x := by have := V_le hρ0.le hρ1.le j; simp only [x]; linarith
    have hstep := gap_succ_le ρ j
    have hA : 1 ≤ A := by
      have : (0 : ℝ) ≤ (j : ℝ) / 2 := by positivity
      simp only [A]; linarith
    have hxA : x * A ≤ 1 := by
      rw [← one_div, le_div_iff₀ (by linarith)] at ih
      exact ih
    have hx1 : x ≤ 1 := by nlinarith
    have hA' : 1 / (ρ * (1 - ρ)) + ((j + 1 : ℕ) : ℝ) / 2 = A + 1 / 2 := by
      simp only [A]; push_cast; ring
    rw [hA', ← one_div, le_div_iff₀ (by linarith)]
    have k1 := mul_le_mul_of_nonneg_right hstep (show (0 : ℝ) ≤ A + 1 / 2 by linarith)
    have k2 := mul_nonneg (sub_nonneg.mpr hxA) (show (0 : ℝ) ≤ 1 - x / 2 by linarith)
    nlinarith [sq_nonneg x]

/-! ### Lemma 4.1 (d): the last nonzero coordinate of a frequency is `±1` -/

lemma eq_zero_iff_init_last {j : ℕ} (t : Fin (j + 1) → ℤ) :
    t = 0 ↔ Fin.init t = 0 ∧ t (Fin.last j) = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext i
    induction i using Fin.lastCases with
    | last => exact h2
    | cast i => exact congrFun h1 i

lemma coeff_Fhat_succ (ρ : ℝ) (j : ℕ) (t : Fin (j + 1) → ℤ) :
    (Fhat ρ (j + 1)).coeff t =
      (if t (Fin.last j) = 0 then (Fhat ρ j).coeff (Fin.init t) else 0) +
      (if t (Fin.last j) = 1 then (fhat ρ j).coeff (Fin.init t) / 2 else 0) +
      (if t (Fin.last j) = -1 then (fhat ρ j).coeff (Fin.init t) / 2 else 0) := by
  rw [coeff_Fhat, coeff_Uhat_succ, coeff_Fhat]
  by_cases h : t (Fin.last j) = 0
  · simp [h, eq_zero_iff_init_last t]
  · have ht : t ≠ 0 := fun ht => h (by rw [ht]; rfl)
    simp [h, ht]

/-- **Lemma 4.1(d)**: every `s ∈ ℤ^j` with `F̂_j(s) ≠ 0` is nonzero, and its last nonzero
coordinate `s_i` equals `1` or `-1`. (For `j = 0` the hypothesis never holds, as `F_0 = 0`.) -/
theorem Fhat_lastNonzero (ρ : ℝ) (j : ℕ) (s : Fin j → ℤ) (hs : (Fhat ρ j).coeff s ≠ 0) :
    s ≠ 0 ∧ ∃ i : Fin j, (s i = 1 ∨ s i = -1) ∧ ∀ k, i < k → s k = 0 := by
  induction j with
  | zero => exact absurd (by rw [Subsingleton.elim s 0]; exact coeff_Fhat_zero ρ 0) hs
  | succ j ih =>
    rw [coeff_Fhat_succ] at hs
    by_cases h0 : s (Fin.last j) = 0
    · simp only [h0, ite_true, zero_ne_one, ite_false, add_zero, zero_eq_neg, one_ne_zero] at hs
      obtain ⟨hne, i, hi, hz⟩ := ih (Fin.init s) hs
      refine ⟨fun h => hne (by rw [h]; rfl), i.castSucc, hi, fun k hk => ?_⟩
      induction k using Fin.lastCases with
      | last => exact h0
      | cast k => exact hz k (Fin.castSucc_lt_castSucc_iff.mp hk)
    · by_cases h1 : s (Fin.last j) = 1 ∨ s (Fin.last j) = -1
      · refine ⟨fun h => h0 (by rw [h]; rfl), Fin.last j, h1,
          fun k hk => absurd hk (not_lt.mpr (Fin.le_last k))⟩
      · push Not at h1
        simp [h0, h1.1, h1.2] at hs

/-! ### Lemma 4.1 (e): the Fourier support of `F_j` -/

/-- **Lemma 4.1(e)**: parallel frequencies in the Fourier support of `F_j` are equal or
opposite. -/
theorem Fhat_parallel (ρ : ℝ) (j : ℕ) {s s' : Fin j → ℤ} (hs : (Fhat ρ j).coeff s ≠ 0)
    (hs' : (Fhat ρ j).coeff s' ≠ 0) (h : AMM.Parallel s s') : s = s' ∨ s = -s' := by
  obtain ⟨-, i, hi, hzi⟩ := Fhat_lastNonzero ρ j s hs
  obtain ⟨-, i', hi', hzi'⟩ := Fhat_lastNonzero ρ j s' hs'
  obtain ⟨t, ht⟩ := h
  have hii : i = i' := by
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · exfalso
      have h1 := ht i'
      rw [hzi i' hlt] at h1
      have ht0 : t = 0 := by
        rcases hi' with h | h <;> rw [h] at h1 <;> push_cast at h1 <;> linarith
      have h2 := ht i
      rw [ht0, zero_mul] at h2
      rcases hi with h | h <;> rw [h] at h2 <;> norm_num at h2
    · exact heq
    · exfalso
      have h2 := ht i
      rw [hzi' i hgt] at h2
      rcases hi with h | h <;> rw [h] at h2 <;> norm_num at h2
  subst hii
  have h1 := ht i
  have key : t = 1 ∨ t = -1 := by
    rcases hi with h | h <;> rcases hi' with h' | h' <;> rw [h, h'] at h1 <;> push_cast at h1
    · left; linarith
    · right; linarith
    · right; linarith
    · left; linarith
  rcases key with rfl | rfl
  · left
    funext k
    have := ht k
    rw [one_mul] at this
    exact_mod_cast this
  · right
    funext k
    have := ht k
    rw [Pi.neg_apply]
    exact_mod_cast (by linarith : (s k : ℝ) = -(s' k : ℝ))

/-- The standard basis vector `e_{k+1}` of `ℤ^j` (zero if `k ≥ j`). -/
def bvec (j k : ℕ) : Fin j → ℤ := fun i => if (i : ℕ) = k then 1 else 0

lemma init_bvec (j k : ℕ) : Fin.init (bvec (j + 1) k) = bvec j k := rfl

lemma bvec_last (j k : ℕ) : bvec (j + 1) k (Fin.last j) = if j = k then 1 else 0 := by
  simp [bvec]

lemma bvec_ne_zero {j k : ℕ} (hk : k < j) : bvec j k ≠ 0 := by
  intro h
  have := congrFun h ⟨k, hk⟩
  simp [bvec] at this

lemma not_parallel_bvec (j : ℕ) (hj : 2 ≤ j) : ¬ AMM.Parallel (bvec j 0) (bvec j 1) := by
  rintro ⟨t, ht⟩
  have := ht ⟨0, by omega⟩
  simp [bvec] at this

/-- `V_1 = ρ²(1-ρ)²/2`. -/
lemma V_one (ρ : ℝ) : V ρ 1 = (ρ * (1 - ρ)) ^ 2 / 2 := by
  rw [V_succ, V_zero, sqSum_dim_zero, coeff_fhat_zero_eq, V_zero]
  ring

/-- `Û_j(e_1) = F̂_1(1) = ρ(1-ρ)/2` for `j ≥ 1`. -/
lemma coeff_Uhat_bvec0 (ρ : ℝ) (j : ℕ) :
    (Uhat ρ (j + 1)).coeff (bvec (j + 1) 0) = ρ * (1 - ρ) / 2 := by
  induction j with
  | zero =>
    rw [coeff_Uhat_succ, bvec_last, Subsingleton.elim (Fin.init (bvec (0 + 1) 0)) 0,
      coeff_fhat_zero_eq, V_zero]
    simp
  | succ j ih =>
    rw [coeff_Uhat_succ, bvec_last, init_bvec]
    simp [ih]

/-- `Û_j(e_2) = F̂_2(0, 1) = ½ ∫ U_1 (1 - U_1) = ½(ρ(1-ρ) - V_1)` for `j ≥ 2`. -/
lemma coeff_Uhat_bvec1 (ρ : ℝ) (j : ℕ) :
    (Uhat ρ (j + 2)).coeff (bvec (j + 2) 1) = (ρ * (1 - ρ) - V ρ 1) / 2 := by
  induction j with
  | zero =>
    have hb : Fin.init (bvec (0 + 2) 1) = 0 := by
      funext i
      simp [bvec, Fin.init]
    rw [coeff_Uhat_succ, bvec_last, hb, coeff_fhat_zero_eq]
    simp
  | succ j ih =>
    rw [coeff_Uhat_succ, bvec_last, init_bvec]
    simp [ih]

/-- `F̂_j(e_1) = ρ(1-ρ)/2 > 0` for `j ≥ 1`. -/
lemma coeff_Fhat_bvec0_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {j : ℕ} (hj : 1 ≤ j) :
    0 < (Fhat ρ j).coeff (bvec j 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [coeff_Fhat, ite_eq_right (bvec_ne_zero (by omega)), sub_zero, coeff_Uhat_bvec0]
  have hq : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
  positivity

/-- `F̂_j(e_2) = ½(ρ(1-ρ) - V_1) > 0` for `j ≥ 2`, as `V_1 = ρ²(1-ρ)²/2 < ρ(1-ρ)`. -/
lemma coeff_Fhat_bvec1_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {j : ℕ} (hj : 2 ≤ j) :
    0 < (Fhat ρ j).coeff (bvec j 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  rw [coeff_Fhat, ite_eq_right (bvec_ne_zero (by omega)), sub_zero, coeff_Uhat_bvec1, V_one]
  have hq : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
  have hq1 : ρ * (1 - ρ) ≤ 1 / 4 := by nlinarith [sq_nonneg (ρ - 1 / 2)]
  have : 0 < ρ * (1 - ρ) - (ρ * (1 - ρ)) ^ 2 / 2 := by nlinarith
  positivity

/-- **Lemma 4.1(e)**: for `j ≥ 2` the Fourier support of `F_j` contains the two nonparallel
frequencies `e_1` and `e_2`. -/
theorem Fhat_two_directions {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (j : ℕ) (hj : 2 ≤ j) :
    ∃ s s' : Fin j → ℤ, (Fhat ρ j).coeff s ≠ 0 ∧ (Fhat ρ j).coeff s' ≠ 0 ∧
      ¬ AMM.Parallel s s' :=
  ⟨bvec j 0, bvec j 1, (coeff_Fhat_bvec0_pos hρ0 hρ1 (by omega)).ne',
    (coeff_Fhat_bvec1_pos hρ0 hρ1 hj).ne', not_parallel_bvec j hj⟩

/-- The last nonzero coordinate of `s` is `1`. -/
def LastOne {j : ℕ} (s : Fin j → ℤ) : Prop := ∃ i : Fin j, s i = 1 ∧ ∀ k, i < k → s k = 0

lemma not_lastOne_neg {j : ℕ} {s : Fin j → ℤ} (hs : LastOne s) : ¬ LastOne (-s) := by
  rintro ⟨i', hi', hz'⟩
  obtain ⟨i, hi, hz⟩ := hs
  rcases lt_trichotomy i i' with h | h | h
  · simp [hz i' h] at hi'
  · subst h
    simp [hi] at hi'
  · have := hz' i h
    simp [hi] at this

lemma lastOne_bvec {j k : ℕ} (hk : k < j) : LastOne (bvec j k) := by
  refine ⟨⟨k, hk⟩, by simp [bvec], fun i hi => ?_⟩
  have : (i : ℕ) ≠ k := by
    have := Fin.lt_def.mp hi
    simp only at this
    omega
  simp [bvec, this]

/-- **Lemma 4.1(e)**, as stated in the paper: for `j ≥ 2` the Fourier support of `F_j` is
`{±s_1, …, ±s_D}` for some `D ≥ 2` and pairwise nonparallel `s_1, …, s_D ∈ ℤ^j ∖ {0}`
(take for `s_i` the frequencies in the support whose last nonzero coordinate is `1`). -/
theorem Fhat_support_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (j : ℕ) (hj : 2 ≤ j) :
    ∃ (D : ℕ) (σ : Fin D → (Fin j → ℤ)), 2 ≤ D ∧ (∀ i, σ i ≠ 0) ∧
      (∀ i i', i ≠ i' → ¬ AMM.Parallel (σ i) (σ i')) ∧
      ∀ s, (Fhat ρ j).coeff s ≠ 0 ↔ ∃ i, s = σ i ∨ s = -σ i := by
  classical
  set P := (Fhat ρ j).coeff.support.filter LastOne with hP
  have hPsupp : ∀ s ∈ P, (Fhat ρ j).coeff s ≠ 0 := fun s hs =>
    Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hs).1
  have hPlast : ∀ s ∈ P, LastOne s := fun s hs => (Finset.mem_filter.mp hs).2
  have hmemP : ∀ s, (Fhat ρ j).coeff s ≠ 0 → LastOne s → s ∈ P := fun s h1 h2 =>
    Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h1, h2⟩
  refine ⟨P.card, fun i => (P.equivFin.symm i).1, ?_, ?_, ?_, ?_⟩
  · have h0 : bvec j 0 ∈ P :=
      hmemP _ (coeff_Fhat_bvec0_pos hρ0 hρ1 (by omega)).ne' (lastOne_bvec (by omega))
    have h1 : bvec j 1 ∈ P :=
      hmemP _ (coeff_Fhat_bvec1_pos hρ0 hρ1 hj).ne' (lastOne_bvec (by omega))
    have hne : bvec j 0 ≠ bvec j 1 := fun h => by
      have := congrFun h ⟨0, by omega⟩
      simp [bvec] at this
    exact Finset.one_lt_card.mpr ⟨_, h0, _, h1, hne⟩
  · intro i h
    have h' : ((P.equivFin.symm i : P) : Fin j → ℤ) = 0 := h
    have := hPsupp _ (P.equivFin.symm i).2
    rw [h', coeff_Fhat_zero] at this
    exact this rfl
  · intro i i' hii' hpar
    have hs := (P.equivFin.symm i).2
    have hs' := (P.equivFin.symm i').2
    rcases Fhat_parallel ρ j (hPsupp _ hs) (hPsupp _ hs') hpar with h | h
    · exact hii' (P.equivFin.symm.injective (Subtype.ext h))
    · have := hPlast _ hs
      rw [h] at this
      exact not_lastOne_neg (hPlast _ hs') this
  · intro s
    constructor
    · intro hs
      obtain ⟨-, i, hi, hz⟩ := Fhat_lastNonzero ρ j s hs
      rcases hi with hi | hi
      · have hsP : s ∈ P := hmemP s hs ⟨i, hi, hz⟩
        exact ⟨P.equivFin ⟨s, hsP⟩, Or.inl (by simp)⟩
      · have hnsP : -s ∈ P := hmemP (-s) (by rwa [isSymm_Fhat])
          ⟨i, by simp [hi], fun k hk => by simp [hz k hk]⟩
        exact ⟨P.equivFin ⟨-s, hnsP⟩, Or.inr (by simp)⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact hPsupp _ (P.equivFin.symm i).2
      · rw [isSymm_Fhat]
        exact hPsupp _ (P.equivFin.symm i).2

/-! ### Lemma 4.1, all items -/

/-- **Lemma 4.1 (`lem:model`).** Let `ρ ∈ (0,1)`. Write `Û_j = (Uhat ρ j).coeff` and
`F̂_j = (Fhat ρ j).coeff` for the Fourier coefficients of `U_j` and `F_j = U_j - ρ`, and
`V_j = V ρ j = ∫_{𝕋^j} F_j²`, where `∫_{𝕋^j}` is the integral over `cube j = [0,1]^j`. Then
(a) `U_j = ∑_s Û_j(s) e(s·y)` is a real trigonometric polynomial with `0 ≤ U_j ≤ 1`;
(b) `∫_{𝕋^j} F_j = 0`;
(c) `V_j` is nondecreasing, `V_j ≤ ρ(1-ρ)` and `ρ(1-ρ) - V_j ≤ (1/(ρ(1-ρ)) + j/2)⁻¹`;
(d) if `j ≥ 1`, every `s` with `F̂_j(s) ≠ 0` is nonzero, with last nonzero coordinate `±1`;
(e) if `j ≥ 2`, the Fourier support of `F_j` is `{±s_1,…,±s_D}` for some `D ≥ 2` and pairwise
nonparallel `s_1,…,s_D ∈ ℤ^j ∖ {0}`.
The first two conjuncts identify `F̂_j(s) = ∫ F_j e(-s·y)` and `V_j = ∫ F_j²`. -/
theorem lemma_model {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ (j : ℕ) (s : Fin j → ℤ),
      ((Fhat ρ j).coeff s : ℂ) = ∫ y in cube j, ((U ρ j y - ρ : ℝ) : ℂ) * e (-dotZ s y)) ∧
    (∀ j : ℕ, V ρ j = ∫ y in cube j, (U ρ j y - ρ) ^ 2) ∧
    (∀ (j : ℕ) (y : Fin j → ℝ),
      (U ρ j y : ℂ) = ∑ s ∈ (Uhat ρ j).coeff.support, ((Uhat ρ j).coeff s : ℂ) * e (dotZ s y) ∧
      0 ≤ U ρ j y ∧ U ρ j y ≤ 1) ∧
    (∀ j : ℕ, ∫ y in cube j, (U ρ j y - ρ) = 0) ∧
    (Monotone (V ρ) ∧ ∀ j : ℕ, V ρ j ≤ ρ * (1 - ρ) ∧
      ρ * (1 - ρ) - V ρ j ≤ (1 / (ρ * (1 - ρ)) + j / 2)⁻¹) ∧
    (∀ j : ℕ, 1 ≤ j → ∀ s : Fin j → ℤ, (Fhat ρ j).coeff s ≠ 0 →
      s ≠ 0 ∧ ∃ i : Fin j, (s i = 1 ∨ s i = -1) ∧ ∀ k, i < k → s k = 0) ∧
    (∀ j : ℕ, 2 ≤ j → ∃ (D : ℕ) (σ : Fin D → (Fin j → ℤ)), 2 ≤ D ∧ (∀ i, σ i ≠ 0) ∧
      (∀ i i', i ≠ i' → ¬ AMM.Parallel (σ i) (σ i')) ∧
      ∀ s, (Fhat ρ j).coeff s ≠ 0 ↔ ∃ i, s = σ i ∨ s = -σ i) :=
  ⟨coeff_Fhat_eq_integral ρ, V_eq_integral ρ,
    fun j y => ⟨U_eq_sum ρ j y, U_mem_Icc hρ0.le hρ1.le j y⟩,
    integral_F ρ,
    ⟨V_monotone ρ, fun j => ⟨V_le hρ0.le hρ1.le j, gap_le hρ0 hρ1 j⟩⟩,
    fun j _ s hs => Fhat_lastNonzero ρ j s hs,
    fun j hj => Fhat_support_eq hρ0 hρ1 j hj⟩

/-- The last assertion of Lemma 4.1: for `ρ = ½`, `p_j = 2U_j - 1` satisfies `p_0 = 0` and
`p_j = p_{j-1} + ½(1 - p_{j-1}²) cos(2πy_j)`, the model iteration of AMM. -/
theorem U_half_iteration :
    (∀ y : Fin 0 → ℝ, 2 * U (1 / 2) 0 y - 1 = 0) ∧
    ∀ (j : ℕ) (y : Fin (j + 1) → ℝ), 2 * U (1 / 2) (j + 1) y - 1 =
      (2 * U (1 / 2) j (Fin.init y) - 1) +
        1 / 2 * (1 - (2 * U (1 / 2) j (Fin.init y) - 1) ^ 2) * Real.cos (2 * π * y (Fin.last j)) :=
  ⟨fun y => by simp only [U]; norm_num, fun j y => by simp only [U]; ring⟩

end Model

/-- The output of Lemma 4.1 used in Section 5 (Step 0 of the proof of Proposition 5.1):
for every `δ > 0` there is `d` such that `q = F_d = ∑_{s ∈ 𝒮} c_s e(s·y)` has
energy `M = ∑ c_s² ∈ [(1-δ)ρ(1-ρ), ρ(1-ρ)]`, real symmetric nonzero coefficients, a Fourier
support `𝒮 ∌ 0` that is symmetric, in which parallel frequencies are equal or opposite, containing
two nonparallel frequencies, and values in `[-ρ, 1-ρ]`. -/
theorem exists_model {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : ℕ) (𝒮 : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ),
      (1 - δ) * (ρ * (1 - ρ)) ≤ ∑ s ∈ 𝒮, c s ^ 2 ∧ ∑ s ∈ 𝒮, c s ^ 2 ≤ ρ * (1 - ρ) ∧
      (∀ s ∈ 𝒮, c s ≠ 0) ∧ (∀ s ∈ 𝒮, -s ∈ 𝒮 ∧ c (-s) = c s) ∧ (0 : Fin d → ℤ) ∉ 𝒮 ∧
      (∀ s ∈ 𝒮, ∀ s' ∈ 𝒮, AMM.Parallel s s' → s = s' ∨ s = -s') ∧
      (∃ s ∈ 𝒮, ∃ s' ∈ 𝒮, ¬ AMM.Parallel s s') ∧
      ∀ y : Fin d → ℝ, ∃ x : ℝ, ∑ s ∈ 𝒮, (c s : ℂ) * e (dotZ s y) = x ∧ -ρ ≤ x ∧ x ≤ 1 - ρ := by
  classical
  -- Step 0 of Proposition 5.1: by Lemma 4.1(c) choose `d ≥ 2` with `V_d ≥ (1-δ)ρ(1-ρ)`, and take
  -- `q = F_d`, `𝒮` its Fourier support and `c = F̂_d`.
  have hq : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / (δ * (ρ * (1 - ρ))))
  have hVd : (1 - δ) * (ρ * (1 - ρ)) ≤ Model.V ρ (n + 2) := by
    have h1 := Model.gap_le hρ0 hρ1 (n + 2)
    have hδq : 0 < δ * (ρ * (1 - ρ)) := mul_pos hδ hq
    have h2 : (1 / (ρ * (1 - ρ)) + ((n + 2 : ℕ) : ℝ) / 2)⁻¹ ≤ δ * (ρ * (1 - ρ)) := by
      have hn' : 2 ≤ (n : ℝ) * (δ * (ρ * (1 - ρ))) := (div_le_iff₀ hδq).mp hn
      have hpos : 0 < 1 / (ρ * (1 - ρ)) + ((n + 2 : ℕ) : ℝ) / 2 := by positivity
      rw [← one_div, div_le_iff₀ hpos]
      have : 0 < 1 / (ρ * (1 - ρ)) := by positivity
      push_cast
      nlinarith
    linarith
  refine ⟨n + 2, (Model.Fhat ρ (n + 2)).coeff.support, (Model.Fhat ρ (n + 2)).coeff,
    hVd, Model.V_le hρ0.le hρ1.le (n + 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact Finsupp.mem_support_iff.mp hs
  · intro s hs
    have := Model.isSymm_Fhat ρ (n + 2) s
    refine ⟨?_, this⟩
    rw [Finsupp.mem_support_iff] at hs ⊢
    rwa [this]
  · rw [Finsupp.mem_support_iff, not_not]
    exact Model.coeff_Fhat_zero ρ (n + 2)
  · intro s hs s' hs' h
    exact Model.Fhat_parallel ρ (n + 2) (Finsupp.mem_support_iff.mp hs)
      (Finsupp.mem_support_iff.mp hs') h
  · obtain ⟨s, s', hs, hs', hns⟩ := Model.Fhat_two_directions hρ0 hρ1 (n + 2) (by omega)
    exact ⟨s, Finsupp.mem_support_iff.mpr hs, s', Finsupp.mem_support_iff.mpr hs', hns⟩
  · intro y
    obtain ⟨h0, h1⟩ := Model.F_mem_Icc hρ0.le hρ1.le (n + 2) y
    exact ⟨U ρ (n + 2) y - ρ, (Model.F_eq_sum ρ (n + 2) y).symm, h0, h1⟩

end BourgainL1
