import BourgainL1.AuxPoly
import BourgainL1.Packing

/-!
# Section 6: sampling (Proposition 6.1)

Given the auxiliary polynomial `F` of Proposition 5.1, we fix the packing `θ_h` (Lemma 3.2, in the
form `packing_symm`) and cutoffs `χ_h` (`exists_bump`), bundled in `SampData F`, and put
`X_{N,k} = ∑_h χ_h(k/N) F(kθ_h + (N/2)(k/N - x_h)² v)` with `x_h = (h + 1/2)/H` (`h` is 0-based).
-/

open Complex Real Finset Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace BourgainL1

section SamplingAux

/-! ### Elementary helpers -/

lemma samp_eq_zero_or_single {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j) :
    (∀ i ∈ s, f i = 0) ∨ ∃ i ∈ s, ∀ j ∈ s, j ≠ i → f j = 0 := by
  by_cases h : ∃ i ∈ s, f i ≠ 0
  · obtain ⟨i, hi, hfi⟩ := h
    refine Or.inr ⟨i, hi, fun j hj hji => ?_⟩
    by_contra hfj
    exact hji (huniq j hj i hi hfj hfi)
  · push Not at h
    exact Or.inl h

lemma samp_norm_sum_le {α : Type*} (s : Finset α) (f : α → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j) (hle : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  rcases samp_eq_zero_or_single s f huniq with h0 | ⟨i, hi, hzero⟩
  · rw [Finset.sum_eq_zero h0, norm_zero]; exact hB
  · rw [Finset.sum_eq_single_of_mem i hi hzero]; exact hle i hi

lemma samp_sq_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  rcases samp_eq_zero_or_single s f huniq with h0 | ⟨i, hi, hzero⟩
  · rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero (fun j hj => by rw [h0 j hj]; ring)]; ring
  · rw [Finset.sum_eq_single_of_mem i hi hzero,
      Finset.sum_eq_single_of_mem i hi (fun j hj hji => by rw [hzero j hj hji]; ring)]

lemma samp_tsum_eq_sum_range {f : ℤ → ℂ} {N : ℕ} (hf : ∀ k : ℤ, f k ≠ 0 → 0 ≤ k ∧ k < N) :
    ∑' k : ℤ, f k = ∑ k ∈ Finset.range N, f (k : ℤ) := by
  rw [tsum_eq_sum (s := (Finset.range N).map Nat.castEmbedding)]
  · rw [Finset.sum_map]; rfl
  · intro k hk
    by_contra hfk
    obtain ⟨h0, hN⟩ := hf k hfk
    apply hk
    rw [Finset.mem_map]
    refine ⟨k.toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · show ((k.toNat : ℕ) : ℤ) = k
      exact Int.toNat_of_nonneg h0

/-- Lemma 3.4 with a nonzero curvature gives `N⁻¹ ∑_k χ(k/N) e(ϑk + (Nλ/2)(k/N - x_*)²) → 0`. -/
lemma samp_tendsto_of_lam_ne {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (xs ϑ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) *
      ∑' k : ℤ, χ (k / N) * e (ϑ * k + N * lam / 2 * (k / N - xs) ^ 2)) atTop (𝓝 0) := by
  obtain ⟨L, C, -, hC⟩ := stationary_phase_sum hχ hχc xs hlam (isCompact_singleton (x := ϑ))
  set B : ℝ := 1 / Real.sqrt |lam| * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) L, ‖χ (xs + (ℓ - ϑ) / lam)‖
    with hB
  have hbound : ∀ N : ℕ, 1 ≤ N → ‖(1 / (N : ℂ)) *
      ∑' k : ℤ, χ (k / N) * e (ϑ * k + N * lam / 2 * (k / N - xs) ^ 2)‖ ≤
        (|C| + B) / Real.sqrt N := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have h1 := hC N hN ϑ (Set.mem_singleton ϑ)
    set S := ∑' k : ℤ, χ (k / N) * e (ϑ * k + N * lam / 2 * (k / N - xs) ^ 2) with hS
    set Mn := (1 / Real.sqrt |lam| : ℂ) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) L,
      χ (xs + (ℓ - ϑ) / lam) *
        e (Real.sign lam / 8 + N * ((ϑ - ℓ) * xs - (ϑ - ℓ) ^ 2 / (2 * lam))) with hMn
    have h2 : ‖Mn‖ ≤ B := by
      rw [hMn, hB, norm_mul, norm_div, norm_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [norm_mul, norm_e, mul_one]
    have h3 : C / N ≤ |C| := by
      rw [div_le_iff₀ hNpos]
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith [le_abs_self C, abs_nonneg C]
    have h4 : ‖(1 / Real.sqrt N : ℂ) * S‖ ≤ |C| + B := by
      calc ‖(1 / Real.sqrt N : ℂ) * S‖ = ‖((1 / Real.sqrt N : ℂ) * S - Mn) + Mn‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖(1 / Real.sqrt N : ℂ) * S - Mn‖ + ‖Mn‖ := norm_add_le _ _
        _ ≤ C / N + B := add_le_add h1 h2
        _ ≤ |C| + B := by linarith
    have h5 : ‖(1 / Real.sqrt N : ℂ) * S‖ = ‖S‖ / Real.sqrt N := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      ring
    have h6 : ‖(1 / (N : ℂ)) * S‖ = ‖S‖ / N := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]; ring
    rw [h6]
    rw [h5, div_le_iff₀ hsN] at h4
    rw [div_le_div_iff₀ hNpos hsN]
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
    calc ‖S‖ * Real.sqrt N ≤ (|C| + B) * Real.sqrt N * Real.sqrt N := by gcongr
      _ = (|C| + B) * N := by rw [mul_assoc, hsq]
  apply squeeze_zero_norm' (eventually_atTop.mpr ⟨1, hbound⟩)
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

variable {ρ δ : ℝ} {ι : Type} [Fintype ι]

/-! ### The real values of `F` -/

/-- `F(y) = ∑_{a∈A} F̂(a) e(a·y)`. -/
def samp_Fc (F : AuxPoly ρ δ ι) (y : ι → ℝ) : ℂ := ∑ a ∈ F.A, F.Fhat a * e (dotZ a y)

/-- The real value of `F(y)`. -/
def samp_Fr (F : AuxPoly ρ δ ι) (y : ι → ℝ) : ℝ := (samp_Fc F y).re

lemma samp_Fc_eq (F : AuxPoly ρ δ ι) (y : ι → ℝ) : samp_Fc F y = (samp_Fr F y : ℂ) := by
  obtain ⟨x, hx, -, -⟩ := F.range y
  have h : samp_Fc F y = x := hx
  rw [samp_Fr, h, Complex.ofReal_re]

lemma samp_Fr_mem (F : AuxPoly ρ δ ι) (y : ι → ℝ) :
    -ρ ≤ samp_Fr F y ∧ samp_Fr F y ≤ 1 - ρ := by
  obtain ⟨x, hx, h1, h2⟩ := F.range y
  have h : samp_Fc F y = x := hx
  rw [samp_Fr, h, Complex.ofReal_re]
  exact ⟨h1, h2⟩

/-- `F(y)² = |F(y)|² = ∑_{a,a'} F̂(a) conj(F̂(a')) e((a - a')·y)`. -/
lemma samp_Fr_sq (F : AuxPoly ρ δ ι) (y : ι → ℝ) : (samp_Fr F y : ℂ) ^ 2 =
    ∑ a ∈ F.A, ∑ a' ∈ F.A, F.Fhat a * (starRingEnd ℂ) (F.Fhat a') * e (dotZ (a - a') y) := by
  have h1 : (samp_Fr F y : ℂ) ^ 2 = samp_Fc F y * (starRingEnd ℂ) (samp_Fc F y) := by
    rw [samp_Fc_eq, Complex.conj_ofReal, sq]
  rw [h1, samp_Fc, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [map_mul, conj_e, dotZ_sub_left, e_sub]
  ring

/-! ### The data: packing and cutoffs -/

/-- The data fixed in the proof of Proposition 6.1: points `θ_h` (real lifts) whose arcs
`I(a·θ_h, |λ_a|/H)` are pairwise disjoint, and cutoffs `χ_h` supported in
`(x_h - 1/(2H), x_h + 1/(2H)) = (h/H, (h+1)/H)`, `x_h = (h + 1/2)/H`. -/
structure SampData (F : AuxPoly ρ δ ι) where
  H : ℕ
  one_le_H : 1 ≤ H
  θ : Fin H → ι → ℝ
  pack : ∀ a ∈ F.A, ∀ a' ∈ F.A, ∀ h h' : Fin H, ∀ x x' : ℝ,
    |x| ≤ |dotZ a F.v| / (2 * H) → |x'| ≤ |dotZ a' F.v| / (2 * H) →
    (∃ n : ℤ, dotZ a (θ h) + x = dotZ a' (θ h') + x' + n) → a = a' ∧ h = h'
  χ : Fin H → ℝ → ℝ
  smooth : ∀ h, ContDiff ℝ ∞ (χ h)
  nonneg : ∀ h x, 0 ≤ χ h x
  le_one : ∀ h x, χ h x ≤ 1
  supp : ∀ h x, χ h x ≠ 0 → |x - (((h : ℕ) : ℝ) + 1 / 2) / H| < 1 / (2 * H)
  compact : ∀ h, HasCompactSupport (χ h)
  integral : 1 - δ ≤ ∑ h, ∫ x, χ h x ^ 2

namespace SampData

variable {F : AuxPoly ρ δ ι} (D : SampData F)

/-- The centre `x_h = (h + 1/2)/H`. -/
def xc (h : Fin D.H) : ℝ := (((h : ℕ) : ℝ) + 1 / 2) / D.H

/-- The sampling point `x θ_h + (N/2)(x/N - x_h)² v`. -/
def pt (h : Fin D.H) (N : ℕ) (x : ℝ) : ι → ℝ :=
  x • D.θ h + ((N : ℝ) / 2 * (x / N - D.xc h) ^ 2) • F.v

/-- `X_{N,k} = ∑_h χ_h(k/N) F(kθ_h + (N/2)(k/N - x_h)² v)`. -/
def X (N k : ℕ) : ℝ := ∑ h, D.χ h ((k : ℝ) / N) * samp_Fr F (D.pt h N k)

/-- The complexified cutoff. -/
def χc (h : Fin D.H) (x : ℝ) : ℂ := (D.χ h x : ℂ)

lemma H_pos : (0 : ℝ) < D.H := Nat.cast_pos.mpr D.one_le_H

lemma supp_xc (h : Fin D.H) (x : ℝ) (hx : D.χ h x ≠ 0) : |x - D.xc h| < 1 / (2 * D.H) :=
  D.supp h x hx

/-- `χ_h(x) ≠ 0` forces `h < xH < h + 1`. -/
lemma mem_strip (h : Fin D.H) (x : ℝ) (hx : D.χ h x ≠ 0) :
    ((h : ℕ) : ℝ) < x * D.H ∧ x * D.H < (h : ℕ) + 1 := by
  have hH := D.H_pos
  have h1 := D.supp h x hx
  rw [abs_lt] at h1
  obtain ⟨h1, h2⟩ := h1
  have e1 : (-(1 / (2 * (D.H : ℝ)))) * D.H = -1 / 2 := by field_simp
  have e2 : (x - (((h : ℕ) : ℝ) + 1 / 2) / D.H) * D.H = x * D.H - ((h : ℕ) + 1 / 2) := by
    field_simp
  have e3 : (1 / (2 * (D.H : ℝ))) * D.H = 1 / 2 := by field_simp
  have h1' := mul_lt_mul_of_pos_right h1 hH
  have h2' := mul_lt_mul_of_pos_right h2 hH
  rw [e1, e2] at h1'
  rw [e2, e3] at h2'
  constructor <;> linarith

lemma pos_lt_one (h : Fin D.H) (x : ℝ) (hx : D.χ h x ≠ 0) : 0 < x ∧ x < 1 := by
  have hH := D.H_pos
  obtain ⟨h1, h2⟩ := D.mem_strip h x hx
  have hh : ((h : ℕ) : ℝ) + 1 ≤ D.H := by exact_mod_cast h.isLt
  have hh0 : (0 : ℝ) ≤ (h : ℕ) := Nat.cast_nonneg _
  constructor
  · by_contra hcon
    push Not at hcon
    nlinarith
  · by_contra hcon
    push Not at hcon
    nlinarith

lemma eq_of_ne_zero {h h' : Fin D.H} {x : ℝ} (hx : D.χ h x ≠ 0) (hx' : D.χ h' x ≠ 0) :
    h = h' := by
  obtain ⟨h1, h2⟩ := D.mem_strip h x hx
  obtain ⟨h1', h2'⟩ := D.mem_strip h' x hx'
  have a1 : ((h : ℕ) : ℝ) < (h' : ℕ) + 1 := by linarith
  have a2 : ((h' : ℕ) : ℝ) < (h : ℕ) + 1 := by linarith
  have b1 : (h : ℕ) < (h' : ℕ) + 1 := by exact_mod_cast a1
  have b2 : (h' : ℕ) < (h : ℕ) + 1 := by exact_mod_cast a2
  exact Fin.ext (by omega)

lemma int_bounds (h : Fin D.H) (N : ℕ) (k : ℤ) (hk : D.χ h (k / N) ≠ 0) : 0 < k ∧ k < N := by
  obtain ⟨h1, h2⟩ := D.pos_lt_one h _ hk
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp at h1
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [lt_div_iff₀ hN', zero_mul] at h1
    rw [div_lt_one hN'] at h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma χc_smooth (h : Fin D.H) : ContDiff ℝ ∞ (D.χc h) :=
  Complex.ofRealCLM.contDiff.comp (D.smooth h)

lemma χc_compact (h : Fin D.H) : HasCompactSupport (D.χc h) :=
  (D.compact h).comp_left Complex.ofReal_zero

lemma dotZ_pt (a : ι → ℤ) (h : Fin D.H) (N : ℕ) (x : ℝ) :
    dotZ a (D.pt h N x) = x * dotZ a (D.θ h) + N * dotZ a F.v / 2 * (x / N - D.xc h) ^ 2 := by
  rw [pt, dotZ_add_right, dotZ_smul_right, dotZ_smul_right]
  ring

/-! ### Range -/

theorem X_mem (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (N k : ℕ) : -ρ ≤ D.X N k ∧ D.X N k ≤ 1 - ρ := by
  unfold X
  rcases samp_eq_zero_or_single _ _ (fun i _ j _ hi hj =>
      D.eq_of_ne_zero (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hj)) with h0 | ⟨i, hi, hzero⟩
  · rw [Finset.sum_eq_zero h0]; constructor <;> linarith
  · rw [Finset.sum_eq_single_of_mem i hi hzero]
    obtain ⟨h1, h2⟩ := samp_Fr_mem F (D.pt i N k)
    have c0 := D.nonneg i ((k : ℝ) / N)
    have c1 := D.le_one i ((k : ℝ) / N)
    constructor <;> nlinarith

/-! ### Maximum -/

/-- `S = ∑_{k ∈ ℤ} χ_h(k/N) e(bk + (Nλ/2)(k/N - x_h)²)`. -/
def S (h : Fin D.H) (lam : ℝ) (N : ℕ) (b : ℝ) : ℂ :=
  ∑' k : ℤ, D.χc h (k / N) * e (b * k + N * lam / 2 * (k / N - D.xc h) ^ 2)

/-- The main term of Lemma 3.4 for the pair `(a, h)`, with indices `ℓ ∈ [-L, L]`. -/
def mainT (a : ι → ℤ) (h : Fin D.H) (L N : ℕ) (b : ℝ) : ℂ :=
  (1 / Real.sqrt |dotZ a F.v| : ℂ) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) L,
    D.χc h (D.xc h + (ℓ - b) / dotZ a F.v) *
      e (Real.sign (dotZ a F.v) / 8 + N * ((b - ℓ) * D.xc h - (b - ℓ) ^ 2 / (2 * dotZ a F.v)))

lemma sum_X_mul_e (N : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range N, (D.X N k : ℂ) * e (k * t) =
      ∑ h, ∑ a ∈ F.A, F.Fhat a * D.S h (dotZ a F.v) N (t + dotZ a (D.θ h)) := by
  have hk : ∀ k : ℕ, (D.X N k : ℂ) * e (k * t) = ∑ h, ∑ a ∈ F.A, F.Fhat a * (D.χc h (k / N) *
      e ((t + dotZ a (D.θ h)) * k + N * dotZ a F.v / 2 * (k / N - D.xc h) ^ 2)) := by
    intro k
    simp only [X, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← samp_Fc_eq, samp_Fc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (t + dotZ a (D.θ h)) * k + N * dotZ a F.v / 2 * (k / N - D.xc h) ^ 2 =
      dotZ a (D.pt h N k) + k * t by rw [D.dotZ_pt]; ring, e_add, χc]
    ring
  simp_rw [hk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, S, samp_tsum_eq_sum_range (N := N)]
  · simp only [Int.cast_natCast]
  · intro k hk
    have : D.χ h (k / N) ≠ 0 := fun h0 => hk (by simp [χc, h0])
    have := D.int_bounds h N k this
    exact ⟨this.1.le, this.2⟩

lemma sum_X_mul_e_fract (N : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range N, (D.X N k : ℂ) * e (k * t) =
      ∑ k ∈ Finset.range N, (D.X N k : ℂ) * e (k * Int.fract t) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (k : ℝ) * t = k * Int.fract t + ((k * ⌊t⌋ : ℤ) : ℝ) := by
    push_cast; rw [← mul_add, Int.fract_add_floor]
  rw [this, e_add_int]

/-- The main terms: for every `t` at most one triple `(h, a, ℓ)` contributes (packing), and it has
modulus at most `‖F̂(a)‖ / √|λ_a| ≤ K_δ √M`. -/
lemma main_bound (hlam1 : ∀ a ∈ F.A, |dotZ a F.v| < 1) (L N : ℕ) (t : ℝ) :
    ‖∑ h, ∑ a ∈ F.A, F.Fhat a * D.mainT a h L N (t + dotZ a (D.θ h))‖ ≤
      Kδ δ * Real.sqrt F.M := by
  set g : Fin D.H × (ι → ℤ) × ℤ → ℂ := fun p => F.Fhat p.2.1 *
    ((1 / Real.sqrt |dotZ p.2.1 F.v| : ℂ) *
      (D.χc p.1 (D.xc p.1 + (p.2.2 - (t + dotZ p.2.1 (D.θ p.1))) / dotZ p.2.1 F.v) *
        e (Real.sign (dotZ p.2.1 F.v) / 8 + N * (((t + dotZ p.2.1 (D.θ p.1)) - p.2.2) * D.xc p.1 -
          ((t + dotZ p.2.1 (D.θ p.1)) - p.2.2) ^ 2 / (2 * dotZ p.2.1 F.v))))) with hg
  have hsum : ∑ h, ∑ a ∈ F.A, F.Fhat a * D.mainT a h L N (t + dotZ a (D.θ h)) =
      ∑ p ∈ Finset.univ ×ˢ (F.A ×ˢ Finset.Icc (-(L : ℤ)) L), g p := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mainT, Finset.mul_sum, Finset.mul_sum]
  -- a nonzero term forces `|ℓ - b| < |λ_a| / (2H)`
  have hclose : ∀ p ∈ Finset.univ ×ˢ (F.A ×ˢ Finset.Icc (-(L : ℤ)) L), g p ≠ 0 →
      |(p.2.2 : ℝ) - (t + dotZ p.2.1 (D.θ p.1))| < |dotZ p.2.1 F.v| / (2 * D.H) := by
    rintro ⟨h, a, ℓ⟩ hp hgp
    simp only [Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hlam := F.lam_ne a hp.1
    have hχ : D.χ h (D.xc h + (ℓ - (t + dotZ a (D.θ h))) / dotZ a F.v) ≠ 0 := by
      intro h0; apply hgp; simp [hg, χc, h0]
    have := D.supp_xc h _ hχ
    rw [add_sub_cancel_left, abs_div, div_lt_iff₀ (abs_pos.mpr hlam)] at this
    calc _ < 1 / (2 * D.H) * |dotZ a F.v| := this
      _ = |dotZ a F.v| / (2 * D.H) := by ring
  rw [hsum]
  refine samp_norm_sum_le _ _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_ ?_
  · rintro ⟨h, a, ℓ⟩ hp ⟨h', a', ℓ'⟩ hp' hg1 hg2
    have c1 := hclose _ hp hg1
    have c2 := hclose _ hp' hg2
    simp only [Finset.mem_product, Finset.mem_univ, true_and] at hp hp' c1 c2
    obtain ⟨rfl, rfl⟩ := D.pack a hp.1 a' hp'.1 h h' _ _ c1.le c2.le
      ⟨ℓ - ℓ', by push_cast; ring⟩
    have hH1 : (1 : ℝ) ≤ D.H := by exact_mod_cast D.one_le_H
    have hl := hlam1 a hp.1
    have hle : |dotZ a F.v| / (2 * D.H) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg (dotZ a F.v)]
    rw [abs_lt] at c1 c2
    have d1 : ((ℓ - ℓ' : ℤ) : ℝ) < 1 := by push_cast; linarith [c1.1, c2.2]
    have d2 : (-1 : ℝ) < ((ℓ - ℓ' : ℤ) : ℝ) := by push_cast; linarith [c1.2, c2.1]
    have e1 : ℓ - ℓ' < 1 := by exact_mod_cast d1
    have e2 : -1 < ℓ - ℓ' := by exact_mod_cast d2
    have : ℓ = ℓ' := by omega
    rw [this]
  · rintro ⟨h, a, ℓ⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hlam := F.lam_ne a hp.1
    have hs : 0 < Real.sqrt |dotZ a F.v| := Real.sqrt_pos.mpr (abs_pos.mpr hlam)
    have hc := F.coef a hp.1
    rw [Real.sqrt_mul' _ (abs_nonneg _)] at hc
    have hχn : ∀ x, ‖D.χc h x‖ ≤ 1 := fun x => by
      rw [χc, Complex.norm_of_nonneg (D.nonneg h x)]; exact D.le_one h x
    simp only [hg, norm_mul, norm_e, mul_one, norm_div, norm_one,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc ‖F.Fhat a‖ * (1 / Real.sqrt |dotZ a F.v| * ‖D.χc h _‖)
        ≤ ‖F.Fhat a‖ * (1 / Real.sqrt |dotZ a F.v| * 1) := by gcongr; exact hχn _
      _ = ‖F.Fhat a‖ / Real.sqrt |dotZ a F.v| := by ring
      _ ≤ Kδ δ * Real.sqrt F.M := by
          rw [div_le_iff₀ hs]; linarith

theorem X_max (hδ0 : 0 < δ) : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
    ‖∑ k ∈ Finset.range N, (D.X N k : ℂ) * e (k * t)‖ ≤
      (Kδ δ * Real.sqrt F.M + ε) * Real.sqrt N := by
  have hlam1 : ∀ a ∈ F.A, |dotZ a F.v| < 1 := by
    intro a ha
    calc |dotZ a F.v| ≤ ∑ a ∈ F.A, |dotZ a F.v| :=
          Finset.single_le_sum (f := fun a => |dotZ a F.v|) (fun _ _ => abs_nonneg _) ha
      _ ≤ 1 / (1 + δ) := F.lam_sum
      _ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hsps : ∀ (h : Fin D.H) (a : ι → ℤ), ∃ (L : ℕ) (C : ℝ), a ∈ F.A →
      (∀ b ∈ Set.Icc (dotZ a (D.θ h)) (dotZ a (D.θ h) + 1), ∀ ℓ : ℤ, (L : ℤ) < |ℓ| →
        D.χc h (D.xc h + (ℓ - b) / dotZ a F.v) = 0) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ b ∈ Set.Icc (dotZ a (D.θ h)) (dotZ a (D.θ h) + 1),
        ‖(1 / Real.sqrt N : ℂ) * D.S h (dotZ a F.v) N b - D.mainT a h L N b‖ ≤ C / N := by
    intro h a
    by_cases ha : a ∈ F.A
    · obtain ⟨L, C, h1, h2⟩ := stationary_phase_sum (D.χc_smooth h) (D.χc_compact h) (D.xc h)
        (F.lam_ne a ha) (isCompact_Icc (a := dotZ a (D.θ h)) (b := dotZ a (D.θ h) + 1))
      exact ⟨L, C, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun h => absurd h ha⟩
  choose L C hLC using hsps
  set Lm : ℕ := ∑ h, ∑ a ∈ F.A, L h a with hLm
  set C' : ℝ := ∑ h, ∑ a ∈ F.A, ‖F.Fhat a‖ * C h a with hC'
  have hext : ∀ h, ∀ a ∈ F.A, ∀ N : ℕ, ∀ b ∈ Set.Icc (dotZ a (D.θ h)) (dotZ a (D.θ h) + 1),
      D.mainT a h (L h a) N b = D.mainT a h Lm N b := by
    intro h a ha N b hb
    have hL : L h a ≤ Lm :=
      le_trans (Finset.single_le_sum (f := fun a => L h a) (fun _ _ => Nat.zero_le _) ha)
        (Finset.single_le_sum (f := fun h => ∑ a ∈ F.A, L h a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ h))
    have hL' : (L h a : ℤ) ≤ Lm := by exact_mod_cast hL
    unfold mainT
    congr 1
    apply Finset.sum_subset
    · intro ℓ hℓ
      simp only [Finset.mem_Icc] at hℓ ⊢
      constructor <;> omega
    · intro ℓ _ hℓ
      have : (L h a : ℤ) < |ℓ| := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hℓ
        rw [lt_abs]
        rcases hℓ with h1 | h1
        · right; omega
        · left; omega
      rw [(hLC h a ha).1 b hb ℓ this, zero_mul]
  have key : ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ, ‖∑ k ∈ Finset.range N, (D.X N k : ℂ) * e (k * t)‖ ≤
      (Kδ δ * Real.sqrt F.M + C' / N) * Real.sqrt N := by
    intro N hN t
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    rw [D.sum_X_mul_e_fract, D.sum_X_mul_e]
    have hb : ∀ h a, Int.fract t + dotZ a (D.θ h) ∈
        Set.Icc (dotZ a (D.θ h)) (dotZ a (D.θ h) + 1) := by
      intro h a
      constructor <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]
    have hdec : ∑ h, ∑ a ∈ F.A, F.Fhat a * D.S h (dotZ a F.v) N (Int.fract t + dotZ a (D.θ h)) =
        (Real.sqrt N : ℂ) *
          (∑ h, ∑ a ∈ F.A, F.Fhat a * D.mainT a h Lm N (Int.fract t + dotZ a (D.θ h)) +
           ∑ h, ∑ a ∈ F.A, F.Fhat a * ((1 / Real.sqrt N : ℂ) *
              D.S h (dotZ a F.v) N (Int.fract t + dotZ a (D.θ h)) -
                D.mainT a h (L h a) N (Int.fract t + dotZ a (D.θ h)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hext h a ha N _ (hb h a)]
      have : (Real.sqrt N : ℂ) ≠ 0 := by exact_mod_cast hsN.ne'
      field_simp
      ring
    rw [hdec, norm_mul, Complex.norm_of_nonneg hsN.le, mul_comm]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add (D.main_bound hlam1 Lm N _) ?_)
    calc _ ≤ ∑ h, ‖∑ a ∈ F.A, F.Fhat a * ((1 / Real.sqrt N : ℂ) *
              D.S h (dotZ a F.v) N (Int.fract t + dotZ a (D.θ h)) -
                D.mainT a h (L h a) N (Int.fract t + dotZ a (D.θ h)))‖ := norm_sum_le _ _
      _ ≤ ∑ h, ∑ a ∈ F.A, ‖F.Fhat a * ((1 / Real.sqrt N : ℂ) *
              D.S h (dotZ a F.v) N (Int.fract t + dotZ a (D.θ h)) -
                D.mainT a h (L h a) N (Int.fract t + dotZ a (D.θ h)))‖ :=
          Finset.sum_le_sum fun h _ => norm_sum_le _ _
      _ ≤ ∑ h, ∑ a ∈ F.A, ‖F.Fhat a‖ * (C h a / N) := by
          refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun a ha => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((hLC h a ha).2 N hN _ (hb h a)) (norm_nonneg _)
      _ = C' / N := by
          rw [hC', Finset.sum_div]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop ⌈C' / ε⌉₊] with N hN1 hN2 t
  refine le_trans (key N hN1 t) ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 : C' / ε < N := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hN2)
  rw [div_lt_iff₀ hε] at h1
  have h2 : C' / N ≤ ε := by rw [div_le_iff₀ hNpos]; linarith
  gcongr

/-! ### Energy -/

lemma dotZ_sub_pt (a a' : ι → ℤ) (h : Fin D.H) (N : ℕ) (x : ℝ) :
    dotZ (a - a') (D.pt h N x) =
      dotZ (a - a') (D.θ h) * x + N * (dotZ a F.v - dotZ a' F.v) / 2 * (x / N - D.xc h) ^ 2 := by
  rw [D.dotZ_pt, dotZ_sub_left a a' F.v]; ring

lemma X_sq (N k : ℕ) :
    ((D.X N k ^ 2 : ℝ) : ℂ) = ∑ h, ∑ a ∈ F.A, ∑ a' ∈ F.A, F.Fhat a * (starRingEnd ℂ) (F.Fhat a') *
      ((((D.χ h (k / N)) ^ 2 : ℝ) : ℂ) * e (dotZ (a - a') (D.θ h) * k +
        N * (dotZ a F.v - dotZ a' F.v) / 2 * (k / N - D.xc h) ^ 2)) := by
  rw [X, samp_sq_sum _ _ (fun i _ j _ hi hj =>
    D.eq_of_ne_zero (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hj))]
  push_cast
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_pow, samp_Fr_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [D.dotZ_sub_pt]
  ring

lemma energy_avg (N : ℕ) :
    (((∑ k ∈ Finset.range N, D.X N k ^ 2) / N : ℝ) : ℂ) =
      ∑ h, ∑ a ∈ F.A, ∑ a' ∈ F.A, F.Fhat a * (starRingEnd ℂ) (F.Fhat a') *
        ((1 / (N : ℂ)) * ∑ k ∈ Finset.range N, (((D.χ h (k / N)) ^ 2 : ℝ) : ℂ) *
          e (dotZ (a - a') (D.θ h) * k + N * (dotZ a F.v - dotZ a' F.v) / 2 *
            (k / N - D.xc h) ^ 2)) := by
  have h1 : (((∑ k ∈ Finset.range N, D.X N k ^ 2) / N : ℝ) : ℂ) =
      (1 / (N : ℂ)) * ∑ k ∈ Finset.range N, ((D.X N k ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1]
  simp_rw [D.X_sq]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The three cases of the energy computation: `a = a'` (Riemann sum), `a ≠ a'` with
`λ_a = λ_{a'}` (then `(a - a')·θ_h ∉ ℤ` by packing), and `λ_a ≠ λ_{a'}` (Lemma 3.4). -/
lemma energy_term (h : Fin D.H) {a a' : ι → ℤ} (ha : a ∈ F.A) (ha' : a' ∈ F.A) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑ k ∈ Finset.range N, (((D.χ h (k / N)) ^ 2 : ℝ) : ℂ) *
        e (dotZ (a - a') (D.θ h) * k + N * (dotZ a F.v - dotZ a' F.v) / 2 *
          (k / N - D.xc h) ^ 2))
      atTop (𝓝 (if a = a' then ((∫ x, D.χ h x ^ 2 : ℝ) : ℂ) else 0)) := by
  set χ2 : ℝ → ℂ := fun x => ((D.χ h x ^ 2 : ℝ) : ℂ) with hχ2
  have hs : ContDiff ℝ ∞ χ2 := Complex.ofRealCLM.contDiff.comp ((D.smooth h).pow 2)
  have hc : HasCompactSupport χ2 :=
    (D.compact h).comp_left (g := fun y : ℝ => ((y ^ 2 : ℝ) : ℂ)) (by simp)
  suffices H : Tendsto (fun N : ℕ => (1 / (N : ℂ)) *
      ∑' k : ℤ, χ2 (k / N) * e (dotZ (a - a') (D.θ h) * k +
        N * (dotZ a F.v - dotZ a' F.v) / 2 * (k / N - D.xc h) ^ 2)) atTop
        (𝓝 (if a = a' then ((∫ x, D.χ h x ^ 2 : ℝ) : ℂ) else 0)) by
    refine H.congr fun N => ?_
    rw [samp_tsum_eq_sum_range (N := N)]
    · simp only [hχ2, Int.cast_natCast]
    · intro k hk
      have : D.χ h (k / N) ≠ 0 := fun h0 => hk (by simp [hχ2, h0])
      have := D.int_bounds h N k this
      exact ⟨this.1.le, this.2⟩
  by_cases haa : a = a'
  · subst haa
    rw [ite_eq_left rfl]
    simp only [sub_self, dotZ_zero_left, zero_mul, mul_zero, zero_div, add_zero, e_zero, mul_one]
    have hI : ∫ x, χ2 x = ((∫ x, D.χ h x ^ 2 : ℝ) : ℂ) := integral_ofReal
    have := tendsto_riemannSum hs hc
    rwa [hI] at this
  · rw [ite_eq_right haa]
    by_cases hlam : dotZ a F.v - dotZ a' F.v = 0
    · have hϑ : ∀ n : ℤ, dotZ (a - a') (D.θ h) ≠ n := by
        intro n hn
        rw [dotZ_sub_left] at hn
        have := D.pack a ha a' ha' h h 0 0 (by rw [abs_zero]; positivity)
          (by rw [abs_zero]; positivity) ⟨n, by linarith⟩
        exact haa this.1
      refine (tendsto_sum_mul_e_of_not_int hs hc hϑ).congr fun N => ?_
      rw [hlam]
      simp only [mul_zero, zero_div, zero_mul, add_zero, mul_comm (dotZ (a - a') (D.θ h))]
    · exact samp_tendsto_of_lam_ne hs hc (D.xc h) _ hlam

theorem X_energy (hM : 0 ≤ F.M) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) : ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
    (1 - 7 * δ) * F.M - ε ≤ (∑ k ∈ Finset.range N, D.X N k ^ 2) / N := by
  set Lim : ℝ := (∑ h, ∫ x, D.χ h x ^ 2) * ∑ a ∈ F.A, ‖F.Fhat a‖ ^ 2 with hLim
  have hC : Tendsto (fun N : ℕ => (((∑ k ∈ Finset.range N, D.X N k ^ 2) / N : ℝ) : ℂ)) atTop
      (𝓝 (Lim : ℂ)) := by
    have hdiag : ∀ h, ∀ a ∈ F.A, ∑ a' ∈ F.A, F.Fhat a * (starRingEnd ℂ) (F.Fhat a') *
        (if a = a' then ((∫ x, D.χ h x ^ 2 : ℝ) : ℂ) else 0) =
        ((‖F.Fhat a‖ ^ 2 * ∫ x, D.χ h x ^ 2 : ℝ) : ℂ) := by
      intro h a ha
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq F.A a, ite_eq_left ha, Complex.mul_conj']
      push_cast; ring
    have hlim : (Lim : ℂ) = ∑ h, ∑ a ∈ F.A, ∑ a' ∈ F.A, F.Fhat a * (starRingEnd ℂ) (F.Fhat a') *
        (if a = a' then ((∫ x, D.χ h x ^ 2 : ℝ) : ℂ) else 0) := by
      rw [hLim, Finset.sum_mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hdiag h a ha]
      congr 1; ring
    rw [hlim]
    simp_rw [D.energy_avg]
    refine tendsto_finsetSum _ fun h _ => tendsto_finsetSum _ fun a ha =>
      tendsto_finsetSum _ fun a' ha' => ?_
    exact (D.energy_term h ha ha').const_mul _
  have hT : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, D.X N k ^ 2) / N) atTop (𝓝 Lim) :=
    ((Complex.continuous_re.tendsto _).comp hC).congr fun N => by
      simp only [Function.comp_apply, Complex.ofReal_re]
  have hLim_ge : (1 - 7 * δ) * F.M ≤ Lim := by
    have h1 := D.integral
    have h2 := F.energy
    have h3 : 0 ≤ ∑ a ∈ F.A, ‖F.Fhat a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have h4 : 0 ≤ δ ^ 2 * (15 - 9 * δ) * F.M :=
      mul_nonneg (mul_nonneg (sq_nonneg δ) (by linarith)) hM
    calc (1 - 7 * δ) * F.M ≤ (1 - δ) * ((1 - 3 * δ) ^ 2 * F.M) := by nlinarith
      _ ≤ (1 - δ) * ∑ a ∈ F.A, ‖F.Fhat a‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ Lim := mul_le_mul_of_nonneg_right h1 h3
  intro ε hε
  exact hT.eventually_const_le (by linarith)

end SampData

/-! ### Construction of the data -/

theorem samp_exists_data (hP : AMM.PackingLemma) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (F : AuxPoly ρ δ ι) : Nonempty (SampData F) := by
  have hsum : ∑ a ∈ F.A, |dotZ a F.v| < 1 := by
    refine lt_of_le_of_lt F.lam_sum ?_
    rw [div_lt_one (by linarith)]; linarith
  obtain ⟨H, hH, θ, hθ⟩ := packing_symm hP F.zero_notMem F.neg_mem F.parallel F.two_directions
    F.lam_ne hsum
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hr : 0 < (1 - δ) / (2 * H) := div_pos (by linarith) (by positivity)
  have hrR : (1 - δ) / (2 * H) < 1 / (2 * H) := by gcongr; linarith
  have hbump := fun h : Fin H => exists_bump ((((h : ℕ) : ℝ) + 1 / 2) / H) _ _ hr hrR
  choose χ hχs hχ01 _ hχ0 hχc hχint using hbump
  refine ⟨{
    H := H
    one_le_H := hH
    θ := θ
    pack := hθ
    χ := χ
    smooth := hχs
    nonneg := fun h x => (hχ01 h x).1
    le_one := fun h x => (hχ01 h x).2
    supp := fun h x hx => ?_
    compact := hχc
    integral := ?_ }⟩
  · by_contra hcon
    exact hx (hχ0 h x (not_lt.mp hcon))
  · calc 1 - δ = ∑ _h : Fin H, 2 * ((1 - δ) / (2 * H)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ ≤ ∑ h, ∫ x, χ h x ^ 2 := Finset.sum_le_sum fun h _ => hχint h

end SamplingAux

/-- **Proposition 6.1.** There are vectors `X_N ∈ [-ρ, 1-ρ]^N` with
`limsup_N ‖Q_{X_N}‖_∞ / √N ≤ K_δ √M` and `lim_N N⁻¹ ∑_k X_{N,k}² ≥ (1-7δ) M`. -/
theorem sampling (hP : AMM.PackingLemma) {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 20) {ι : Type} [Fintype ι] (F : AuxPoly ρ δ ι) :
    ∃ X : ℕ → ℕ → ℝ, (∀ N k, -ρ ≤ X N k ∧ X N k ≤ 1 - ρ) ∧
      (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
        ‖∑ k ∈ Finset.range N, (X N k : ℂ) * e (k * t)‖ ≤ (Kδ δ * Real.sqrt F.M + ε) * Real.sqrt N) ∧
      (∀ ε > 0, ∀ᶠ N : ℕ in atTop,
        (1 - 7 * δ) * F.M - ε ≤ (∑ k ∈ Finset.range N, X N k ^ 2) / N) := by
  obtain ⟨D⟩ := samp_exists_data hP hδ0 (by linarith) F
  have hM : 0 ≤ F.M := le_trans (by
    have : 0 < 1 - δ := by linarith
    have : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
    positivity) F.M_lower
  exact ⟨D.X, D.X_mem hρ0.le hρ1.le, D.X_max hδ0, D.X_energy hM hδ0 hδ1⟩

end BourgainL1
