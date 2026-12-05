import BourgainL1.Deduction
import BourgainL1.Sampling
import BourgainL1.RealAux

/-!
# Theorem 1.1 from the packing lemma alone

The deduction of Section 2 needs much less than Theorem 1.2: it suffices to have, for every large
`N`, a set `S ⊂ {0,…,N-1}` with `∫|P_S| ≥ a√N` and `||S| - ρN| ≤ bN`, where
`(a - √b)/√ρ` is close to `1` (`eventually_beta_gt_of_sets`).

Such sets are obtained from the vectors `X_N` of Proposition 6.1 by *nearest* rounding
`S = {k : ρ + X_k > 1/2}` (as in the two-page proof `paper/bourgain_negative_answer_two_page_proof.pdf`,
Claim 2): only the `L²` norm of the rounding error matters for `L¹` norms, and
`∑_k (1_S(k) - u_k)² ≤ 2 ∑_k u_k(1-u_k)` is small. Hence Theorem 1.1 holds assuming only
Lemma 3.2 (`AMM.PackingLemma`); Lemma 3.1 (rounding) is not needed for it.
-/

open Complex Real MeasureTheory intervalIntegral Finset Filter Topology

noncomputable section

namespace BourgainL1

lemma nvp_sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have h : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y,
      mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  calc Real.sqrt (x + y) ≤ Real.sqrt ((Real.sqrt x + Real.sqrt y) ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt x + Real.sqrt y := Real.sqrt_sq (by positivity)

/-- **Generic form of Section 2.** If for all large `N` there is `S ⊂ {0,…,N-1}` with
`∫|P_S| ≥ a√N` and `||S| - ρN| ≤ bN`, and `(1-ε)√ρ < a - √b`, then eventually `β_n > 1 - ε`. -/
theorem eventually_beta_gt_of_sets {ρ a b ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hgap : (1 - ε) * Real.sqrt ρ < a - Real.sqrt b)
    (hS : ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ range N ∧
      a * Real.sqrt N ≤ ∫ θ in (0:ℝ)..1, ‖natExpSum S θ‖ ∧ |(S.card : ℝ) - ρ * N| ≤ b * N) :
    ∀ᶠ n : ℕ in atTop, 1 - ε < beta n := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hS
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = a - Real.sqrt b - (1 - ε) * Real.sqrt ρ := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; linarith
  have hNtend : Tendsto (fun n : ℕ => ⌊(n : ℝ) / ρ⌋₊) atTop atTop :=
    (tendsto_nat_floor_atTop).comp ((tendsto_natCast_atTop_atTop).atTop_div_const hρ0)
  filter_upwards [hNtend.eventually_ge_atTop (max N₀ (max 1 (⌈(3 / κ) ^ 2⌉₊ + 1))),
    hNtend.eventually_ge_atTop (⌈(1 - ρ)⁻¹⌉₊ + 1)] with n hn hn2
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊(n : ℝ) / ρ⌋₊ := ⟨_, rfl⟩
  rw [← hNdef] at hn hn2
  have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans hn
  have hN1 : 1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hNs : ⌈(3 / κ) ^ 2⌉₊ + 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  -- `ρ N ≤ n < ρ N + ρ`
  have hfl1 : (N : ℝ) ≤ n / ρ := hNdef ▸ Nat.floor_le (by positivity)
  have hfl2 : (n : ℝ) / ρ < N + 1 := hNdef ▸ Nat.lt_floor_add_one _
  have hρN : ρ * N ≤ n := by rw [le_div_iff₀ hρ0] at hfl1; linarith
  have hnρN : (n : ℝ) < ρ * N + ρ := by rw [div_lt_iff₀ hρ0] at hfl2; linarith
  -- `n ≤ N`
  have hnN : n ≤ N := by
    have h1 : ((⌈(1 - ρ)⁻¹⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hn2
    have h2 : (1 - ρ)⁻¹ ≤ ⌈(1 - ρ)⁻¹⌉₊ := Nat.le_ceil _
    have h3 : 1 / (1 - ρ) < N := by push_cast at h1; rw [one_div]; linarith
    rw [div_lt_iff₀ (by linarith)] at h3
    exact_mod_cast (show (n : ℝ) ≤ N by nlinarith)
  obtain ⟨S, hSsub, hSint, hScard⟩ := hN₀ N hNN₀
  obtain ⟨S', hS'card, hS'int⟩ := exists_card_eq_integral_ge hSsub hnN
  -- `√N > 3/κ`
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hsNsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  have hsN3 : 3 / κ < Real.sqrt N := by
    have h1 : (3 / κ) ^ 2 < N := by
      have := Nat.le_ceil ((3 / κ) ^ 2)
      have h2 : ((⌈(3 / κ) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNs
      push_cast at h2; linarith
    rw [← Real.sqrt_sq (show 0 ≤ 3 / κ by positivity)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  -- the size defect `m = |n - |S||`
  have hm : |(n : ℝ) - S.card| ≤ 1 + b * N := by
    rw [abs_le] at hScard ⊢; constructor <;> linarith [hScard.1, hScard.2]
  have hsqm : Real.sqrt |(n : ℝ) - S.card| ≤ 1 + Real.sqrt b * Real.sqrt N := by
    calc Real.sqrt |(n : ℝ) - S.card| ≤ Real.sqrt (1 + b * N) := Real.sqrt_le_sqrt hm
      _ ≤ Real.sqrt 1 + Real.sqrt (b * N) := nvp_sqrt_add_le (by norm_num) (by positivity)
      _ = 1 + Real.sqrt b * Real.sqrt N := by rw [Real.sqrt_one, Real.sqrt_mul hb]
  have hsqn : Real.sqrt n ≤ Real.sqrt ρ * Real.sqrt N + 1 := by
    calc Real.sqrt n ≤ Real.sqrt (ρ * N + 1) := Real.sqrt_le_sqrt (by linarith)
      _ ≤ Real.sqrt (ρ * N) + Real.sqrt 1 :=
          nvp_sqrt_add_le (by positivity) (by norm_num)
      _ = Real.sqrt ρ * Real.sqrt N + 1 := by rw [Real.sqrt_one, Real.sqrt_mul hρ0.le]
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hρN
  have hgoal : 1 - ε < normalizedL1Norm (S'.image (Nat.cast : ℕ → ℤ)) := by
    unfold normalizedL1Norm
    simp_rw [expSum_image_cast, card_image_cast, hS'card]
    rw [lt_div_iff₀ (Real.sqrt_pos.2 hn0)]
    have h1ε : 0 ≤ 1 - ε := by linarith
    have hκs : 3 < κ * Real.sqrt N := by rwa [div_lt_iff₀ hκ, mul_comm] at hsN3
    calc (1 - ε) * Real.sqrt n ≤ (1 - ε) * (Real.sqrt ρ * Real.sqrt N + 1) :=
          mul_le_mul_of_nonneg_left hsqn h1ε
      _ < a * Real.sqrt N - (1 + Real.sqrt b * Real.sqrt N) := by
          rw [hκdef] at hκs
          have hexp : (a - Real.sqrt b - (1 - ε) * Real.sqrt ρ) * Real.sqrt N =
              a * Real.sqrt N - Real.sqrt b * Real.sqrt N - (1 - ε) * (Real.sqrt ρ * Real.sqrt N) := by
            ring
          rw [hexp] at hκs
          linarith
      _ ≤ (∫ θ in (0:ℝ)..1, ‖natExpSum S θ‖) - Real.sqrt |(n : ℝ) - S.card| := by linarith
      _ ≤ _ := hS'int
  calc 1 - ε < normalizedL1Norm (S'.image (Nat.cast : ℕ → ℤ)) := hgoal
    _ ≤ beta (S'.image (Nat.cast : ℕ → ℤ)).card := le_beta _
    _ = beta n := by rw [card_image_cast, hS'card]

/-! ### Nearest rounding of the sampled vectors -/

/-- Parseval for polynomials supported on `{0,…,N-1}`. -/
lemma integral_norm_sq_natPoly (N : ℕ) (c : ℕ → ℂ) :
    ∫ θ in (0:ℝ)..1, ‖∑ k ∈ range N, c k * e (k * θ)‖ ^ 2 = ∑ k ∈ range N, ‖c k‖ ^ 2 := by
  have himg : ∀ θ : ℝ, ∑ k ∈ range N, c k * e (k * θ)
      = ∑ s ∈ (range N).image (Nat.cast : ℕ → ℤ), c s.toNat * e (s * θ) := by
    intro θ
    rw [Finset.sum_image fun x _ y _ h => Nat.cast_injective h]
    simp
  simp_rw [himg]
  rw [integral_norm_sq_trigPoly, Finset.sum_image fun x _ y _ h => Nat.cast_injective h]
  simp

/-- `∫_0^1 |∑_{k<N} c_k e(kθ)| ≤ (∑_{k<N} |c_k|²)^{1/2}`. -/
lemma integral_norm_natPoly_le (N : ℕ) (c : ℕ → ℂ) :
    ∫ θ in (0:ℝ)..1, ‖∑ k ∈ range N, c k * e (k * θ)‖ ≤ Real.sqrt (∑ k ∈ range N, ‖c k‖ ^ 2) := by
  have hcont : Continuous fun θ : ℝ => ∑ k ∈ range N, c k * e (k * θ) :=
    continuous_finsetSum _ fun _ _ => continuous_const.mul
      (continuous_e.comp (continuous_const.mul continuous_id))
  have h1 := sq_integral_norm_le_integral_norm_sq hcont
  rw [integral_norm_sq_natPoly] at h1
  exact Real.le_sqrt_of_sq_le h1

/-- Cauchy–Schwarz: `|∑_{k<N} y_k| ≤ √N (∑ y_k²)^{1/2}`. -/
lemma abs_sum_le_sqrt_mul_sqrt (N : ℕ) (y : ℕ → ℝ) :
    |∑ k ∈ range N, y k| ≤ Real.sqrt N * Real.sqrt (∑ k ∈ range N, y k ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) y
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

/-- Nearest rounding: `(1_{u > 1/2} - u)² ≤ 2u(1-u)` for `u ∈ [0,1]`. -/
lemma nearest_sq_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ((if 1 / 2 < u then 1 else 0) - u) ^ 2 ≤ 2 * (u * (1 - u)) := by
  split_ifs with h
  · nlinarith
  · push_neg at h; nlinarith

/-- `δ`-dependent constants for the packing route. -/
def gPack (σ2 δ : ℝ) : ℝ :=
  ((1 - 7 * δ) * (1 - δ) * σ2 - δ * σ2 / 4) / (Kδ δ * Real.sqrt σ2 + δ) -
    Real.sqrt (17 * δ) * Real.sqrt σ2 - δ

def hPack (σ2 δ : ℝ) : ℝ := Real.sqrt (17 * δ) * Real.sqrt σ2 + δ

lemma exists_delta_pack {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hgap : (1 - ε) * Real.sqrt ρ < Real.sqrt (ρ * (1 - ρ))) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 20 ∧ 0 ≤ (1 - 7 * δ) * (1 - δ) * (ρ * (1 - ρ)) - δ * (ρ * (1 - ρ)) / 4 ∧
      (1 - ε) * Real.sqrt ρ < gPack (ρ * (1 - ρ)) δ - Real.sqrt (hPack (ρ * (1 - ρ)) δ) := by
  obtain ⟨σ2, hσ2⟩ : ∃ x : ℝ, x = ρ * (1 - ρ) := ⟨_, rfl⟩
  rw [← hσ2] at hgap ⊢
  have hσ2pos : 0 < σ2 := hσ2 ▸ mul_pos hρ0 (by linarith)
  have hσpos : 0 < Real.sqrt σ2 := Real.sqrt_pos.2 hσ2pos
  have hσσ : Real.sqrt σ2 * Real.sqrt σ2 = σ2 := Real.mul_self_sqrt hσ2pos.le
  -- continuity at `δ = 0`
  have hK : ContinuousAt Kδ 0 := by
    have h1 : ContinuousAt (fun δ : ℝ => (1 + δ) ^ 3 / (1 - δ)) 0 := by
      have hn : ContinuousAt (fun δ : ℝ => (1 + δ) ^ 3) 0 := by fun_prop
      have hd : ContinuousAt (fun δ : ℝ => 1 - δ) 0 := by fun_prop
      exact hn.div hd (by norm_num : (1:ℝ) - 0 ≠ 0)
    exact Real.continuous_sqrt.continuousAt.comp h1
  have hK0 : Kδ 0 = 1 := by simp [Kδ]
  have hsq : ContinuousAt (fun δ : ℝ => Real.sqrt (17 * δ)) 0 :=
    Real.continuous_sqrt.continuousAt.comp (by fun_prop)
  have hG : ContinuousAt (gPack σ2) 0 := by
    unfold gPack
    have hden : ContinuousAt (fun δ : ℝ => Kδ δ * Real.sqrt σ2 + δ) 0 :=
      (hK.mul continuousAt_const).add continuousAt_id
    have hden0 : Kδ 0 * Real.sqrt σ2 + 0 ≠ 0 := by rw [hK0]; simp; exact hσpos.ne'
    have hnum : ContinuousAt (fun δ : ℝ => (1 - 7 * δ) * (1 - δ) * σ2 - δ * σ2 / 4) 0 := by
      fun_prop
    exact ((hnum.div hden hden0).sub (hsq.mul continuousAt_const)).sub continuousAt_id
  have hH : ContinuousAt (fun δ => Real.sqrt (hPack σ2 δ)) 0 := by
    unfold hPack
    exact Real.continuous_sqrt.continuousAt.comp ((hsq.mul continuousAt_const).add continuousAt_id)
  have hval : gPack σ2 0 - Real.sqrt (hPack σ2 0) = Real.sqrt σ2 := by
    unfold gPack hPack
    rw [hK0]
    simp only [mul_zero, sub_zero, one_mul, mul_one, add_zero, zero_div, Real.sqrt_zero, zero_mul]
    field_simp
    linarith [Real.sq_sqrt hσ2pos.le]
  have hT : Tendsto (fun δ => gPack σ2 δ - Real.sqrt (hPack σ2 δ)) (𝓝[>] 0) (𝓝 (Real.sqrt σ2)) := by
    rw [← hval]; exact (hG.sub hH).tendsto.mono_left nhdsWithin_le_nhds
  have hN : Tendsto (fun δ : ℝ => (1 - 7 * δ) * (1 - δ) * σ2 - δ * σ2 / 4) (𝓝[>] 0) (𝓝 σ2) := by
    have : Continuous fun δ : ℝ => (1 - 7 * δ) * (1 - δ) * σ2 - δ * σ2 / 4 := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using h
  have hev1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), (1 - ε) * Real.sqrt ρ < gPack σ2 δ - Real.sqrt (hPack σ2 δ) :=
    hT.eventually (lt_mem_nhds hgap)
  have hev2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 ≤ (1 - 7 * δ) * (1 - δ) * σ2 - δ * σ2 / 4 :=
    hN.eventually (le_mem_nhds hσ2pos)
  have hev3 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 / 20 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨δ, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((hev1.and hev2).and hev3).and self_mem_nhdsWithin).exists
  exact ⟨δ, h4, h3, h2, h1⟩

/-- The size bound of the packing route. -/
lemma nrb_card {N : ℕ} (hN1 : 1 ≤ N) {ρ δ σ2 D : ℝ} (hδ0 : 0 ≤ δ) (hσ2 : 0 ≤ σ2) (x : ℕ → ℝ)
    {S : Finset ℕ} (hS : S = (range N).filter fun k => 1 / 2 < ρ + x k) {c : ℕ → ℝ}
    (hc : c = fun k => (if 1 / 2 < ρ + x k then 1 else 0) - (ρ + x k))
    (hc2 : ∑ k ∈ range N, c k ^ 2 ≤ 17 * δ * σ2 * N) (hmean : |∑ k ∈ range N, x k| ≤ D)
    (hD2 : D ≤ δ * N) : |(S.card : ℝ) - ρ * N| ≤ hPack σ2 δ * N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hsNsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  have hsqc : Real.sqrt (17 * δ * σ2 * N) = Real.sqrt (17 * δ) * Real.sqrt σ2 * Real.sqrt N := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hcard : (S.card : ℝ) = ∑ k ∈ range N, (if 1 / 2 < ρ + x k then 1 else 0 : ℝ) := by
    rw [hS, Finset.card_filter]; push_cast; rfl
  have hsplit : (S.card : ℝ) - ρ * N = ∑ k ∈ range N, c k + ∑ k ∈ range N, x k := by
    rw [hcard, hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  have hcs : |∑ k ∈ range N, c k| ≤ Real.sqrt (17 * δ) * Real.sqrt σ2 * N := by
    calc |∑ k ∈ range N, c k| ≤ Real.sqrt N * Real.sqrt (∑ k ∈ range N, c k ^ 2) :=
          abs_sum_le_sqrt_mul_sqrt N c
      _ ≤ Real.sqrt N * Real.sqrt (17 * δ * σ2 * N) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc2) hsN.le
      _ = Real.sqrt (17 * δ) * Real.sqrt σ2 * (Real.sqrt N * Real.sqrt N) := by rw [hsqc]; ring
      _ = Real.sqrt (17 * δ) * Real.sqrt σ2 * N := by rw [hsNsN]
  rw [hsplit]
  unfold hPack
  calc |∑ k ∈ range N, c k + ∑ k ∈ range N, x k| ≤
        |∑ k ∈ range N, c k| + |∑ k ∈ range N, x k| := abs_add_le _ _
    _ ≤ Real.sqrt (17 * δ) * Real.sqrt σ2 * N + δ * N := by linarith
    _ = (Real.sqrt (17 * δ) * Real.sqrt σ2 + δ) * N := by ring

/-- The sets of the packing route: nearest rounding of a sampled vector `x ∈ [-ρ,1-ρ]^N`
satisfying the conclusions of Proposition 6.1 at a large `N`. -/
lemma nearest_rounding_bounds {N : ℕ} (hN1 : 1 ≤ N) {ρ δ σ2 M K : ℝ} (x : ℕ → ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hσ2 : σ2 = ρ * (1 - ρ)) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20)
    (hrange : ∀ k, -ρ ≤ x k ∧ x k ≤ 1 - ρ) (hM1 : (1 - δ) * σ2 ≤ M) (hM2 : M ≤ σ2)
    (hK : K = Kδ δ) (hnum : 0 ≤ (1 - 7 * δ) * (1 - δ) * σ2 - δ * σ2 / 4)
    (hmax : ∀ t : ℝ, ‖∑ k ∈ range N, (x k : ℂ) * e (k * t)‖ ≤ (K * Real.sqrt M + δ) * Real.sqrt N)
    (hen : (1 - 7 * δ) * M - δ * σ2 / 4 ≤ (∑ k ∈ range N, x k ^ 2) / N)
    (hD1 : (K * Real.sqrt M + δ) * Real.sqrt N ≤ δ * σ2 / 4 * N)
    (hD2 : (K * Real.sqrt M + δ) * Real.sqrt N ≤ δ * N) (hρδ : ρ ≤ δ * Real.sqrt N) :
    gPack σ2 δ * Real.sqrt N ≤
        ∫ θ in (0:ℝ)..1, ‖natExpSum ((range N).filter fun k => 1 / 2 < ρ + x k) θ‖ ∧
      |(((range N).filter fun k => 1 / 2 < ρ + x k).card : ℝ) - ρ * N| ≤ hPack σ2 δ * N := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (range N).filter fun k => 1 / 2 < ρ + x k := ⟨_, rfl⟩
  rw [← hS]
  have hσ2pos : 0 < σ2 := hσ2 ▸ mul_pos hρ0 (by linarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hsNsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  have hK0 : 0 ≤ K := hK ▸ Real.sqrt_nonneg _
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (K * Real.sqrt M + δ) * Real.sqrt N := ⟨_, rfl⟩
  rw [← hD] at hmax hD1 hD2
  have hDpos : 0 < D := by rw [hD]; positivity
  have hu : ∀ k, 0 ≤ ρ + x k ∧ ρ + x k ≤ 1 := fun k => by
    constructor <;> linarith [(hrange k).1, (hrange k).2]
  -- the mean
  have hmean : |∑ k ∈ range N, x k| ≤ D := by
    have h0 := hmax 0
    simp only [mul_zero, e_zero, mul_one] at h0
    rwa [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at h0
  -- the rounding defect
  have hdef : ∑ k ∈ range N, (ρ + x k) * (1 - (ρ + x k)) ≤ 17 / 2 * δ * σ2 * N := by
    have h2 : ∑ k ∈ range N, (ρ + x k) * (1 - (ρ + x k)) =
        σ2 * N + (1 - 2 * ρ) * ∑ k ∈ range N, x k - ∑ k ∈ range N, x k ^ 2 := by
      have : ∀ k, (ρ + x k) * (1 - (ρ + x k)) = σ2 + (1 - 2 * ρ) * x k - x k ^ 2 :=
        fun k => by rw [hσ2]; ring
      rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hen' : ((1 - 7 * δ) * M - δ * σ2 / 4) * N ≤ ∑ k ∈ range N, x k ^ 2 := by
      rwa [le_div_iff₀ hNpos] at hen
    have hA : (1 - 2 * ρ) * ∑ k ∈ range N, x k ≤ δ * σ2 / 4 * N := by
      calc (1 - 2 * ρ) * ∑ k ∈ range N, x k ≤ |(1 - 2 * ρ) * ∑ k ∈ range N, x k| := le_abs_self _
        _ = |1 - 2 * ρ| * |∑ k ∈ range N, x k| := abs_mul _ _
        _ ≤ 1 * D := by
            apply mul_le_mul _ hmean (abs_nonneg _) zero_le_one
            rw [abs_le]; constructor <;> linarith
        _ ≤ δ * σ2 / 4 * N := by linarith
    exact defect_aux2 hNpos.le h2 hA hen' (defect_aux hδ0 hδ1 hσ2pos hM1)
  -- the coefficients of `P_S - Q_u`
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun k => (if 1 / 2 < ρ + x k then 1 else 0) - (ρ + x k) :=
    ⟨_, rfl⟩
  have hc2 : ∑ k ∈ range N, c k ^ 2 ≤ 17 * δ * σ2 * N := by
    calc ∑ k ∈ range N, c k ^ 2 ≤ ∑ k ∈ range N, 2 * ((ρ + x k) * (1 - (ρ + x k))) :=
          Finset.sum_le_sum fun k _ => by rw [hc]; exact nearest_sq_le (hu k).1 (hu k).2
      _ = 2 * ∑ k ∈ range N, (ρ + x k) * (1 - (ρ + x k)) := by rw [Finset.mul_sum]
      _ ≤ 17 * δ * σ2 * N := by linarith
  have hsqc : Real.sqrt (17 * δ * σ2 * N) = Real.sqrt (17 * δ) * Real.sqrt σ2 * Real.sqrt N := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hPS : ∀ θ : ℝ, natExpSum S θ =
      ∑ k ∈ range N, (((if 1 / 2 < ρ + x k then 1 else 0 : ℝ)) : ℂ) * e (k * θ) := by
    intro θ
    unfold natExpSum
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  obtain ⟨Qu, hQu⟩ : ∃ f : ℝ → ℂ, f = fun θ => ∑ k ∈ range N, ((ρ + x k : ℝ) : ℂ) * e (k * θ) :=
    ⟨_, rfl⟩
  obtain ⟨Qx, hQx⟩ : ∃ f : ℝ → ℂ, f = fun θ => ∑ k ∈ range N, (x k : ℂ) * e (k * θ) := ⟨_, rfl⟩
  have hcontQu : Continuous Qu := by
    rw [hQu]; exact continuous_finsetSum _ fun _ _ => continuous_const.mul
      (continuous_e.comp (continuous_const.mul continuous_id))
  have hcontQx : Continuous Qx := by
    rw [hQx]; exact continuous_finsetSum _ fun _ _ => continuous_const.mul
      (continuous_e.comp (continuous_const.mul continuous_id))
  have hdiff : ∀ θ, natExpSum S θ - Qu θ = ∑ k ∈ range N, ((c k : ℝ) : ℂ) * e (k * θ) := by
    intro θ
    rw [hPS, hQu, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc]; push_cast; ring
  -- `∫ |P_S - Q_u| ≤ √(17δσ²N)`
  have hL2 : ∫ θ in (0:ℝ)..1, ‖natExpSum S θ - Qu θ‖ ≤
      Real.sqrt (17 * δ) * Real.sqrt σ2 * Real.sqrt N := by
    simp_rw [hdiff]
    refine (integral_norm_natPoly_le N _).trans ?_
    rw [← hsqc]
    apply Real.sqrt_le_sqrt
    simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hc2
  -- `∫ |Q_u| ≥ ((1-7δ)M - δσ²/4) N / D - ρ`
  have hQu1 : ((1 - 7 * δ) * M - δ * σ2 / 4) * N - ρ * D ≤ D * ∫ θ in (0:ℝ)..1, ‖Qu θ‖ := by
    have horth : ∫ θ in (0:ℝ)..1, Qu θ * (starRingEnd ℂ) (Qx θ) =
        ((∑ k ∈ range N, (ρ + x k) * x k : ℝ) : ℂ) := by
      rw [hQu, hQx, integral_natPoly_mul_conj]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.conj_ofReal]
    have hsum : ((1 - 7 * δ) * M - δ * σ2 / 4) * N - ρ * D ≤ ∑ k ∈ range N, (ρ + x k) * x k := by
      have h1 : ∑ k ∈ range N, (ρ + x k) * x k = ρ * ∑ k ∈ range N, x k + ∑ k ∈ range N, x k ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h2 : -(ρ * D) ≤ ρ * ∑ k ∈ range N, x k := by
        have := neg_abs_le (∑ k ∈ range N, x k)
        nlinarith
      have hen' : ((1 - 7 * δ) * M - δ * σ2 / 4) * N ≤ ∑ k ∈ range N, x k ^ 2 := by
        rwa [le_div_iff₀ hNpos] at hen
      linarith
    calc ((1 - 7 * δ) * M - δ * σ2 / 4) * N - ρ * D ≤ ∑ k ∈ range N, (ρ + x k) * x k := hsum
      _ ≤ ‖((∑ k ∈ range N, (ρ + x k) * x k : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real]; exact le_abs_self _
      _ = ‖∫ θ in (0:ℝ)..1, Qu θ * (starRingEnd ℂ) (Qx θ)‖ := by rw [horth]
      _ ≤ ∫ θ in (0:ℝ)..1, ‖Qu θ * (starRingEnd ℂ) (Qx θ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ θ in (0:ℝ)..1, D * ‖Qu θ‖ := by
          apply intervalIntegral.integral_mono_on zero_le_one
            ((hcontQu.mul (Complex.continuous_conj.comp hcontQx)).norm.intervalIntegrable _ _)
            ((continuous_const.mul hcontQu.norm).intervalIntegrable _ _)
          intro θ _
          show ‖Qu θ * (starRingEnd ℂ) (Qx θ)‖ ≤ D * ‖Qu θ‖
          rw [norm_mul, Complex.norm_conj, mul_comm]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          have := hmax θ; rw [hQx]; exact this
      _ = D * ∫ θ in (0:ℝ)..1, ‖Qu θ‖ := intervalIntegral.integral_const_mul _ _
  -- lower bound for `∫|Q_u|` in terms of `gPack`
  have hQu2 : (((1 - 7 * δ) * (1 - δ) * σ2 - δ * σ2 / 4) / (Kδ δ * Real.sqrt σ2 + δ) - δ) *
      Real.sqrt N ≤ ∫ θ in (0:ℝ)..1, ‖Qu θ‖ := by
    have hratio : ((1 - 7 * δ) * (1 - δ) * σ2 - δ * σ2 / 4) / (Kδ δ * Real.sqrt σ2 + δ) ≤
        ((1 - 7 * δ) * M - δ * σ2 / 4) / (K * Real.sqrt M + δ) := by
      rw [← hK]
      apply div_le_div₀ (by nlinarith) _ (by positivity)
      · have := Real.sqrt_le_sqrt hM2
        nlinarith
      · nlinarith
    have h1 : ((1 - 7 * δ) * M - δ * σ2 / 4) / (K * Real.sqrt M + δ) * Real.sqrt N - ρ ≤
        ∫ θ in (0:ℝ)..1, ‖Qu θ‖ := by
      have hpos : 0 < K * Real.sqrt M + δ := by positivity
      have key : ((1 - 7 * δ) * M - δ * σ2 / 4) / (K * Real.sqrt M + δ) * Real.sqrt N * D =
          ((1 - 7 * δ) * M - δ * σ2 / 4) * N := by
        rw [hD]
        calc ((1 - 7 * δ) * M - δ * σ2 / 4) / (K * Real.sqrt M + δ) * Real.sqrt N *
              ((K * Real.sqrt M + δ) * Real.sqrt N)
            = ((1 - 7 * δ) * M - δ * σ2 / 4) * (Real.sqrt N * Real.sqrt N) := by
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hpos.ne']; ring
          _ = ((1 - 7 * δ) * M - δ * σ2 / 4) * N := by rw [hsNsN]
      have hmul : (((1 - 7 * δ) * M - δ * σ2 / 4) / (K * Real.sqrt M + δ) * Real.sqrt N - ρ) * D ≤
          (∫ θ in (0:ℝ)..1, ‖Qu θ‖) * D := by
        rw [sub_mul, key, mul_comm _ D]; linarith [hQu1]
      exact le_of_mul_le_mul_right hmul hDpos
    have h2 := mul_le_mul_of_nonneg_right hratio hsN.le
    nlinarith
  refine ⟨?_, nrb_card hN1 hδ0.le hσ2pos.le x hS hc hc2 hmean hD2⟩
  · -- `∫|P_S| ≥ gPack √N`
    have htri : ∫ θ in (0:ℝ)..1, ‖Qu θ‖ ≤
        (∫ θ in (0:ℝ)..1, ‖natExpSum S θ‖) + ∫ θ in (0:ℝ)..1, ‖natExpSum S θ - Qu θ‖ := by
      have hcS := continuous_natExpSum S
      have hi1 : IntervalIntegrable (fun θ => ‖natExpSum S θ‖) MeasureTheory.volume 0 1 :=
        hcS.norm.intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ => ‖natExpSum S θ - Qu θ‖) MeasureTheory.volume 0 1 :=
        (hcS.sub hcontQu).norm.intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hi1 hi2]
      apply intervalIntegral.integral_mono_on zero_le_one (hcontQu.norm.intervalIntegrable _ _)
        (hi1.add hi2)
      intro θ _
      show ‖Qu θ‖ ≤ ‖natExpSum S θ‖ + ‖natExpSum S θ - Qu θ‖
      calc ‖Qu θ‖ = ‖natExpSum S θ - (natExpSum S θ - Qu θ)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    unfold gPack
    nlinarith [hQu2, hL2, htri]
/-- **Theorem 1.1 assuming only Lemma 3.2**: for every `ε ∈ (0,1]`, eventually `β_n > 1 - ε`. -/
theorem eventually_beta_gt_of_packing (hP : AMM.PackingLemma) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : ∀ᶠ n : ℕ in atTop, 1 - ε < beta n := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ε / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; positivity
  have hρ1 : ρ < 1 := by rw [hρdef]; linarith
  have hgap : (1 - ε) * Real.sqrt ρ < Real.sqrt (ρ * (1 - ρ)) := by
    have h1 : 1 - ρ ≤ Real.sqrt (1 - ρ) := by
      have h0 : 0 ≤ 1 - ρ := by linarith
      calc 1 - ρ = Real.sqrt (1 - ρ) * Real.sqrt (1 - ρ) := (Real.mul_self_sqrt h0).symm
        _ ≤ Real.sqrt (1 - ρ) * 1 :=
            mul_le_mul_of_nonneg_left (by rw [Real.sqrt_le_one]; linarith) (Real.sqrt_nonneg _)
        _ = _ := mul_one _
    have hsρ := Real.sqrt_pos.2 hρ0
    rw [Real.sqrt_mul hρ0.le]
    nlinarith
  obtain ⟨δ, hδ0, hδ1, hnum, hδgap⟩ := exists_delta_pack hρ0 hρ1 hgap
  obtain ⟨ι, hι, ⟨F⟩⟩ := exists_auxPoly hρ0 hρ1 hδ0 hδ1
  obtain ⟨X, hXrange, hXmax, hXen⟩ := sampling hP hρ0 hρ1 hδ0 hδ1 F
  have hσ2pos : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
  refine eventually_beta_gt_of_sets hρ0 hρ1 (b := hPack (ρ * (1 - ρ)) δ)
    (by unfold hPack; positivity) hε0.le hε1 hδgap ?_
  have hev1 := hXmax δ hδ0
  have hev2 := hXen (δ * (ρ * (1 - ρ)) / 4) (by positivity)
  have hsqrt_tend : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = Kδ δ * Real.sqrt F.M + δ := ⟨_, rfl⟩
  have hc0pos : 0 < c0 := by
    rw [hc0]; exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hδ0
  have hev3 : ∀ᶠ N : ℕ in atTop,
      max (c0 / (δ * (ρ * (1 - ρ)) / 4)) (max (c0 / δ) (ρ / δ)) ≤ Real.sqrt N :=
    hsqrt_tend.eventually_ge_atTop _
  filter_upwards [hev1, hev2, hev3, eventually_ge_atTop 1] with N hmax hen hsq hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hsNsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  have hgen : ∀ q : ℝ, 0 < q → c0 / q ≤ Real.sqrt N → c0 * Real.sqrt N ≤ q * N := by
    intro q hq h
    rw [div_le_iff₀ hq] at h
    calc c0 * Real.sqrt N ≤ (Real.sqrt N * q) * Real.sqrt N :=
          mul_le_mul_of_nonneg_right h hsN.le
      _ = q * (Real.sqrt N * Real.sqrt N) := by ring
      _ = q * N := by rw [hsNsN]
  have hD1 : (Kδ δ * Real.sqrt F.M + δ) * Real.sqrt N ≤ δ * (ρ * (1 - ρ)) / 4 * N := by
    rw [← hc0]; exact hgen _ (by positivity) ((le_max_left _ _).trans hsq)
  have hD2 : (Kδ δ * Real.sqrt F.M + δ) * Real.sqrt N ≤ δ * N := by
    rw [← hc0]; exact hgen _ hδ0 (((le_max_left _ _).trans (le_max_right _ _)).trans hsq)
  have hρδ : ρ ≤ δ * Real.sqrt N := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hsq
    rw [div_le_iff₀ hδ0] at h; linarith
  exact ⟨_, Finset.filter_subset _ _, nearest_rounding_bounds hN1 (X N) hρ0 hρ1 rfl hδ0 hδ1
    (hXrange N) F.M_lower F.M_upper rfl hnum hmax hen hD1 hD2 hρδ⟩

/-- **Theorem 1.1 assuming only Lemma 3.2 (packing)**: `lim β_n = 1`. -/
theorem beta_tendsto_one_of_packing (hP : AMM.PackingLemma) : Tendsto beta atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < min ε 1 / 2 := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (eventually_beta_gt_of_packing hP hε' (by linarith [min_le_right ε 1]))
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := hn₀ n hn
  have h2 := beta_le_one n
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_left ε 1]

end BourgainL1
