import BourgainL1.Statements

/-!
# Section 2: from biased flatness to `L¹` norms

We prove `beta_tendsto_one_of_biasedFlatness : BiasedFlatness → Tendsto beta atTop (𝓝 1)`,
following the proof of Theorem 1.1 assuming Theorem 1.2 in Section 2 of the paper.
-/

open Complex Real MeasureTheory intervalIntegral Finset Filter Topology

noncomputable section

namespace BourgainL1

/-! ### Upper bound `β_n ≤ 1` -/

lemma normalizedL1Norm_nonneg (S : Finset ℤ) : 0 ≤ normalizedL1Norm S :=
  div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _)
    (Real.sqrt_nonneg _)

lemma normalizedL1Norm_le_one (S : Finset ℤ) : normalizedL1Norm S ≤ 1 := by
  unfold normalizedL1Norm
  rcases Nat.eq_zero_or_pos S.card with h | h
  · simp [h]
  · have hpos : 0 < Real.sqrt S.card := Real.sqrt_pos.2 (by exact_mod_cast h)
    rw [div_le_one hpos]
    exact integral_norm_expSum_le_sqrt S

lemma bddAbove_normalizedL1Norm (n : ℕ) :
    BddAbove (Set.range fun S : {S : Finset ℤ // S.card = n} => normalizedL1Norm S.1) :=
  ⟨1, by rintro _ ⟨S, rfl⟩; exact normalizedL1Norm_le_one _⟩

instance (n : ℕ) : Nonempty {S : Finset ℤ // S.card = n} :=
  ⟨⟨(Finset.range n).image (Nat.cast : ℕ → ℤ), by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]⟩⟩

lemma beta_le_one (n : ℕ) : beta n ≤ 1 :=
  ciSup_le fun S => normalizedL1Norm_le_one S.1

lemma le_beta (S : Finset ℤ) : normalizedL1Norm S ≤ beta S.card :=
  le_ciSup (f := fun S' : {S' : Finset ℤ // S'.card = S.card} => normalizedL1Norm S'.1)
    (bddAbove_normalizedL1Norm S.card) ⟨S, rfl⟩

/-! ### Exponential sums over subsets of `ℕ` -/

/-- `∑_{k∈S} e(kθ)` for `S ⊂ ℕ`. -/
def natExpSum (S : Finset ℕ) (θ : ℝ) : ℂ := ∑ k ∈ S, e (k * θ)

lemma continuous_natExpSum (S : Finset ℕ) : Continuous (natExpSum S) :=
  continuous_finsetSum _ fun _ _ => continuous_e.comp (continuous_const.mul continuous_id)

lemma expSum_image_cast (S : Finset ℕ) (θ : ℝ) :
    expSum (S.image (Nat.cast : ℕ → ℤ)) θ = natExpSum S θ := by
  unfold expSum natExpSum
  rw [Finset.sum_image fun x _ y _ h => Nat.cast_injective h]
  simp

lemma card_image_cast (S : Finset ℕ) : (S.image (Nat.cast : ℕ → ℤ)).card = S.card :=
  Finset.card_image_of_injective _ Nat.cast_injective

lemma integral_norm_natExpSum_le_sqrt (T : Finset ℕ) :
    ∫ θ in (0:ℝ)..1, ‖natExpSum T θ‖ ≤ Real.sqrt T.card := by
  have := integral_norm_expSum_le_sqrt (T.image (Nat.cast : ℕ → ℤ))
  simpa [expSum_image_cast, card_image_cast] using this

lemma natExpSum_union {S T : Finset ℕ} (h : Disjoint S T) (θ : ℝ) :
    natExpSum (S ∪ T) θ = natExpSum S θ + natExpSum T θ := by
  unfold natExpSum; rw [Finset.sum_union h]

lemma natExpSum_sdiff {S T : Finset ℕ} (h : T ⊆ S) (θ : ℝ) :
    natExpSum (S \ T) θ = natExpSum S θ - natExpSum T θ := by
  unfold natExpSum; rw [Finset.sum_sdiff_eq_sub h]

/-- Orthogonality for polynomials supported on `{0,…,N-1}`. -/
lemma integral_natPoly_mul_conj (N : ℕ) (a b : ℕ → ℂ) :
    ∫ θ in (0:ℝ)..1, (∑ k ∈ range N, a k * e (k * θ)) *
        (starRingEnd ℂ) (∑ k ∈ range N, b k * e (k * θ)) = ∑ k ∈ range N, a k * (starRingEnd ℂ) (b k) := by
  have himg : ∀ (c : ℕ → ℂ) (θ : ℝ), ∑ k ∈ range N, c k * e (k * θ)
      = ∑ s ∈ (range N).image (Nat.cast : ℕ → ℤ), c s.toNat * e (s * θ) := by
    intro c θ
    rw [Finset.sum_image fun x _ y _ h => Nat.cast_injective h]
    simp
  simp_rw [himg a, himg b]
  rw [integral_trigPoly_mul_conj, Finset.inter_self,
    Finset.sum_image fun x _ y _ h => Nat.cast_injective h]
  simp

/-- The balanced sum is the polynomial with coefficients `1_S(k) - ρ`. -/
lemma integral_natExpSum_mul_conj_balancedSum {N : ℕ} {S : Finset ℕ} (hS : S ⊆ range N) (ρ : ℝ) :
    ∫ θ in (0:ℝ)..1, natExpSum S θ * (starRingEnd ℂ) (balancedSum N S ρ θ) = S.card * (1 - ρ) := by
  have h1 : ∀ θ, natExpSum S θ = ∑ k ∈ range N, ((if k ∈ S then 1 else 0 : ℝ) : ℂ) * e (k * θ) := by
    intro θ
    unfold natExpSum
    have : ∀ k, ((if k ∈ S then 1 else 0 : ℝ) : ℂ) * e (k * θ) = if k ∈ S then e (k * θ) else 0 := by
      intro k; split_ifs <;> simp
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]
  simp_rw [h1]
  unfold balancedSum
  rw [integral_natPoly_mul_conj]
  simp only [Complex.conj_ofReal]
  rw [← Finset.sum_subset hS (f := fun k => ((if k ∈ S then 1 else 0 : ℝ) : ℂ) *
    (((if k ∈ S then 1 else 0 : ℝ) - ρ : ℝ) : ℂ))]
  · rw [Finset.sum_congr rfl (g := fun _ => ((1 - ρ : ℝ) : ℂ))]
    · simp; ring
    · intro k hk; simp [hk]
  · intro k _ hk; simp [hk]

/-- If `‖R‖_∞ ≤ E` then `∫ |P_S| ≥ |S|(1-ρ)/E`. -/
lemma card_mul_le_of_balanced {N : ℕ} {S : Finset ℕ} (hS : S ⊆ range N) (ρ E : ℝ)
    (hE : ∀ t, ‖balancedSum N S ρ t‖ ≤ E) :
    S.card * (1 - ρ) ≤ E * ∫ θ in (0:ℝ)..1, ‖natExpSum S θ‖ := by
  have h := integral_natExpSum_mul_conj_balancedSum hS ρ
  have hcont : Continuous fun θ => natExpSum S θ * (starRingEnd ℂ) (balancedSum N S ρ θ) := by
    refine (continuous_natExpSum S).mul (Complex.continuous_conj.comp ?_)
    unfold balancedSum
    exact continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  calc (S.card : ℝ) * (1 - ρ) ≤ ‖((S.card : ℂ) * (1 - ρ))‖ := by
        rw [show ((S.card : ℂ) * (1 - ρ)) = (((S.card : ℝ) * (1 - ρ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real]
        exact le_abs_self _
    _ = ‖∫ θ in (0:ℝ)..1, natExpSum S θ * (starRingEnd ℂ) (balancedSum N S ρ θ)‖ := by rw [h]
    _ ≤ ∫ θ in (0:ℝ)..1, ‖natExpSum S θ * (starRingEnd ℂ) (balancedSum N S ρ θ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ θ in (0:ℝ)..1, E * ‖natExpSum S θ‖ := by
        apply intervalIntegral.integral_mono_on zero_le_one (hcont.norm.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_natExpSum S).norm).intervalIntegrable _ _)
        intro θ _
        rw [norm_mul, Complex.norm_conj, mul_comm]
        exact mul_le_mul_of_nonneg_right (hE θ) (norm_nonneg _)
    _ = E * ∫ θ in (0:ℝ)..1, ‖natExpSum S θ‖ := intervalIntegral.integral_const_mul _ _

lemma balancedSum_zero (N : ℕ) {S : Finset ℕ} (hS : S ⊆ range N) (ρ : ℝ) :
    balancedSum N S ρ 0 = ((S.card - ρ * N : ℝ) : ℂ) := by
  unfold balancedSum
  simp only [mul_zero, e_zero, mul_one]
  rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]
  simp [mul_comm]

/-- Adjusting the size: from `S ⊂ {0,…,N-1}` and `n ≤ N` we get `S' ⊂ {0,…,N-1}` with `|S'| = n`
and `∫|P_{S'}| ≥ ∫|P_S| - √| n - |S| |`. -/
lemma exists_card_eq_integral_ge {N n : ℕ} {S : Finset ℕ} (hS : S ⊆ range N) (hn : n ≤ N) :
    ∃ S' : Finset ℕ, S'.card = n ∧
      (∫ θ in (0:ℝ)..1, ‖natExpSum S θ‖) - Real.sqrt |(n : ℝ) - S.card|
        ≤ ∫ θ in (0:ℝ)..1, ‖natExpSum S' θ‖ := by
  have key : ∀ (T : Finset ℕ) (f : ℝ → ℂ), Continuous f →
      (∀ θ, ‖natExpSum S θ‖ ≤ ‖f θ‖ + ‖natExpSum T θ‖) →
      (∫ θ in (0:ℝ)..1, ‖natExpSum S θ‖) - Real.sqrt T.card ≤ ∫ θ in (0:ℝ)..1, ‖f θ‖ := by
    intro T f hf hle
    have h1 : ∫ θ in (0:ℝ)..1, ‖natExpSum S θ‖ ≤
        ∫ θ in (0:ℝ)..1, (‖f θ‖ + ‖natExpSum T θ‖) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((continuous_natExpSum S).norm.intervalIntegrable _ _)
        ((hf.norm.add (continuous_natExpSum T).norm).intervalIntegrable _ _) fun θ _ => hle θ
    rw [intervalIntegral.integral_add (hf.norm.intervalIntegrable _ _)
      ((continuous_natExpSum T).norm.intervalIntegrable _ _)] at h1
    linarith [integral_norm_natExpSum_le_sqrt T]
  rcases le_total S.card n with hle | hle
  · -- add `n - |S|` elements of `{0,…,N-1} ∖ S`
    have hcard : n - S.card ≤ (range N \ S).card := by
      rw [Finset.card_sdiff_of_subset hS, Finset.card_range]; omega
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcard
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]; intro x hx hxT; exact (Finset.mem_sdiff.1 (hT hxT)).2 hx
    refine ⟨S ∪ T, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hTc]; omega
    · have hT' : (T.card : ℝ) = |(n : ℝ) - S.card| := by
        rw [hTc, abs_of_nonneg (by exact_mod_cast (sub_nonneg.2 (by exact_mod_cast hle) : (0:ℤ) ≤ (n:ℤ) - S.card) )]
        push_cast [hle]; ring
      rw [← hT']
      refine key T _ (continuous_natExpSum _) fun θ => ?_
      rw [natExpSum_union hdisj]
      calc ‖natExpSum S θ‖ = ‖(natExpSum S θ + natExpSum T θ) - natExpSum T θ‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
  · -- delete `|S| - n` elements of `S`
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show S.card - n ≤ S.card by omega)
    refine ⟨S \ T, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hT, hTc]; omega
    · have hT' : (T.card : ℝ) = |(n : ℝ) - S.card| := by
        rw [hTc, abs_sub_comm, abs_of_nonneg (by exact_mod_cast (sub_nonneg.2 (by exact_mod_cast hle) : (0:ℤ) ≤ (S.card:ℤ) - n))]
        push_cast [hle]; ring
      rw [← hT']
      refine key T _ (continuous_natExpSum _) fun θ => ?_
      rw [natExpSum_sdiff hT]
      calc ‖natExpSum S θ‖ = ‖(natExpSum S θ - natExpSum T θ) + natExpSum T θ‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _

/-! ### The lower bound -/

/-- Elementary inequality used for the choice `ρ = η = ε/8`. -/
lemma sqrt_one_sub_div_ge {ρ η : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) :
    1 - ρ - η ≤ Real.sqrt (1 - ρ) / (1 + η) := by
  have h1 : 1 - ρ ≤ Real.sqrt (1 - ρ) := by
    have h0 : 0 ≤ 1 - ρ := by linarith
    calc 1 - ρ = Real.sqrt (1 - ρ) * Real.sqrt (1 - ρ) := (Real.mul_self_sqrt h0).symm
      _ ≤ Real.sqrt (1 - ρ) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          rw [Real.sqrt_le_one]; linarith
      _ = _ := mul_one _
  rw [le_div_iff₀ (by linarith)]
  nlinarith [Real.sqrt_nonneg (1 - ρ)]

/-- Main estimate of Section 2: under biased flatness, for every `ε ∈ (0,1]`, eventually
`β_n > 1 - ε`. -/
theorem eventually_beta_gt_of_biasedFlatness (hB : BiasedFlatness) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : ∀ᶠ n : ℕ in atTop, 1 - ε < beta n := by
  set ρ : ℝ := ε / 8 with hρdef
  set η : ℝ := ε / 8 with hηdef
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by linarith
  obtain ⟨N₀, hN₀⟩ := hB ρ hρ0 hρ1 η (by positivity)
  set c : ℝ := (1 + η) * Real.sqrt (ρ * (1 - ρ)) with hcdef
  have hc0 : 0 < c := by
    have : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
    positivity
  set κ : ℝ := 3 * ε * Real.sqrt ρ / 4 with hκdef
  have hκ0 : 0 < κ := by positivity
  -- threshold on `s = √N`
  set s₀ : ℝ := max 1 (max (4 / κ) ((2 * Real.sqrt (c + 1) / κ) ^ 2)) with hs₀def
  -- the key real inequality
  have hreal : ∀ s : ℝ, s₀ < s →
      (1 - ε) * Real.sqrt (ρ * s ^ 2 + 1) < (ρ * s - c) * (1 - ρ) / c - Real.sqrt (c * s + 1) := by
    intro s hs
    have hs1 : 1 < s := lt_of_le_of_lt (le_max_left _ _) hs
    have hs4 : 4 / κ < s := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs
    have hs5 : (2 * Real.sqrt (c + 1) / κ) ^ 2 < s :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs
    have hs0 : 0 < s := by linarith
    -- `√(c s + 1) ≤ √(c+1) √s`
    have hA : Real.sqrt (c * s + 1) ≤ Real.sqrt (c + 1) * Real.sqrt s := by
      rw [← Real.sqrt_mul (by linarith)]
      apply Real.sqrt_le_sqrt; nlinarith
    -- `√(ρ s² + 1) ≤ √ρ s + 1`
    have hB' : Real.sqrt (ρ * s ^ 2 + 1) ≤ Real.sqrt ρ * s + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      have := Real.sq_sqrt hρ0.le
      nlinarith [Real.sqrt_nonneg ρ]
    -- `ρ(1-ρ)/c ≥ √ρ (1 - ε/4)`
    have hC : Real.sqrt ρ * (1 - ε / 4) ≤ ρ * (1 - ρ) / c := by
      have hsq : ρ * (1 - ρ) / c = Real.sqrt ρ * (Real.sqrt (1 - ρ) / (1 + η)) := by
        rw [div_eq_iff hc0.ne', hcdef, Real.sqrt_mul hρ0.le]
        have h1 : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ0.le
        have h2 : Real.sqrt (1 - ρ) * Real.sqrt (1 - ρ) = 1 - ρ := Real.mul_self_sqrt (by linarith)
        have hη1 : (1 + η) ≠ 0 := by positivity
        calc ρ * (1 - ρ) = (Real.sqrt ρ * Real.sqrt ρ) * (Real.sqrt (1 - ρ) * Real.sqrt (1 - ρ)) := by
              rw [h1, h2]
          _ = _ := by field_simp
      rw [hsq]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      have := sqrt_one_sub_div_ge hρ0.le hρ1.le (show 0 ≤ η by positivity)
      linarith
    -- `κ s > 2 + √(c+1) √s`
    have hD : 2 + Real.sqrt (c + 1) * Real.sqrt s < κ * s := by
      have hsqs : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
      have h1 : 2 < κ * s / 2 := by
        rw [div_lt_iff₀ hκ0] at hs4; linarith
      have h2 : Real.sqrt (c + 1) * Real.sqrt s ≤ κ * s / 2 := by
        have hss : 2 * Real.sqrt (c + 1) / κ < Real.sqrt s := by
          rw [← Real.sqrt_sq (show 0 ≤ 2 * Real.sqrt (c + 1) / κ by positivity)]
          exact Real.sqrt_lt_sqrt (by positivity) hs5
        rw [div_lt_iff₀ hκ0] at hss
        nlinarith [Real.sqrt_nonneg s, Real.sqrt_nonneg (c + 1)]
      linarith
    -- combine
    have hE1 : (ρ * s - c) * (1 - ρ) / c = s * (ρ * (1 - ρ) / c) - (1 - ρ) := by
      field_simp
    rw [hE1]
    have hsρ := Real.sqrt_nonneg ρ
    have : (1 - ε) * Real.sqrt (ρ * s ^ 2 + 1) ≤ (1 - ε) * (Real.sqrt ρ * s + 1) :=
      mul_le_mul_of_nonneg_left hB' (by linarith)
    have hκs : κ * s = s * (Real.sqrt ρ * (3 * ε / 4)) := by rw [hκdef]; ring
    nlinarith [mul_le_mul_of_nonneg_left hC hs0.le]
  -- now the eventual statement in `n`
  have hNtend : Tendsto (fun n : ℕ => ⌊(n : ℝ) / ρ⌋₊) atTop atTop :=
    (tendsto_nat_floor_atTop).comp ((tendsto_natCast_atTop_atTop).atTop_div_const hρ0)
  have hev : ∀ᶠ n : ℕ in atTop, max N₀ (max 1 (⌈s₀ ^ 2⌉₊ + 1)) ≤ ⌊(n : ℝ) / ρ⌋₊ :=
    hNtend.eventually_ge_atTop _
  have hev2 : ∀ᶠ n : ℕ in atTop, (⌈(1 - ρ)⁻¹⌉₊ + 1 : ℕ) ≤ ⌊(n : ℝ) / ρ⌋₊ :=
    hNtend.eventually_ge_atTop _
  filter_upwards [hev, hev2] with n hn hn2
  set N := ⌊(n : ℝ) / ρ⌋₊ with hNdef
  have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans hn
  have hN1 : 1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hNs : ⌈s₀ ^ 2⌉₊ + 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  -- `ρ N ≤ n < ρ N + ρ`
  have hfl1 : (N : ℝ) ≤ n / ρ := Nat.floor_le (by positivity)
  have hfl2 : (n : ℝ) / ρ < N + 1 := Nat.lt_floor_add_one _
  have hρN : ρ * N ≤ n := by rw [le_div_iff₀ hρ0] at hfl1; linarith
  have hnρN : (n : ℝ) < ρ * N + ρ := by rw [div_lt_iff₀ hρ0] at hfl2; linarith
  -- `n ≤ N`
  have hnN : n ≤ N := by
    have h1 : ((⌈(1 - ρ)⁻¹⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hn2
    have h2 : (1 - ρ)⁻¹ ≤ ⌈(1 - ρ)⁻¹⌉₊ := Nat.le_ceil _
    have h3 : 1 / (1 - ρ) < N := by push_cast at h1; rw [one_div]; linarith
    rw [div_lt_iff₀ (by linarith)] at h3
    have : (n : ℝ) < N + 1 := by nlinarith
    exact_mod_cast (show (n : ℝ) ≤ N by
      have : (n : ℝ) < ρ * N + ρ := hnρN
      nlinarith)
  -- the set from biased flatness
  obtain ⟨S, hSsub, hSbound⟩ := hN₀ N hNN₀
  set s : ℝ := Real.sqrt N with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hN1)
  have hss : s * s = N := Real.mul_self_sqrt (by positivity)
  have hss2 : s ^ 2 = N := by rw [sq]; exact hss
  have hss₀ : s₀ < s := by
    have h1 : s₀ ^ 2 < N := by
      have := Nat.le_ceil (s₀ ^ 2)
      have h2 : ((⌈s₀ ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNs
      push_cast at h2; linarith
    have hs₀0 : 0 ≤ s₀ := le_trans zero_le_one (le_max_left _ _)
    rw [hsdef, ← Real.sqrt_sq hs₀0]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  set E : ℝ := (1 + η) * Real.sqrt (ρ * (1 - ρ) * N) with hEdef
  have hEcs : E = c * s := by
    rw [hEdef, hcdef, hsdef, Real.sqrt_mul (mul_pos hρ0 (by linarith)).le]; ring
  have hE0 : 0 < E := by rw [hEcs]; positivity
  -- `|S| ≥ ρN - E`
  have hcardS : ρ * N - E ≤ S.card := by
    have h0 := hSbound 0
    rw [balancedSum_zero N hSsub, Complex.norm_real, Real.norm_eq_abs] at h0
    have := neg_abs_le ((S.card : ℝ) - ρ * N)
    linarith
  have hcardS' : (S.card : ℝ) ≤ ρ * N + E := by
    have h0 := hSbound 0
    rw [balancedSum_zero N hSsub, Complex.norm_real, Real.norm_eq_abs] at h0
    have := le_abs_self ((S.card : ℝ) - ρ * N)
    linarith
  -- `∫|P_S| ≥ |S|(1-ρ)/E`
  have hL1 := card_mul_le_of_balanced hSsub ρ E hSbound
  -- adjust the size to `n`
  obtain ⟨S', hS'card, hS'int⟩ := exists_card_eq_integral_ge hSsub hnN
  have hm : |(n : ℝ) - S.card| ≤ E + 1 := by
    rw [abs_le]; constructor <;> linarith
  have hsqrtm : Real.sqrt |(n : ℝ) - S.card| ≤ Real.sqrt (c * s + 1) := by
    rw [← hEcs]; exact Real.sqrt_le_sqrt hm
  -- lower bound on `∫|P_{S'}|`
  have hlow : (ρ * s - c) * (1 - ρ) / c - Real.sqrt (c * s + 1) ≤
      ∫ θ in (0:ℝ)..1, ‖natExpSum S' θ‖ := by
    have h1 : (ρ * s - c) * (1 - ρ) / c ≤ ∫ θ in (0:ℝ)..1, ‖natExpSum S θ‖ := by
      have h2 : (ρ * s - c) * (1 - ρ) / c = (ρ * N - E) * (1 - ρ) / E := by
        rw [hEcs, ← hss]; field_simp
      rw [h2, div_le_iff₀ hE0]
      have : (ρ * N - E) * (1 - ρ) ≤ S.card * (1 - ρ) :=
        mul_le_mul_of_nonneg_right hcardS (by linarith)
      linarith
    linarith
  -- conclude
  have hn0 : 0 < (n : ℝ) := by
    have : 0 < ρ * N := by positivity
    linarith
  have hgoal : 1 - ε < normalizedL1Norm (S'.image (Nat.cast : ℕ → ℤ)) := by
    unfold normalizedL1Norm
    simp_rw [expSum_image_cast, card_image_cast, hS'card]
    rw [lt_div_iff₀ (Real.sqrt_pos.2 hn0)]
    have hsqn : Real.sqrt n ≤ Real.sqrt (ρ * s ^ 2 + 1) := by
      apply Real.sqrt_le_sqrt; rw [hss2]; linarith
    have hkey := hreal s hss₀
    have h1ε : 0 ≤ 1 - ε := by linarith
    calc (1 - ε) * Real.sqrt n ≤ (1 - ε) * Real.sqrt (ρ * s ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left hsqn h1ε
      _ < _ := hkey
      _ ≤ _ := hlow
  calc 1 - ε < normalizedL1Norm (S'.image (Nat.cast : ℕ → ℤ)) := hgoal
    _ ≤ beta (S'.image (Nat.cast : ℕ → ℤ)).card := le_beta _
    _ = beta n := by rw [card_image_cast, hS'card]

/-- **Section 2: Theorem 1.2 implies Theorem 1.1.** -/
theorem beta_tendsto_one_of_biasedFlatness (hB : BiasedFlatness) :
    Tendsto beta atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < min ε 1 / 2 := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (eventually_beta_gt_of_biasedFlatness hB hε' (by linarith [min_le_right ε 1]))
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := hn₀ n hn
  have h2 := beta_le_one n
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_left ε 1]

/-- There is no `ε > 0` with `‖X_S‖_{L¹} ≤ 1 - ε` for all finite `S ⊂ ℤ` with `|S| ≥ 2`. -/
theorem not_exists_uniform_bound_of_tendsto (h : Tendsto beta atTop (𝓝 1)) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ S : Finset ℤ, 2 ≤ S.card → normalizedL1Norm S ≤ 1 - ε := by
  rintro ⟨ε, hε, hS⟩
  have hev : ∀ᶠ n : ℕ in atTop, 1 - ε < beta n := h.eventually (lt_mem_nhds (by linarith))
  obtain ⟨n, hn, hn2⟩ := (hev.and (eventually_ge_atTop 2)).exists
  have hlt : beta n ≤ 1 - ε := ciSup_le fun S => hS S.1 (by rw [S.2]; exact hn2)
  linarith

end BourgainL1
