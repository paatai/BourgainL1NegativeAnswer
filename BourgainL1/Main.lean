import BourgainL1.Deduction
import BourgainL1.Rounding
import BourgainL1.NegativeViaPacking

/-!
# Main theorems

* `BourgainL1.thm_biased` — **Theorem 1.2** (`thm:biased`, biased flatness);
* `BourgainL1.thm_negative` — **Theorem 1.1** (`thm:negative`): `lim β_n = 1`, and there is no
  `ε > 0` with `‖X_S‖_{L¹(𝕋)} ≤ 1 - ε` for every finite `S ⊂ ℤ` with `|S| ≥ 2`;
* `BourgainL1.beta_tendsto_one_of_biasedFlatness` (Section 2) — Theorem 1.2 ⟹ Theorem 1.1,
  with no extra hypotheses.

The proof of Theorem 1.2 uses Lemmas 3.1 (rounding) and 3.2 (packing), which the paper quotes
from the AMM manuscript without proof. They enter as the explicit hypotheses
`AMM.RoundingLemma` and `AMM.PackingLemma` (see `BourgainL1/Statements.lean`); no axioms are
added.
-/

open Complex Real Finset Filter Topology

namespace BourgainL1

/-- **Theorem 1.2** (`thm:biased`). For every `ρ ∈ (0,1)` and `η > 0` there is `N₀` such that for
every integer `N ≥ N₀` there is a set `S ⊂ {0,1,…,N-1}` with
`max_{t∈𝕋} |∑_{k=0}^{N-1} (1_S(k) - ρ) e(kt)| ≤ (1+η) √(ρ(1-ρ)N)`.
Assumes the two lemmas quoted from AMM (Lemmas 3.1 and 3.2 of the paper). -/
theorem thm_biased (hR : AMM.RoundingLemma) (hP : AMM.PackingLemma) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ ∀ t : ℝ,
        ‖∑ k ∈ Finset.range N, (((if k ∈ S then 1 else 0 : ℝ) - ρ : ℝ) : ℂ) * e (k * t)‖
          ≤ (1 + η) * Real.sqrt (ρ * (1 - ρ) * N) :=
  biasedFlatness_of_AMM hR hP

/-- The "in particular" clause of Theorem 1.2: the sets satisfy
`||S| - ρN| ≤ (1+η) √(ρ(1-ρ)N)` (the case `t = 0`). -/
theorem thm_biased_card (hR : AMM.RoundingLemma) (hP : AMM.PackingLemma) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
        (∀ t : ℝ, ‖∑ k ∈ Finset.range N, (((if k ∈ S then 1 else 0 : ℝ) - ρ : ℝ) : ℂ) * e (k * t)‖
          ≤ (1 + η) * Real.sqrt (ρ * (1 - ρ) * N)) ∧
        |(S.card : ℝ) - ρ * N| ≤ (1 + η) * Real.sqrt (ρ * (1 - ρ) * N) := by
  intro ρ hρ0 hρ1 η hη
  obtain ⟨N₀, hN₀⟩ := thm_biased hR hP ρ hρ0 hρ1 η hη
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨S, hS, hbound⟩ := hN₀ N hN
  refine ⟨S, hS, hbound, ?_⟩
  have h0 := hbound 0
  have h1 : balancedSum N S ρ 0 = ((S.card - ρ * N : ℝ) : ℂ) := balancedSum_zero N hS ρ
  unfold balancedSum at h1
  rw [h1, Complex.norm_real, Real.norm_eq_abs] at h0
  exact h0

/-- **Theorem 1.1** (`thm:negative`). `lim_{n→∞} β_n = 1`, where
`β_n = sup_{|S| = n} ‖|S|^{-1/2} ∑_{s∈S} e(sθ)‖_{L¹(𝕋)}`. In particular there is no `ε > 0` such
that `‖X_S‖_{L¹(𝕋)} ≤ 1 - ε` for every finite `S ⊂ ℤ` with `|S| ≥ 2`.
Assumes the two lemmas quoted from AMM (Lemmas 3.1 and 3.2 of the paper). -/
theorem thm_negative (hR : AMM.RoundingLemma) (hP : AMM.PackingLemma) :
    Tendsto beta atTop (𝓝 1) ∧
      ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ S : Finset ℤ, 2 ≤ S.card → normalizedL1Norm S ≤ 1 - ε := by
  have h := beta_tendsto_one_of_biasedFlatness (biasedFlatness_of_AMM hR hP)
  exact ⟨h, not_exists_uniform_bound_of_tendsto h⟩

/-- **Theorem 1.1 from Lemma 3.2 alone.** The rounding lemma is not needed for Theorem 1.1:
nearest rounding of the vectors of Proposition 6.1 has a small `L²` error, which is all that
matters for `L¹` norms (cf. Claim 2 of `paper/bourgain_negative_answer_two_page_proof.pdf`).
See `BourgainL1/NegativeViaPacking.lean`. -/
theorem thm_negative_of_packing (hP : AMM.PackingLemma) :
    Tendsto beta atTop (𝓝 1) ∧
      ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ S : Finset ℤ, 2 ≤ S.card → normalizedL1Norm S ≤ 1 - ε := by
  have h := beta_tendsto_one_of_packing hP
  exact ⟨h, not_exists_uniform_bound_of_tendsto h⟩

end BourgainL1
