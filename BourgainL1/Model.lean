import BourgainL1.Statements

/-!
# Section 4: the model polynomial (Lemma 4.1, modification (M1))

`U_0 = ρ`, `U_j(y) = U_{j-1} + U_{j-1}(1 - U_{j-1}) cos(2π y_j)` on `𝕋^j`, `F_j = U_j - ρ`,
`V_j = ∫ F_j²`.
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
  sorry

end BourgainL1
