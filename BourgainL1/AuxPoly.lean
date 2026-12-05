import BourgainL1.Model
import BourgainL1.StationarySum
import BourgainL1.Bump

/-!
# Section 5: the auxiliary polynomial (Proposition 5.1, modifications (M2), (M3))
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

/-- **Proposition 5.1.** -/
theorem exists_auxPoly {ρ δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (AuxPoly ρ δ ι) := by
  sorry

end BourgainL1
