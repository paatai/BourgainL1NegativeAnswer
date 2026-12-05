import BourgainL1.Basic

/-!
# Statements

* `normalizedL1Norm S = ‖X_S‖_{L¹(𝕋)}` with `X_S = |S|^{-1/2} P_S`;
* `beta n = β_n = sup_{|S| = n} ‖X_S‖_{L¹(𝕋)}`;
* `BiasedFlatness`: the statement of Theorem 1.2 (`thm:biased`) of the paper;
* `AMM.RoundingLemma`, `AMM.PackingLemma`: Lemmas 3.1 and 3.2 of the paper, which the paper
  quotes (without proof) from the AMM manuscript *Asymptotically minimal maxima of real
  Littlewood polynomials* (Lemmas 2.2 and 3.1 there). They are **not** assumed as axioms
  anywhere: the theorems that need them take them as explicit hypotheses.
-/

open Complex Real MeasureTheory intervalIntegral Finset Filter Topology

noncomputable section

namespace BourgainL1

/-- `‖X_S‖_{L¹(𝕋)} = |S|^{-1/2} ∫_𝕋 |P_S|`, where `P_S(θ) = ∑_{s∈S} e(sθ)`. -/
def normalizedL1Norm (S : Finset ℤ) : ℝ :=
  (∫ θ in (0:ℝ)..1, ‖expSum S θ‖) / Real.sqrt S.card

/-- `β_n = sup_{|S| = n} ‖X_S‖_{L¹(𝕋)}` (supremum over finite sets `S ⊂ ℤ` with `|S| = n`). -/
def beta (n : ℕ) : ℝ := ⨆ S : {S : Finset ℤ // S.card = n}, normalizedL1Norm S.1

/-- The balanced exponential sum `R(t) = ∑_{k<N} (1_S(k) - ρ) e(kt)` of `S ⊂ {0,…,N-1}`. -/
def balancedSum (N : ℕ) (S : Finset ℕ) (ρ t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, (((if k ∈ S then 1 else 0 : ℝ) - ρ : ℝ) : ℂ) * e (k * t)

/-- **Theorem 1.2 (`thm:biased`, biased flatness).** For every `ρ ∈ (0,1)` and `η > 0` there is
`N₀` such that for every integer `N ≥ N₀` there is `S ⊂ {0,…,N-1}` with
`max_{t ∈ 𝕋} |∑_{k<N} (1_S(k) - ρ) e(kt)| ≤ (1+η) √(ρ(1-ρ)N)`. -/
def BiasedFlatness : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      ∀ t : ℝ, ‖balancedSum N S ρ t‖ ≤ (1 + η) * Real.sqrt (ρ * (1 - ρ) * N)

namespace AMM

/-- `μ(X) = ½ ∑_k (1 - |X_k|)` for `X ∈ [-1,1]^N`. -/
def mu {N : ℕ} (X : Fin N → ℝ) : ℝ := (1 / 2) * ∑ k, (1 - |X k|)

/-- **Lemma 3.1 of the paper (= AMM, Lemma 2.2), rounding.** There is an absolute constant `C`
such that for every `N ≥ 1` and every `X ∈ [-1,1]^N` there are signs `ε_k ∈ {-1,1}` with
`max_t |∑_{k<N} (ε_k - X_k) e(kt)| ≤ C (1 + √(μ(X) log(80N/μ(X))))`.

(When `μ(X) = 0` the square-root term is `0`, as in the paper: in Lean `0 * log(⋯) = 0`.) -/
def RoundingLemma : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ X : Fin N → ℝ, (∀ k, |X k| ≤ 1) →
    ∃ ε : Fin N → ℝ, (∀ k, ε k = 1 ∨ ε k = -1) ∧
      ∀ t : ℝ, ‖∑ k : Fin N, ((ε k - X k : ℝ) : ℂ) * e ((k : ℕ) * t)‖ ≤
        C * (1 + Real.sqrt (mu X * Real.log (80 * N / mu X)))

/-- The closed arc `I(ξ, ℓ) = {ξ + x mod 1 : |x| ≤ ℓ/2}` of `𝕋 = ℝ/ℤ`. -/
def closedArc (ξ : UnitAddCircle) (ℓ : ℝ) : Set UnitAddCircle :=
  {p | ∃ x : ℝ, |x| ≤ ℓ / 2 ∧ p = ξ + (x : UnitAddCircle)}

/-- `a · θ ∈ 𝕋` for `a ∈ ℤ^m` and `θ ∈ 𝕋^m`. -/
def dotT {m : ℕ} (a : Fin m → ℤ) (θ : Fin m → UnitAddCircle) : UnitAddCircle :=
  ∑ j, a j • θ j

/-- Two integer vectors are parallel if one is a real multiple of the other. -/
def Parallel {ι : Type*} (a b : ι → ℤ) : Prop := ∃ t : ℝ, ∀ j, (a j : ℝ) = t * b j

/-- **Lemma 3.2 of the paper (= AMM, Lemma 3.1), packing.** Let `m ≥ 1` and `r ≥ 2` be integers,
let `a_1, …, a_r ∈ ℤ^m ∖ {0}` be pairwise nonparallel, and let `w_1, …, w_r > 0` satisfy
`2 ∑ w_i < 1`. Then there are an integer `H ≥ 1` and points `θ_1, …, θ_H ∈ 𝕋^m` such that the
`2rH` closed arcs `I(σ a_i · θ_h, w_i / H)`, `1 ≤ i ≤ r`, `1 ≤ h ≤ H`, `σ ∈ {-1, 1}`, are
pairwise disjoint. (The sign `σ` ranges over the units `ℤˣ = {1, -1}`.) -/
def PackingLemma : Prop :=
  ∀ (m r : ℕ), 1 ≤ m → 2 ≤ r → ∀ a : Fin r → Fin m → ℤ, (∀ i, a i ≠ 0) →
    (∀ i j, i ≠ j → ¬ Parallel (a i) (a j)) →
    ∀ w : Fin r → ℝ, (∀ i, 0 < w i) → 2 * ∑ i, w i < 1 →
    ∃ H : ℕ, 1 ≤ H ∧ ∃ θ : Fin H → Fin m → UnitAddCircle,
      Pairwise fun p q : Fin r × Fin H × ℤˣ =>
        Disjoint (closedArc (((p.2.2 : ℤˣ) : ℤ) • dotT (a p.1) (θ p.2.1)) (w p.1 / H))
          (closedArc (((q.2.2 : ℤˣ) : ℤ) • dotT (a q.1) (θ q.2.1)) (w q.1 / H))

end AMM

end BourgainL1
