import Mathlib

/-
Adapted from `lean/OAI/Analysis/Littlewood/Model.lean` of https://github.com/openai/math
(Lean formalization accompanying "Asymptotically minimal maxima of real Littlewood
polynomials"), licensed under the Apache License, Version 2.0 (see `LICENSES/Apache-2.0.txt`).
Modified: imports, outer namespace (`OAI` → `BourgainL1.AMMProof`) and adaptations to
Lean v4.36.0 / Mathlib v4.36.0.
-/

namespace BourgainL1.AMMProof

namespace AsymptoticallyMinimalLittlewood

/-- The Littlewood polynomial of length N, evaluated at z. -/
def littlewoodValue {N : ℕ} (ε : Fin N → ℝ) (z : ℂ) : ℂ :=
  ∑ k : Fin N, (ε k : ℂ) * z ^ (k : ℕ)

/-- Real signs in every consecutive degree 0,...,N-1. -/
def IsRealSigning {N : ℕ} (ε : Fin N → ℝ) : Prop :=
  ∀ k, ε k = -1 ∨ ε k = 1

def MainStatement : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∃ ε : Fin N → ℝ, IsRealSigning ε ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖littlewoodValue ε z‖ ≤ (1 + η) * Real.sqrt N

end AsymptoticallyMinimalLittlewood

end BourgainL1.AMMProof
