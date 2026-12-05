# Third-party notices

The files in `BourgainL1/AMM/` are adapted from the Lean formalization accompanying
*Asymptotically minimal maxima of real Littlewood polynomials* (September 2026), published in
https://github.com/openai/math (directory `lean/OAI/Analysis/Littlewood/`, revision
`231fff3d84657fd4e36282e32c099d048bbe6b68`), and are used under the Apache License,
Version 2.0. A copy of the license is in `LICENSES/Apache-2.0.txt`.

| File here | Source file |
|---|---|
| `BourgainL1/AMM/Model.lean` | `Model.lean` |
| `BourgainL1/AMM/Rounding.lean` | `Rounding.lean` |
| `BourgainL1/AMM/ProductProbability.lean` | `ProductProbability.lean` |
| `BourgainL1/AMM/Nibble.lean` | `Nibble.lean` |
| `BourgainL1/AMM/Matching.lean` | `Matching.lean` |
| `BourgainL1/AMM/Averages.lean` | `Averages.lean` |
| `BourgainL1/AMM/FiniteRank.lean` | `FiniteRank.lean` |
| `BourgainL1/AMM/Chunks.lean` | `Chunks.lean` |
| `BourgainL1/AMM/DependentMoments.lean` | `DependentMoments.lean` |
| `BourgainL1/AMM/SlotGraph.lean` | `SlotGraph.lean` |
| `BourgainL1/AMM/SlotParameters.lean` | `SlotParameters.lean` |
| `BourgainL1/AMM/IntervalPacking.lean` | `IntervalPacking.lean` |

Changes made: each file states that it was modified. The imports were reduced to the files
actually used (the original files form a single linear import chain); the outer namespace
`OAI` was renamed to `BourgainL1.AMMProof`; and two small adaptations to Lean v4.36.0 /
Mathlib v4.36.0 were made (the case name of `Nat.strong_induction_on` in `Rounding.lean`,
and an unused `try` in `Nibble.lean`). The mathematical content is unchanged.
