/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe
-/
module

public import GQ2.PresentationLiteral
public import GQ2.Roe.Main

@[expose] public section

/-!
# Solution to `ChallengeQTwo`

Each theorem restates its challenge and cites the library capstone.  The definitions in the
statements are the library's own (`GQ2/Vocabulary/`), of which `ChallengeQTwo.lean` is a copy.
-/

namespace GQ2

/-- The absolute Galois group of `ℚ₂` is isomorphic, as a topological group, to `Γ_A`. -/
theorem gammaA_equiv_absGalQ2 :
    Nonempty (ContinuousMulEquiv GammaA AbsGalQ2) :=
  main_presentation_literal

/-- The absolute Galois group of `ℚ₂` is isomorphic, as a topological group, to `Γ_R`. -/
theorem gammaR_equiv_absGalQ2 :
    Nonempty (ContinuousMulEquiv GammaR AbsGalQ2) :=
  main_presentation_literal_roe_unconditional

end GQ2
