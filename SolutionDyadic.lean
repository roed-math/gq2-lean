/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe
-/
module

public import GQ2.Dyadic.Presentation

@[expose] public section

/-!
# Solution to `ChallengeDyadic`

The theorem restates its challenge and cites the library capstone `GQ2.Dyadic.dyadic_presentation`.
The definitions in the statement are the library's own (`GQ2/Vocabulary/`), of which
`ChallengeDyadic.lean` is a copy.
-/

namespace GQ2.Dyadic

open GQ2

local notation "ℚ̄₂" => AlgebraicClosure ℚ_[2]

/-- Let `K` be a finite extension of `ℚ₂` in which a square root of `-1` generates a ramified
extension.  Then `Gal(ℚ̄₂/K)` is isomorphic, as a topological group, to `Γ(n, q, R)`, where
`n = [K : ℚ₂]`, `q` is the residue cardinality of `K`, and `R` is a word in one of the families of
`IsBranchWord`. -/
theorem exists_gammaR_equiv_galK (K : IntermediateField ℚ_[2] ℚ̄₂) [FiniteDimensional ℚ_[2] K]
    (δ : ℚ̄₂) (hδ : δ ^ 2 = -1) (hram : ¬ HasEqualNormValueGroups K δ) :
    ∃ R : PWord (Generator (Module.finrank ℚ_[2] K)),
      IsBranchWord (Module.finrank ℚ_[2] K) R ∧
      Nonempty (ContinuousMulEquiv
        (GammaR (Module.finrank ℚ_[2] K) (residueCard K) R) (GalK K)) :=
  dyadic_presentation K δ hδ hram

end GQ2.Dyadic
