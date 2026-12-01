/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe
-/
module

public import GQ2.Dyadic.GeneralMain
public import GQ2.Dyadic.ResidueCard
public import GQ2.Vocabulary.Dyadic

@[expose] public section

/-!
# Presentations of dyadic Galois groups, in elementary form

`dyadic_presentation` restates the general ramified-`i` endpoint
`hasSelectedOriginalMarkedWordPresentationRN_ramifiedI` with every certificate, core group and
reciprocity bundle projected away: for a finite `K / ℚ₂` in which `√-1` generates a ramified
extension, `G_K ≅ Γ(n, q, R)` for a word `R` in one of the families of `IsBranchWord`
(`GQ2/Vocabulary/Dyadic.lean`).

In the two spliced families the wild shear coefficients and the `τ`-correction exponent are
parameters of the family.  The proof instantiates them at the values the library computes from the
core character (`wildNuCoefficient`) and from the tame defect
(`tamePrimeToTwoCorrectionExponent`).
-/

namespace GQ2.Dyadic

open GQ2 GQ2.Dyadic.Words
open Instances.FieldFamilySpliceOriginalMarked Instances.FieldFamilySpliceSelectedWord
open Instances.FieldFamilySpliceMarkedFinal Instances.FieldFamilyFlexibleAssembly
open Instances.FieldFamilyCampaignBoundary
open Instances.GammaRCorePresentationNuNormalize Instances.EvenMHeadHandlePairCore
open Instances.EvenMHeadHandlePairNormalize Instances.EvenMHeadHandlePairSpliceSupply
open Instances.MpcMobileNuSource

local notation "ℚ̄₂" => AlgebraicClosure ℚ_[2]

/-! ## The library's selected words are branch words -/

theorem wildShearBackward_eq {n : ℕ} (k : Fin (n + 1) → ℤ_[2]) :
    (wildShearNielsen k).backward = wildShear k := by
  funext g
  cases g <;> rfl

theorem headHandlePairNielsen_backward_eq {h : ℕ} (j : Fin h) :
    (headHandlePairNielsen j).backward = fun g => .gen (handlePairSwap j g) := by
  funext g
  rfl

/-- Every frozen row other than procyclic `M` is a branch word. -/
theorem isBranchWord_ofBranch (h : ℕ) (B : BranchData) (d : B.DisplayFor)
    (hB : ∀ α r ε η, B ≠ .Mpc α r ε η) :
    IsBranchWord (SelectedPresentation.ofBranch h B d).degree
      (SelectedPresentation.ofBranch h B d).word := by
  cases B with
  | L => exact .L h
  | N0 α => exact .N0 α h
  | Npc α r η => exact .Npc α r h d.data
  | M0 α => exact .M0 α h
  | Mpc α r ε η => exact absurd rfl (hB α r ε η)

theorem isBranchWord_headHandlePairSpliceW (α h q : ℕ) (hα : 1 ≤ α) (hq0 : q ≠ 0) (hq : Even q)
    (j : Fin h) (nuP : ContinuousMonoidHom (MarkedCore.DM α h : Type) Ztwo) :
    IsBranchWord (2 + 2 * h) (headHandlePairSpliceW α h q hα hq0 hq j nuP) := by
  unfold headHandlePairSpliceW headHandlePairPrimeCorrectedW tamePrimeToTwoCorrectedWord
  generalize tamePrimeToTwoCorrectionExponent hq0 hq _ _ = c
  unfold headHandlePairNormalizedW
  dsimp only
  generalize wildNuCoefficient nuP _ = k
  rw [headHandlePairCompactW_eq_nielsenBackward, wildShearBackward_eq,
    headHandlePairNielsen_backward_eq]
  exact .M0splice α h j k c

theorem isBranchWord_mpcSpliceW {q : ℕ} (hq0 : q ≠ 0) (hq : Even q) (α r : ℕ) (ε : Bool)
    (h : ℕ) (η : ℤ_[2]ˣ) (hα : 1 ≤ α)
    (nuP : ContinuousMonoidHom (MarkedCore.DM α h : Type) Ztwo) :
    IsBranchWord (2 + 2 * h)
      (tameSplice (mpcMobileTameCorrectedW hq0 hq α r (p ε r) h η hα nuP)
        (MCompact.mCompactW α h)) := by
  unfold mpcMobileTameCorrectedW tamePrimeToTwoCorrectedWord
  generalize tamePrimeToTwoCorrectionExponent hq0 hq _ _ = c
  unfold mpcMobileNormalizedW
  generalize wildNuCoefficient nuP _ = k
  rw [wildShearBackward_eq]
  exact .Mpc α r ε η h k c

/-! ## The theorem -/

section

variable {K : IntermediateField ℚ_[2] ℚ̄₂}

/-- Transport a presentation along the degree equation and a heterogeneous word equation. -/
theorem exists_branchWord_of_heq (q : ℕ) {d n : ℕ} (hd : Module.finrank ℚ_[2] K = d)
    (W : PWord (Generator d)) (hn : d = n) (W' : PWord (Generator n)) (hW : HEq W W')
    (hB : IsBranchWord n W') (e : ContinuousMulEquiv (GammaR d q W) (GalK K)) :
    ∃ R : PWord (Generator (Module.finrank ℚ_[2] K)),
      IsBranchWord (Module.finrank ℚ_[2] K) R ∧
      Nonempty (ContinuousMulEquiv (GammaR (Module.finrank ℚ_[2] K) q R) (GalK K)) := by
  subst hn
  subst hd
  obtain rfl := eq_of_heq hW
  exact ⟨W, hB, ⟨e⟩⟩

end

/-- **Presentations of dyadic Galois groups.**  Let `K` be a finite extension of `ℚ₂` in which a
square root of `-1` generates a ramified extension.  Then `Gal(ℚ̄₂/K)` is isomorphic, as a
topological group, to `Γ(n, q, R)`, where `n = [K : ℚ₂]`, `q` is the residue cardinality of `K`,
and `R` is a word in one of the families of `IsBranchWord`. -/
theorem dyadic_presentation (K : IntermediateField ℚ_[2] ℚ̄₂) [FiniteDimensional ℚ_[2] K]
    (δ : ℚ̄₂) (hδ : δ ^ 2 = -1) (hram : ¬ HasEqualNormValueGroups K δ) :
    ∃ R : PWord (Generator (Module.finrank ℚ_[2] K)),
      IsBranchWord (Module.finrank ℚ_[2] K) R ∧
      Nonempty (ContinuousMulEquiv
        (GammaR (Module.finrank ℚ_[2] K) (residueCard K) R) (GalK K)) := by
  rw [residueCard_eq_two_pow K (dyadicUnitFiltration K), ← qOf_eq]
  obtain ⟨G, -, hprof, cert, ⟨M⟩⟩ :=
    hasSelectedOriginalMarkedWordPresentationRN_ramifiedI K ⟨δ, hδ, hram⟩
  have e := M.equiv
  unfold SelectedWordProfile at hprof
  split at hprof
  · obtain ⟨hdeg, hword, -⟩ := hprof
    exact exists_branchWord_of_heq _ G.hdeg G.word hdeg _ hword
      (isBranchWord_ofBranch _ _ _
        (fun _ _ _ _ h => by cases (‹_ = BranchData.L›).symm.trans h)) e
  · obtain ⟨hdeg, hword, -⟩ := hprof
    exact exists_branchWord_of_heq _ G.hdeg G.word hdeg _ hword
      (isBranchWord_ofBranch _ _ _
        (fun _ _ _ _ h => by cases (‹_ = BranchData.N0 _›).symm.trans h)) e
  · obtain ⟨hdeg, hword, -⟩ := hprof
    exact exists_branchWord_of_heq _ G.hdeg G.word hdeg _ hword
      (isBranchWord_ofBranch _ _ _
        (fun _ _ _ _ h => by cases (‹_ = BranchData.Npc _ _ _›).symm.trans h)) e
  · rcases hprof with hcan | ⟨hα, hq0, j, nuP, ⟨hdeg, hword, -, -⟩, -⟩
    · obtain ⟨hdeg, hword, -⟩ := hcan
      exact exists_branchWord_of_heq _ G.hdeg G.word hdeg _ hword
        (isBranchWord_ofBranch _ _ _
          (fun _ _ _ _ h => by cases (‹_ = BranchData.M0 _›).symm.trans h)) e
    · exact exists_branchWord_of_heq _ G.hdeg G.word hdeg _ hword
        (isBranchWord_headHandlePairSpliceW _ _ _ hα hq0 _ j nuP) e
  · obtain ⟨hα, hq0, etaD, nuP, ⟨hdeg, hword, -, -⟩, -, -⟩ := hprof
    exact exists_branchWord_of_heq _ G.hdeg G.word hdeg _ hword
      (isBranchWord_mpcSpliceW hq0 _ _ _ _ _ etaD hα nuP) e

end GQ2.Dyadic

#print axioms GQ2.Dyadic.dyadic_presentation
