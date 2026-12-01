/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using OpenAI Codex
-/
module

public import GQ2.Dyadic.Count.H3FiniteBarFoxAdjoint
public import GQ2.Dyadic.Count.H3UniversalRelationLift
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# From the finite adjoint identity to the universal degree-three interface

The canonical bar contraction is not equivariant, so its raw adjoint bar defect need not vanish
on three-cocycles.  The correct object to factor through `d³` is the combined reconstruction
residual after choosing the universal relation coefficient.  This file defines that residual,
identifies it with the three explicit terms in the transposed chain identity, and constructs
`SqFiniteInputUniversalDegreeThreeComparisonAt` from precisely its `d³`-factorization.
-/

namespace GQ2.Dyadic.Count

noncomputable section

open GQ2.ContCoh GQ2.FoxH
open GQ2.Dyadic.SqCore
open CategoryTheory

abbrev SqAdjointInputThree (h : ℕ)
    (V : OpenNormalSubgroup (DSq h : Type)) :=
  FiniteModTwoBarCochainThree ((DSq h : Type) ⧸ V.toSubgroup)

abbrev SqAdjointInputFour (h : ℕ)
    (V : OpenNormalSubgroup (DSq h : Type)) :=
  FiniteModTwoBarCochainFour ((DSq h : Type) ⧸ V.toSubgroup)

/-! ## The finite-quotient cocycle lifting problem -/

/-- Apply the degree-three relation correction to an actual universal output `R₂(b)`.  This is
the correction map available to a `SqCompatibleFiniteUniversalBarSyzygyAt`, whose coordinates
are required to arise from bar two-chains. -/
def finiteUniversalThreeBarInputCorrection
    {Q I : Type} [Group Q]
    (m : I → Q) (heval : Function.Surjective (FreeGroup.lift m)) :
    FiniteModTwoBarChainTwo Q →ₗ[ZMod 2] FiniteModTwoBarCochainThree Q :=
  (finiteUniversalRelationThreeFiniteSupportCorrection m heval).comp
    (finiteBarToUniversalRelationTwo m heval)

/-- The coupled relation correction required on cocycles: raw universal adjoint plus the raw
bar non-invariance defect. -/
def finiteUniversalThreeAdjointCocycleTarget
    {Q I : Type} [Group Q]
    (m : I → Q) (heval : Function.Surjective (FreeGroup.lift m)) :
    FiniteModTwoBarCochainThree Q →+ FiniteModTwoBarCochainThree Q :=
  (finiteUniversalForwardReverseThreeCochainCorrection m heval).toAddMonoidHom +
    finiteBarHomotopyTwoAdjointBarDefect m heval

/-- Exact finite-level range condition: on the cocycle subspace, the coupled target is in the
range of the correction attached to a genuine bar-two input. -/
def FiniteUniversalThreeAdjointCocycleBarRange
    {Q I : Type} [Group Q]
    (m : I → Q) (heval : Function.Surjective (FreeGroup.lift m)) : Prop :=
  let d := (finiteModTwoBarDThree Q).toZModLinearMap 2
  let T := (finiteUniversalThreeAdjointCocycleTarget m heval).toZModLinearMap 2
  let L := finiteUniversalThreeBarInputCorrection m heval
  LinearMap.range (T.domRestrict (LinearMap.ker d)) ≤ LinearMap.range L

/-- Fox boundary of a universal relation output arising from a bar-two input. -/
def finiteUniversalThreeBarInputFoxBoundary
    {Q I : Type} [Group Q]
    (m : I → Q) (heval : Function.Surjective (FreeGroup.lift m)) :
    FiniteModTwoBarChainTwo Q →ₗ[ZMod 2]
      RegularModTwoRelationModule Q I :=
  (finiteUniversalRelationFoxBoundary m).map.comp
    (finiteBarToUniversalRelationTwo m heval)

/-- The proved reverse degree-two chain identity identifies the new Fox-zero condition with
vanishing of the reverse marked boundary of the bar-two input. -/
theorem finiteUniversalThreeBarInputFoxBoundary_eq_reverseBoundary
    {Q I : Type} [Group Q]
    (m : I → Q) (heval : Function.Surjective (FreeGroup.lift m))
    (b : FiniteModTwoBarChainTwo Q) :
    finiteUniversalThreeBarInputFoxBoundary m heval b =
      finiteBarToMarkedOne m heval (finiteModTwoBarBoundaryTwo b) := by
  exact (finiteBarToMarkedOne_boundaryTwo m heval b).symm

/-- Exact local existence statement: one linear bar-two lift simultaneously realizes the
coupled adjoint target and has Fox-zero universal output on every three-cocycle. -/
def FiniteUniversalThreeAdjointCocycleSyzygyBarLiftExists
    {Q I : Type} [Group Q]
    (m : I → Q) (heval : Function.Surjective (FreeGroup.lift m)) : Prop :=
  ∃ B : FiniteModTwoBarCochainThree Q →ₗ[ZMod 2]
      FiniteModTwoBarChainTwo Q,
    ∀ c : FiniteModTwoBarCochainThree Q,
      finiteModTwoBarDThree Q c = 0 →
        finiteUniversalThreeBarInputCorrection m heval (B c) =
            finiteUniversalThreeAdjointCocycleTarget m heval c ∧
          finiteUniversalThreeBarInputFoxBoundary m heval (B c) = 0

/-- The smallest linear range condition which imposes both requirements: the coupled target on
cocycles must lie in the range of the correction map restricted to bar-two inputs whose
universal Fox boundary is zero. -/
def FiniteUniversalThreeAdjointCocycleSyzygyBarRange
    {Q I : Type} [Group Q]
    (m : I → Q) (heval : Function.Surjective (FreeGroup.lift m)) : Prop :=
  let d := (finiteModTwoBarDThree Q).toZModLinearMap 2
  let T := (finiteUniversalThreeAdjointCocycleTarget m heval).toZModLinearMap 2
  let L := finiteUniversalThreeBarInputCorrection m heval
  let J := finiteUniversalThreeBarInputFoxBoundary m heval
  LinearMap.range (T.domRestrict (LinearMap.ker d)) ≤
    LinearMap.range (L.domRestrict (LinearMap.ker J))

/-- The syzygy range condition is exact: it is equivalent to existence of a linear local lift
with both adjoint cancellation and Fox-zero on cocycles. -/
theorem finiteUniversalThreeAdjointCocycleSyzygyBarRange_iff
    {Q I : Type} [Group Q]
    (m : I → Q) (heval : Function.Surjective (FreeGroup.lift m)) :
    FiniteUniversalThreeAdjointCocycleSyzygyBarRange m heval ↔
      FiniteUniversalThreeAdjointCocycleSyzygyBarLiftExists m heval := by
  let d := (finiteModTwoBarDThree Q).toZModLinearMap 2
  let T := (finiteUniversalThreeAdjointCocycleTarget m heval).toZModLinearMap 2
  let L := finiteUniversalThreeBarInputCorrection m heval
  let J := finiteUniversalThreeBarInputFoxBoundary m heval
  constructor
  · intro hrange
    let Tker := T.domRestrict (LinearMap.ker d)
    let Lker := L.domRestrict (LinearMap.ker J)
    let intoRange : LinearMap.ker d →ₗ[ZMod 2] LinearMap.range Lker :=
      Tker.codRestrict (LinearMap.range Lker) fun c =>
        hrange (LinearMap.mem_range_self Tker c)
    let hRight := Lker.rangeRestrict.exists_rightInverse_of_surjective
      Lker.range_rangeRestrict
    let right := Classical.choose hRight
    have hright := Classical.choose_spec hRight
    let onKer : LinearMap.ker d →ₗ[ZMod 2] FiniteModTwoBarChainTwo Q :=
      (LinearMap.ker J).subtype.comp (right.comp intoRange)
    let hExtend := LinearMap.exists_extend onKer
    let B := Classical.choose hExtend
    have hB := Classical.choose_spec hExtend
    refine ⟨B, fun c hc => ?_⟩
    have hc' : c ∈ LinearMap.ker d := by
      rw [LinearMap.mem_ker]
      simpa [d] using hc
    let cz : LinearMap.ker d := ⟨c, hc'⟩
    have hBc : B c = onKer cz := LinearMap.congr_fun hB cz
    have hright_c := LinearMap.congr_fun hright (intoRange cz)
    constructor
    · change L (B c) = T c
      rw [hBc]
      exact congrArg Subtype.val hright_c
    · change J (B c) = 0
      rw [hBc]
      exact (right (intoRange cz)).2
  · rintro ⟨B, hB⟩
    intro z hz
    obtain ⟨c, rfl⟩ := hz
    have hc : finiteModTwoBarDThree Q c.1 = 0 := by
      exact c.2
    let b : LinearMap.ker J := ⟨B c.1, (hB c.1 hc).2⟩
    refine ⟨b, ?_⟩
    exact (hB c.1 hc).1

/-- The strengthened syzygy range condition implies the earlier cancellation-only range
condition, by forgetting that the chosen bar input lies in the Fox kernel. -/
theorem FiniteUniversalThreeAdjointCocycleSyzygyBarRange.toBarRange
    {Q I : Type} [Group Q]
    {m : I → Q} {heval : Function.Surjective (FreeGroup.lift m)}
    (hrange : FiniteUniversalThreeAdjointCocycleSyzygyBarRange m heval) :
    FiniteUniversalThreeAdjointCocycleBarRange m heval := by
  let d := (finiteModTwoBarDThree Q).toZModLinearMap 2
  let T := (finiteUniversalThreeAdjointCocycleTarget m heval).toZModLinearMap 2
  let L := finiteUniversalThreeBarInputCorrection m heval
  let J := finiteUniversalThreeBarInputFoxBoundary m heval
  intro z hz
  obtain ⟨b, hb⟩ := hrange hz
  exact ⟨b.1, hb⟩

/-- Any bar input realizing the coupled target gives the desired defect cancellation.  The
Fox-zero requirement is deliberately absent from this lemma and remains the second, independent
half of the syzygy range condition. -/
theorem finiteUniversalThreeAdjointBarInput_cancels_of_spec
    {Q I : Type} [Group Q]
    (m : I → Q) (heval : Function.Surjective (FreeGroup.lift m))
    (c : FiniteModTwoBarCochainThree Q) (b : FiniteModTwoBarChainTwo Q)
    (hspec : finiteUniversalThreeBarInputCorrection m heval b =
      finiteUniversalThreeAdjointCocycleTarget m heval c) :
    finiteBarHomotopyTwoAdjointBarDefect m heval c +
      finiteUniversalThreeAdjointFiniteSupportDefect m heval c
        (finiteBarToUniversalRelationTwo m heval b) = 0 := by
  funext a
  have ha := congrFun hspec a
  simp only [finiteUniversalThreeAdjointFiniteSupportDefect,
    finiteUniversalThreeBarInputCorrection,
    finiteUniversalThreeAdjointCocycleTarget,
    LinearMap.comp_apply, AddMonoidHom.add_apply] at ha ⊢
  let B : ZMod 2 := finiteBarHomotopyTwoAdjointBarDefect m heval c a
  let U : ZMod 2 := finiteUniversalForwardReverseThreeCochainCorrection m heval c a
  let F : ZMod 2 := finiteUniversalRelationThreeFiniteSupportCorrection m heval
    (finiteBarToUniversalRelationTwo m heval b) a
  change B + (U + F) = 0
  change F = U + B at ha
  rw [ha]
  calc
    B + (U + (U + B)) = (B + B) + (U + U) := by abel
    _ = 0 := by
      rw [ZModModule.add_self, ZModModule.add_self]
      simp

/-! ### Refined-input version for the square quotient system -/

/-- The coupled target at `U`, pulled back from an input cochain at `V`. -/
def sqFiniteUniversalThreeAdjointCocycleTargetAt
    (h : ℕ) {V U : OpenNormalSubgroup (DSq h : Type)}
    (hUV : U.toSubgroup ≤ V.toSubgroup) :
    SqAdjointInputThree h V →ₗ[ZMod 2]
      FiniteModTwoBarCochainThree ((DSq h : Type) ⧸ U.toSubgroup) :=
  ((finiteUniversalThreeAdjointCocycleTarget
    (sqOpenQuotientMarking h U)
    (sqOpenQuotientFreeEvaluation_surjective h U)).toZModLinearMap 2).comp
      ((sqFiniteModTwoBarRefineThree h hUV).toZModLinearMap 2)

/-- Refined local existence of a linear bar lift which realizes the coupled target and has
Fox-zero universal output on input cocycles. -/
def SqFiniteUniversalThreeAdjointCocycleSyzygyBarLiftExistsAt
    (h : ℕ) (V U : OpenNormalSubgroup (DSq h : Type))
    (hUV : U.toSubgroup ≤ V.toSubgroup) : Prop :=
  ∃ B : SqAdjointInputThree h V →ₗ[ZMod 2]
      FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup),
    ∀ c : SqAdjointInputThree h V,
      finiteModTwoBarDThree ((DSq h : Type) ⧸ V.toSubgroup) c = 0 →
        finiteUniversalThreeBarInputCorrection
            (sqOpenQuotientMarking h U)
            (sqOpenQuotientFreeEvaluation_surjective h U) (B c) =
            sqFiniteUniversalThreeAdjointCocycleTargetAt h hUV c ∧
          finiteUniversalThreeBarInputFoxBoundary
            (sqOpenQuotientMarking h U)
            (sqOpenQuotientFreeEvaluation_surjective h U) (B c) = 0

/-- Minimal refined range condition: the coupled target on input cocycles is lifted through the
correction map restricted to the Fox kernel at the refining quotient. -/
def SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeAt
    (h : ℕ) (V U : OpenNormalSubgroup (DSq h : Type))
    (hUV : U.toSubgroup ≤ V.toSubgroup) : Prop :=
  let d := (finiteModTwoBarDThree
    ((DSq h : Type) ⧸ V.toSubgroup)).toZModLinearMap 2
  let T := sqFiniteUniversalThreeAdjointCocycleTargetAt h hUV
  let L := finiteUniversalThreeBarInputCorrection
    (sqOpenQuotientMarking h U)
    (sqOpenQuotientFreeEvaluation_surjective h U)
  let J := finiteUniversalThreeBarInputFoxBoundary
    (sqOpenQuotientMarking h U)
    (sqOpenQuotientFreeEvaluation_surjective h U)
  LinearMap.range (T.domRestrict (LinearMap.ker d)) ≤
    LinearMap.range (L.domRestrict (LinearMap.ker J))

/-- The refined range premise is again exactly equivalent to existence of the desired linear
local lift. -/
theorem sqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeAt_iff
    (h : ℕ) (V U : OpenNormalSubgroup (DSq h : Type))
    (hUV : U.toSubgroup ≤ V.toSubgroup) :
    SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeAt h V U hUV ↔
      SqFiniteUniversalThreeAdjointCocycleSyzygyBarLiftExistsAt h V U hUV := by
  let d := (finiteModTwoBarDThree
    ((DSq h : Type) ⧸ V.toSubgroup)).toZModLinearMap 2
  let T := sqFiniteUniversalThreeAdjointCocycleTargetAt h hUV
  let L := finiteUniversalThreeBarInputCorrection
    (sqOpenQuotientMarking h U)
    (sqOpenQuotientFreeEvaluation_surjective h U)
  let J := finiteUniversalThreeBarInputFoxBoundary
    (sqOpenQuotientMarking h U)
    (sqOpenQuotientFreeEvaluation_surjective h U)
  constructor
  · intro hrange
    let Tker := T.domRestrict (LinearMap.ker d)
    let Lker := L.domRestrict (LinearMap.ker J)
    let intoRange : LinearMap.ker d →ₗ[ZMod 2] LinearMap.range Lker :=
      Tker.codRestrict (LinearMap.range Lker) fun c =>
        hrange (LinearMap.mem_range_self Tker c)
    let hRight := Lker.rangeRestrict.exists_rightInverse_of_surjective
      Lker.range_rangeRestrict
    let right := Classical.choose hRight
    have hright := Classical.choose_spec hRight
    let onKer : LinearMap.ker d →ₗ[ZMod 2]
        FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup) :=
      (LinearMap.ker J).subtype.comp (right.comp intoRange)
    let hExtend := LinearMap.exists_extend onKer
    let B := Classical.choose hExtend
    have hB := Classical.choose_spec hExtend
    refine ⟨B, fun c hc => ?_⟩
    have hc' : c ∈ LinearMap.ker d := by
      rw [LinearMap.mem_ker]
      simpa [d] using hc
    let cz : LinearMap.ker d := ⟨c, hc'⟩
    have hBc : B c = onKer cz := LinearMap.congr_fun hB cz
    have hright_c := LinearMap.congr_fun hright (intoRange cz)
    constructor
    · change L (B c) = T c
      rw [hBc]
      exact congrArg Subtype.val hright_c
    · change J (B c) = 0
      rw [hBc]
      exact (right (intoRange cz)).2
  · rintro ⟨B, hB⟩
    intro z hz
    obtain ⟨c, rfl⟩ := hz
    have hc : finiteModTwoBarDThree
        ((DSq h : Type) ⧸ V.toSubgroup) c.1 = 0 := by
      exact c.2
    let b : LinearMap.ker J := ⟨B c.1, (hB c.1 hc).2⟩
    exact ⟨b, (hB c.1 hc).1⟩

/-! ### What corrected reverse-section naturality gives unconditionally -/

/-- Bar boundary commutes with pushforward in degrees two and one. -/
theorem finiteModTwoBarBoundaryTwo_map
    {Q Q' : Type} [Group Q] [Group Q'] (φ : Q →* Q')
    (b : FiniteModTwoBarChainTwo Q) :
    finiteModTwoBarBoundaryTwo (finiteModTwoBarMapTwo φ b) =
      finiteModTwoBarMapOne φ (finiteModTwoBarBoundaryTwo b) := by
  classical
  induction b using Finsupp.induction with
  | zero => simp
  | single_add p a b hp ha ih =>
      rcases p with ⟨g, q, r⟩
      rw [map_add, map_add, ih]
      simp [finiteModTwoBarMapTwo, finiteModTwoBarMapOne, map_mul]

/-- **Strongest unconditional transition identity presently available.**  After applying the
universal Fox boundary, the discrepancy between transporting the finer reverse-two output and
recomputing it at the coarser quotient is exactly the corrected reverse-section Fox boundary.
The theorem does not identify the two universal relation coefficients themselves: that module
is free on relation-kernel elements, so equality of their Fox images is insufficient. -/
theorem SqOpenQuotientReverseSectionCoordinateSystem.universalRelationTransition_fox_defect
    {h : ℕ} (S : SqOpenQuotientReverseSectionCoordinateSystem h)
    {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U')
    (b : FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup)) :
    (finiteUniversalRelationFoxBoundary
        (sqOpenQuotientMarking h U')).map
          (sqUniversalRelationModuleTransition h hUU'
            (sqOpenQuotientBarToUniversalRelationTwo h U b)) +
      (finiteUniversalRelationFoxBoundary
        (sqOpenQuotientMarking h U')).map
          (sqOpenQuotientBarToUniversalRelationTwo h U'
            (finiteModTwoBarMapTwo (openNormalQuotientProj hUU') b)) =
      (sqFiniteLevelModTwoFoxBoundary h
        (sqOpenQuotientMarking h U')).map
          (sqOpenQuotientSectionRefinementCorrection h (S.level hUU')
            (finiteModTwoBarBoundaryTwo b)) := by
  rw [← sqUniversalRelationFoxBoundary_natural h hUU',
    ← sqOpenQuotientBarToMarkedOne_boundaryTwo,
    ← sqOpenQuotientBarToMarkedOne_boundaryTwo,
    finiteModTwoBarBoundaryTwo_map]
  exact S.corrected_naturality hUU' (finiteModTwoBarBoundaryTwo b)

/-- The correction in the preceding Fox-defect identity obeys the expected tower law.  Together
with composition of universal relation transitions, this makes the Fox-level discrepancy a
coherent cocycle even though it still does not give equality of universal relation outputs. -/
theorem SqOpenQuotientReverseSectionCoordinateSystem.universalRelationTransition_foxDefect_correction_composition
    {h : ℕ} (S : SqOpenQuotientReverseSectionCoordinateSystem h)
    {U U' U'' : OpenNormalSubgroup (DSq h : Type)}
    (hUU' : U ≤ U') (hU'U'' : U' ≤ U'')
    (b : FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup)) :
    sqOpenQuotientSectionRefinementCorrection h
        (S.level (hUU'.trans hU'U'')) (finiteModTwoBarBoundaryTwo b) =
      sqOpenQuotientSectionRefinementCorrection h (S.level hU'U'')
          (finiteModTwoBarBoundaryTwo
            (finiteModTwoBarMapTwo (openNormalQuotientProj hUU') b)) +
        regularModTwoPushforward (openNormalQuotientProj hU'U'') Unit
          (sqOpenQuotientSectionRefinementCorrection h (S.level hUU')
            (finiteModTwoBarBoundaryTwo b)) := by
  rw [finiteModTwoBarBoundaryTwo_map]
  exact S.correction_composition hUU' hU'U'' (finiteModTwoBarBoundaryTwo b)

/-- Finite-dimensional linear algebra turns the cocycle range condition into an additive
bar-two input map.  The lift is first chosen through `L.rangeRestrict` on `ker d³`, then extended
from the cocycle subspace to all three-cochains. -/
noncomputable def finiteUniversalThreeAdjointBarChainLiftOfCocycleRange
    {Q I : Type} [Group Q]
    (m : I → Q) (heval : Function.Surjective (FreeGroup.lift m))
    (hrange : FiniteUniversalThreeAdjointCocycleBarRange m heval) :
    FiniteModTwoBarCochainThree Q →ₗ[ZMod 2] FiniteModTwoBarChainTwo Q := by
  let d := (finiteModTwoBarDThree Q).toZModLinearMap 2
  let T := (finiteUniversalThreeAdjointCocycleTarget m heval).toZModLinearMap 2
  let L := finiteUniversalThreeBarInputCorrection m heval
  let Tker := T.domRestrict (LinearMap.ker d)
  let intoRange : LinearMap.ker d →ₗ[ZMod 2] LinearMap.range L :=
    Tker.codRestrict (LinearMap.range L) fun c =>
      hrange (LinearMap.mem_range_self Tker c)
  let hRight := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let right := Classical.choose hRight
  have hright := Classical.choose_spec hRight
  let onKer : LinearMap.ker d →ₗ[ZMod 2] FiniteModTwoBarChainTwo Q :=
    right.comp intoRange
  let hExtend := LinearMap.exists_extend onKer
  exact Classical.choose hExtend

/-- The finite-level bar-chain lift realizes the coupled target on every three-cocycle. -/
theorem finiteUniversalThreeAdjointBarChainLiftOfCocycleRange_spec
    {Q I : Type} [Group Q]
    (m : I → Q) (heval : Function.Surjective (FreeGroup.lift m))
    (hrange : FiniteUniversalThreeAdjointCocycleBarRange m heval)
    (c : FiniteModTwoBarCochainThree Q)
    (hc : finiteModTwoBarDThree Q c = 0) :
    finiteUniversalThreeBarInputCorrection m heval
        (finiteUniversalThreeAdjointBarChainLiftOfCocycleRange m heval hrange c) =
      finiteUniversalThreeAdjointCocycleTarget m heval c := by
  let d := (finiteModTwoBarDThree Q).toZModLinearMap 2
  let T := (finiteUniversalThreeAdjointCocycleTarget m heval).toZModLinearMap 2
  let L := finiteUniversalThreeBarInputCorrection m heval
  let Tker := T.domRestrict (LinearMap.ker d)
  let intoRange : LinearMap.ker d →ₗ[ZMod 2] LinearMap.range L :=
    Tker.codRestrict (LinearMap.range L) fun z =>
      hrange (LinearMap.mem_range_self Tker z)
  let hRight := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let right := Classical.choose hRight
  have hright := Classical.choose_spec hRight
  let onKer : LinearMap.ker d →ₗ[ZMod 2] FiniteModTwoBarChainTwo Q :=
    right.comp intoRange
  let hExtend := LinearMap.exists_extend onKer
  let lift := Classical.choose hExtend
  have hlift := Classical.choose_spec hExtend
  have hc' : c ∈ LinearMap.ker d := by
    rw [LinearMap.mem_ker]
    simpa [d] using hc
  let cz : LinearMap.ker d := ⟨c, hc'⟩
  change L (lift c) = T c
  have hlift_c : lift c = onKer cz := by
    have h := LinearMap.congr_fun hlift cz
    exact h
  rw [hlift_c]
  have hright_c := LinearMap.congr_fun hright (intoRange cz)
  change L (right (intoRange cz)) = T c
  exact congrArg Subtype.val hright_c

/-- Consequently, the universal coefficient `R₂(barChainLift c)` cancels the raw bar defect on
cocycles.  This is the exact local condition later required of a compatible inverse-system
family. -/
theorem finiteUniversalThreeAdjointBarChainLiftOfCocycleRange_cancels
    {Q I : Type} [Group Q]
    (m : I → Q) (heval : Function.Surjective (FreeGroup.lift m))
    (hrange : FiniteUniversalThreeAdjointCocycleBarRange m heval)
    (c : FiniteModTwoBarCochainThree Q)
    (hc : finiteModTwoBarDThree Q c = 0) :
    finiteBarHomotopyTwoAdjointBarDefect m heval c +
      finiteUniversalThreeAdjointFiniteSupportDefect m heval c
        (finiteBarToUniversalRelationTwo m heval
          (finiteUniversalThreeAdjointBarChainLiftOfCocycleRange
            m heval hrange c)) = 0 := by
  have hspec := finiteUniversalThreeAdjointBarChainLiftOfCocycleRange_spec
    m heval hrange c hc
  funext a
  have ha := congrFun hspec a
  simp only [finiteUniversalThreeAdjointFiniteSupportDefect,
    finiteUniversalThreeBarInputCorrection,
    finiteUniversalThreeAdjointCocycleTarget,
    LinearMap.comp_apply, AddMonoidHom.add_apply] at ha ⊢
  let B : ZMod 2 := finiteBarHomotopyTwoAdjointBarDefect m heval c a
  let U : ZMod 2 := finiteUniversalForwardReverseThreeCochainCorrection m heval c a
  let F : ZMod 2 := finiteUniversalRelationThreeFiniteSupportCorrection m heval
    (finiteBarToUniversalRelationTwo m heval
      (finiteUniversalThreeAdjointBarChainLiftOfCocycleRange m heval hrange c)) a
  change B + (U + F) = 0
  change F = U + B at ha
  rw [ha]
  calc
    B + (U + (U + B)) = (B + B) + (U + U) := by abel
    _ = 0 := by
      rw [ZModModule.add_self, ZModModule.add_self]
      simp

/-- Quotientwise form of the exact finite-dimensional range premise for the actual improved
square marking.  This is a new universal-comparison input; it is not implied merely by
finiteness of the quotient. -/
def SqUniversalThreeAdjointCocycleBarRange (h : ℕ) : Prop :=
  ∀ U : OpenNormalSubgroup (DSq h : Type),
    FiniteUniversalThreeAdjointCocycleBarRange
      (sqOpenQuotientMarking h U)
      (sqOpenQuotientFreeEvaluation_surjective h U)

/-- The additive local bar-chain lift supplied by the quotientwise range premise. -/
noncomputable def sqOpenQuotientUniversalThreeAdjointBarChainLift
    (h : ℕ) (U : OpenNormalSubgroup (DSq h : Type))
    (hrange : SqUniversalThreeAdjointCocycleBarRange h) :
    FiniteModTwoBarCochainThree ((DSq h : Type) ⧸ U.toSubgroup) →ₗ[ZMod 2]
      FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup) :=
  finiteUniversalThreeAdjointBarChainLiftOfCocycleRange
    (sqOpenQuotientMarking h U)
    (sqOpenQuotientFreeEvaluation_surjective h U)
    (hrange U)

/-- Each local actual-quotient lift cancels the raw bar defect on cocycles.  Coherence of these
local choices under quotient transition remains a separate inverse-system condition. -/
theorem sqOpenQuotientUniversalThreeAdjointBarChainLift_cancels
    (h : ℕ) (U : OpenNormalSubgroup (DSq h : Type))
    (hrange : SqUniversalThreeAdjointCocycleBarRange h)
    (c : FiniteModTwoBarCochainThree ((DSq h : Type) ⧸ U.toSubgroup))
    (hc : finiteModTwoBarDThree ((DSq h : Type) ⧸ U.toSubgroup) c = 0) :
    finiteBarHomotopyTwoAdjointBarDefect
        (sqOpenQuotientMarking h U)
        (sqOpenQuotientFreeEvaluation_surjective h U) c +
      finiteUniversalThreeAdjointFiniteSupportDefect
        (sqOpenQuotientMarking h U)
        (sqOpenQuotientFreeEvaluation_surjective h U) c
        (sqOpenQuotientBarToUniversalRelationTwo h U
          (sqOpenQuotientUniversalThreeAdjointBarChainLift h U hrange c)) = 0 :=
  finiteUniversalThreeAdjointBarChainLiftOfCocycleRange_cancels
    (sqOpenQuotientMarking h U)
    (sqOpenQuotientFreeEvaluation_surjective h U)
    (hrange U) c hc

/-! ## Finite fibers for quotient-compatible cocycle-cancelling outputs -/

/-- A finite-level candidate is recorded by its universal relation output.  It must admit an
actual bar-two representative, have zero universal Fox boundary on input cocycles, and satisfy
the reconstruction cancellation whenever its quotient refines the input quotient. -/
structure SqUniversalCocycleOutputFiber
    (h : ℕ) (V U : OpenNormalSubgroup (DSq h : Type)) where
  output : SqAdjointInputThree h V →ₗ[ZMod 2]
    RegularModTwoRelationModule
      ((DSq h : Type) ⧸ U.toSubgroup)
      (FreeRelationKernel (sqOpenQuotientMarking h U))
  bar_representable : ∃ B : SqAdjointInputThree h V →ₗ[ZMod 2]
      FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup),
    output = (finiteBarToUniversalRelationTwo
      (sqOpenQuotientMarking h U)
      (sqOpenQuotientFreeEvaluation_surjective h U)).comp B
  fox_zero_on_cocycles : ∀ c,
    finiteModTwoBarDThree ((DSq h : Type) ⧸ V.toSubgroup) c = 0 →
      (finiteUniversalRelationFoxBoundary
        (sqOpenQuotientMarking h U)).map (output c) = 0
  cancels_on_refinements : ∀
    (hUV : U.toSubgroup ≤ V.toSubgroup) (c : SqAdjointInputThree h V),
    finiteModTwoBarDThree ((DSq h : Type) ⧸ V.toSubgroup) c = 0 →
      finiteBarHomotopyTwoAdjointBarDefect
          (sqOpenQuotientMarking h U)
          (sqOpenQuotientFreeEvaluation_surjective h U)
          (sqFiniteModTwoBarRefineThree h hUV c) +
        finiteUniversalThreeAdjointFiniteSupportDefect
          (sqOpenQuotientMarking h U)
          (sqOpenQuotientFreeEvaluation_surjective h U)
          (sqFiniteModTwoBarRefineThree h hUV c) (output c) = 0

@[ext] theorem SqUniversalCocycleOutputFiber.ext
    {h : ℕ} {V U : OpenNormalSubgroup (DSq h : Type)}
    {x y : SqUniversalCocycleOutputFiber h V U}
    (hout : x.output = y.output) : x = y := by
  cases x
  cases y
  cases hout
  rfl

/-- A solution of the strengthened refined range condition supplies an actual local fiber.
Bar representability is built into the output; the two conclusions of the exact lift theorem
give Fox-zero and cocycle cancellation respectively. -/
noncomputable def sqUniversalCocycleOutputFiberOfSyzygyBarRangeAt
    (h : ℕ) (V U : OpenNormalSubgroup (DSq h : Type))
    (hUV : U.toSubgroup ≤ V.toSubgroup)
    (hrange : SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeAt h V U hUV) :
    SqUniversalCocycleOutputFiber h V U := by
  let hexists := (sqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeAt_iff
    h V U hUV).mp hrange
  let B := Classical.choose hexists
  have hB := Classical.choose_spec hexists
  refine {
    output := (finiteBarToUniversalRelationTwo
      (sqOpenQuotientMarking h U)
      (sqOpenQuotientFreeEvaluation_surjective h U)).comp B
    bar_representable := ⟨B, rfl⟩
    fox_zero_on_cocycles := fun c hc => ?_
    cancels_on_refinements := fun hUV' c hc => ?_
  }
  · change finiteUniversalThreeBarInputFoxBoundary
      (sqOpenQuotientMarking h U)
      (sqOpenQuotientFreeEvaluation_surjective h U) (B c) = 0
    exact (hB c hc).2
  · have hproof : hUV' = hUV := Subsingleton.elim _ _
    cases hproof
    have hspec : finiteUniversalThreeBarInputCorrection
        (sqOpenQuotientMarking h U)
        (sqOpenQuotientFreeEvaluation_surjective h U) (B c) =
      finiteUniversalThreeAdjointCocycleTarget
        (sqOpenQuotientMarking h U)
        (sqOpenQuotientFreeEvaluation_surjective h U)
        (sqFiniteModTwoBarRefineThree h hUV c) := by
      simpa [B, sqFiniteUniversalThreeAdjointCocycleTargetAt] using (hB c hc).1
    exact finiteUniversalThreeAdjointBarInput_cancels_of_spec
      (sqOpenQuotientMarking h U)
      (sqOpenQuotientFreeEvaluation_surjective h U)
      (sqFiniteModTwoBarRefineThree h hUV c) (B c) hspec

/-- Each output fiber is finite: choose one bar-two representative of every output and inject
the fiber into the finite type of linear maps between the two finite quotient spaces. -/
noncomputable instance SqUniversalCocycleOutputFiber.instFinite
    (h : ℕ) (V U : OpenNormalSubgroup (DSq h : Type)) :
    Finite (SqUniversalCocycleOutputFiber h V U) := by
  classical
  letI : Finite ((DSq h : Type) ⧸ V.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen V.toSubgroup V.isOpen'
  letI : Finite ((DSq h : Type) ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen'
  letI : Fintype ((DSq h : Type) ⧸ V.toSubgroup) := Fintype.ofFinite _
  letI : Fintype ((DSq h : Type) ⧸ U.toSubgroup) := Fintype.ofFinite _
  letI : Fintype (SqAdjointInputThree h V) := Fintype.ofFinite _
  letI : Fintype
      (FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup)) :=
    Finsupp.fintype
  letI : Finite (SqAdjointInputThree h V →ₗ[ZMod 2]
      FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup)) :=
    Finite.of_injective
      (fun f : SqAdjointInputThree h V →ₗ[ZMod 2]
        FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup) =>
          (f : SqAdjointInputThree h V →
            FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup)))
      LinearMap.coe_injective
  let representative (x : SqUniversalCocycleOutputFiber h V U) :
      SqAdjointInputThree h V →ₗ[ZMod 2]
        FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup) :=
    Classical.choose x.bar_representable
  apply Finite.of_injective representative
  intro x y hxy
  apply SqUniversalCocycleOutputFiber.ext
  have hx := Classical.choose_spec x.bar_representable
  have hy := Classical.choose_spec y.bar_representable
  rw [hx, hy]
  apply congrArg
  simpa [representative] using hxy

/-! ## Concrete transition obligations -/

/-- Literal bar-input transport: every reverse-two output transported to a coarser quotient is
again obtained from a bar-two input there, linearly in the original input. -/
def SqUniversalBarInputTransitionLiftExists (h : ℕ) : Prop :=
  ∀ {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U'),
    ∃ P : FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup) →ₗ[ZMod 2]
        FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U'.toSubgroup),
      (sqOpenQuotientBarToUniversalRelationTwo h U').comp P =
        (sqUniversalRelationModuleTransition h hUU').comp
          (sqOpenQuotientBarToUniversalRelationTwo h U)

/-- Pointwise range form of literal bar-input transport. -/
def SqUniversalBarInputTransitionRange (h : ℕ) : Prop :=
  ∀ {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U'),
    LinearMap.range
        ((sqUniversalRelationModuleTransition h hUU').comp
          (sqOpenQuotientBarToUniversalRelationTwo h U)) ≤
      LinearMap.range (sqOpenQuotientBarToUniversalRelationTwo h U')

/-- Range-goodness of one specified quotient transition. -/
def SqUniversalBarInputTransitionRangeAt
    (h : ℕ) {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U') : Prop :=
  LinearMap.range
      ((sqUniversalRelationModuleTransition h hUU').comp
        (sqOpenQuotientBarToUniversalRelationTwo h U)) ≤
    LinearMap.range (sqOpenQuotientBarToUniversalRelationTwo h U')

/-- Exact cokernel obstruction to transporting a reverse-two bar input across one quotient
transition. -/
def sqUniversalBarInputTransitionCokernelObstruction
    (h : ℕ) {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U') :
    FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup) →ₗ[ZMod 2]
      (RegularModTwoRelationModule
          ((DSq h : Type) ⧸ U'.toSubgroup)
          (FreeRelationKernel (sqOpenQuotientMarking h U')) ⧸
        LinearMap.range (sqOpenQuotientBarToUniversalRelationTwo h U')) :=
  (LinearMap.range (sqOpenQuotientBarToUniversalRelationTwo h U')).mkQ.comp
    ((sqUniversalRelationModuleTransition h hUU').comp
      (sqOpenQuotientBarToUniversalRelationTwo h U))

/-- At one transition, range transport is equivalent to vanishing of its cokernel obstruction. -/
theorem sqUniversalBarInputTransitionRangeAt_iff_obstruction_eq_zero
    (h : ℕ) {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U') :
    SqUniversalBarInputTransitionRangeAt h hUU' ↔
      sqUniversalBarInputTransitionCokernelObstruction h hUU' = 0 := by
  let A := (sqUniversalRelationModuleTransition h hUU').comp
    (sqOpenQuotientBarToUniversalRelationTwo h U)
  let R := sqOpenQuotientBarToUniversalRelationTwo h U'
  constructor
  · intro hrange
    apply LinearMap.ext
    intro b
    change (LinearMap.range R).mkQ (A b) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hrange (LinearMap.mem_range_self A b)
  · intro hzero z hz
    obtain ⟨b, rfl⟩ := hz
    have hb := DFunLike.congr_fun hzero b
    change (LinearMap.range R).mkQ (A b) = 0 at hb
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hb
    exact hb

/-- Global range transport is precisely vanishing of every transition obstruction. -/
theorem sqUniversalBarInputTransitionRange_iff_obstruction_eq_zero (h : ℕ) :
    SqUniversalBarInputTransitionRange h ↔
      ∀ {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U'),
        sqUniversalBarInputTransitionCokernelObstruction h hUU' = 0 := by
  constructor
  · intro hrange U U' hUU'
    exact (sqUniversalBarInputTransitionRangeAt_iff_obstruction_eq_zero
      h hUU').mp (hrange hUU')
  · intro hzero U U' hUU'
    exact (sqUniversalBarInputTransitionRangeAt_iff_obstruction_eq_zero
      h hUU').mpr (hzero hUU')

/-- Explicit value of the obstruction on a reverse-two basis generator. -/
theorem sqUniversalBarInputTransitionCokernelObstruction_single
    (h : ℕ) {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U')
    (g q r : (DSq h : Type) ⧸ U.toSubgroup) (a : ZMod 2) :
    sqUniversalBarInputTransitionCokernelObstruction h hUU'
        (Finsupp.single (g, (q, r)) a) =
      (LinearMap.range (sqOpenQuotientBarToUniversalRelationTwo h U')).mkQ
        (Finsupp.single
          (modTwoQuotientTransition (DSq h : Type) hUU' g,
            sqOpenQuotientFreeRelationKernelMap h hUU'
              (relationDefect
                (sqOpenQuotientFreeEvaluation_surjective h U) q r)) a) := by
  change (LinearMap.range
      (sqOpenQuotientBarToUniversalRelationTwo h U')).mkQ
        (sqUniversalRelationModuleTransition h hUU'
          (finiteBarToUniversalRelationTwo
            (sqOpenQuotientMarking h U)
            (sqOpenQuotientFreeEvaluation_surjective h U)
            (Finsupp.single (g, (q, r)) a))) = _
  rw [finiteBarToUniversalRelationTwo_single,
    sqUniversalRelationModuleTransition_single]

/-- Finite generator criterion for transition range.  Although the cokernel itself has the
infinite universal relation alphabet, the obstruction domain is the finite bar-two module, so
only the displayed finite family of basis classes must vanish. -/
theorem sqUniversalBarInputTransitionRange_iff_generators
    (h : ℕ) :
    SqUniversalBarInputTransitionRange h ↔
      ∀ {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U')
        (g q r : (DSq h : Type) ⧸ U.toSubgroup),
        sqUniversalBarInputTransitionCokernelObstruction h hUU'
          (Finsupp.single (g, (q, r)) 1) = 0 := by
  rw [sqUniversalBarInputTransitionRange_iff_obstruction_eq_zero]
  constructor
  · intro hzero U U' hUU' g q r
    rw [hzero hUU']
    rfl
  · intro hgen U U' hUU'
    apply Finsupp.lhom_ext'
    intro p
    apply LinearMap.ext_ring
    rcases p with ⟨g, q, r⟩
    exact hgen hUU' g q r

/-- Cofinal weakening of transition range: after replacing the finer source by a still finer
quotient, its reverse-two outputs become representable at the fixed coarser target.  Unlike the
vacuous condition obtained by refining only a single target, this retains the original
transition `U ≤ U'` and asks for a refinement below `U`. -/
def SqUniversalBarInputTransitionEventuallyRange (h : ℕ) : Prop :=
  ∀ {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U'),
    ∃ W : OpenNormalSubgroup (DSq h : Type), ∃ hWU : W ≤ U,
      LinearMap.range
          ((sqUniversalRelationModuleTransition h (hWU.trans hUU')).comp
            (sqOpenQuotientBarToUniversalRelationTwo h W)) ≤
        LinearMap.range (sqOpenQuotientBarToUniversalRelationTwo h U')

/-- The additional coherence needed to turn pairwise eventual range into a cofiltered
range-good subsystem: once `U → U'` is range-good, every further refinement of `U` remains
range-good to `U'`.  Pairwise eventual range alone does not imply this stability. -/
def SqUniversalBarInputTransitionRangeDownwardStable (h : ℕ) : Prop :=
  ∀ {W U U' : OpenNormalSubgroup (DSq h : Type)}
    (hWU : W ≤ U) (hUU' : U ≤ U'),
    SqUniversalBarInputTransitionRangeAt h hUU' →
      SqUniversalBarInputTransitionRangeAt h (hWU.trans hUU')

/-- The simultaneous condition actually needed to make range-good transitions cofiltered:
every pair of quotients has one finer source whose maps to both are range-good. -/
def SqUniversalBarInputTransitionCommonRefinementRange (h : ℕ) : Prop :=
  ∀ U U' : OpenNormalSubgroup (DSq h : Type),
    ∃ W : OpenNormalSubgroup (DSq h : Type), ∃ hWU : W ≤ U, ∃ hWU' : W ≤ U',
      SqUniversalBarInputTransitionRangeAt h hWU ∧
        SqUniversalBarInputTransitionRangeAt h hWU'

/-- Exact obstruction form of the cofinal weakening. -/
theorem sqUniversalBarInputTransitionEventuallyRange_iff_obstruction
    (h : ℕ) :
    SqUniversalBarInputTransitionEventuallyRange h ↔
      ∀ {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U'),
        ∃ W : OpenNormalSubgroup (DSq h : Type), ∃ hWU : W ≤ U,
          sqUniversalBarInputTransitionCokernelObstruction h
            (hWU.trans hUU') = 0 := by
  constructor
  · intro hrange U U' hUU'
    obtain ⟨W, hWU, hrangeW⟩ := hrange hUU'
    exact ⟨W, hWU,
      (sqUniversalBarInputTransitionRangeAt_iff_obstruction_eq_zero
        h (hWU.trans hUU')).mp hrangeW⟩
  · intro hzero U U' hUU'
    obtain ⟨W, hWU, hzeroW⟩ := hzero hUU'
    exact ⟨W, hWU,
      (sqUniversalBarInputTransitionRangeAt_iff_obstruction_eq_zero
        h (hWU.trans hUU')).mpr hzeroW⟩

/-- The simultaneous common-refinement condition in exact cokernel-obstruction form. -/
theorem sqUniversalBarInputTransitionCommonRefinementRange_iff_obstruction
    (h : ℕ) :
    SqUniversalBarInputTransitionCommonRefinementRange h ↔
      ∀ U U' : OpenNormalSubgroup (DSq h : Type),
        ∃ W : OpenNormalSubgroup (DSq h : Type), ∃ hWU : W ≤ U, ∃ hWU' : W ≤ U',
          sqUniversalBarInputTransitionCokernelObstruction h hWU = 0 ∧
            sqUniversalBarInputTransitionCokernelObstruction h hWU' = 0 := by
  constructor
  · intro hrange U U'
    obtain ⟨W, hWU, hWU', hgoodU, hgoodU'⟩ := hrange U U'
    exact ⟨W, hWU, hWU',
      (sqUniversalBarInputTransitionRangeAt_iff_obstruction_eq_zero h hWU).mp hgoodU,
      (sqUniversalBarInputTransitionRangeAt_iff_obstruction_eq_zero h hWU').mp hgoodU'⟩
  · intro hzero U U'
    obtain ⟨W, hWU, hWU', hzeroU, hzeroU'⟩ := hzero U U'
    exact ⟨W, hWU, hWU',
      (sqUniversalBarInputTransitionRangeAt_iff_obstruction_eq_zero h hWU).mpr hzeroU,
      (sqUniversalBarInputTransitionRangeAt_iff_obstruction_eq_zero h hWU').mpr hzeroU'⟩

/-- A single transition is range-good exactly when its cokernel obstruction vanishes on the
finite bar-two basis. -/
theorem sqUniversalBarInputTransitionRangeAt_iff_generators
    (h : ℕ) {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U') :
    SqUniversalBarInputTransitionRangeAt h hUU' ↔
      ∀ (g q r : (DSq h : Type) ⧸ U.toSubgroup),
        sqUniversalBarInputTransitionCokernelObstruction h hUU'
          (Finsupp.single (g, (q, r)) 1) = 0 := by
  rw [sqUniversalBarInputTransitionRangeAt_iff_obstruction_eq_zero]
  constructor
  · intro hzero g q r
    rw [hzero]
    rfl
  · intro hgen
    apply Finsupp.lhom_ext'
    intro p
    apply LinearMap.ext_ring
    rcases p with ⟨g, q, r⟩
    exact hgen g q r

/-- Finite-generator form of simultaneous range-good common refinements. -/
theorem sqUniversalBarInputTransitionCommonRefinementRange_iff_generators
    (h : ℕ) :
    SqUniversalBarInputTransitionCommonRefinementRange h ↔
      ∀ U U' : OpenNormalSubgroup (DSq h : Type),
        ∃ W : OpenNormalSubgroup (DSq h : Type), ∃ hWU : W ≤ U, ∃ hWU' : W ≤ U',
          (∀ (g q r : (DSq h : Type) ⧸ W.toSubgroup),
            sqUniversalBarInputTransitionCokernelObstruction h hWU
              (Finsupp.single (g, (q, r)) 1) = 0) ∧
          (∀ (g q r : (DSq h : Type) ⧸ W.toSubgroup),
            sqUniversalBarInputTransitionCokernelObstruction h hWU'
              (Finsupp.single (g, (q, r)) 1) = 0) := by
  constructor
  · intro hrange U U'
    obtain ⟨W, hWU, hWU', hgoodU, hgoodU'⟩ := hrange U U'
    exact ⟨W, hWU, hWU',
      (sqUniversalBarInputTransitionRangeAt_iff_generators h hWU).mp hgoodU,
      (sqUniversalBarInputTransitionRangeAt_iff_generators h hWU').mp hgoodU'⟩
  · intro hgen U U'
    obtain ⟨W, hWU, hWU', hgenU, hgenU'⟩ := hgen U U'
    exact ⟨W, hWU, hWU',
      (sqUniversalBarInputTransitionRangeAt_iff_generators h hWU).mpr hgenU,
      (sqUniversalBarInputTransitionRangeAt_iff_generators h hWU').mpr hgenU'⟩

/-- Pairwise eventual range implies simultaneous common refinements once range-goodness is
stable under making the source finer. -/
theorem sqUniversalBarInputTransitionCommonRefinementRange_of_eventuallyRange_downwardStable
    {h : ℕ} (heventual : SqUniversalBarInputTransitionEventuallyRange h)
    (hstable : SqUniversalBarInputTransitionRangeDownwardStable h) :
    SqUniversalBarInputTransitionCommonRefinementRange h := by
  intro U U'
  let Z := U ⊓ U'
  obtain ⟨W, hWZ, hgoodWU⟩ := heventual (show Z ≤ U from inf_le_left)
  have hWU' : W ≤ U' := hWZ.trans inf_le_right
  obtain ⟨W', hW'W, hgoodW'U'⟩ := heventual hWU'
  have hgoodW'U : SqUniversalBarInputTransitionRangeAt h
      (hW'W.trans (hWZ.trans inf_le_left)) :=
    hstable hW'W (hWZ.trans inf_le_left) hgoodWU
  exact ⟨W', hW'W.trans (hWZ.trans inf_le_left), hW'W.trans hWU',
    hgoodW'U, hgoodW'U'⟩

/-- Cofinal vanishing is still a finite generator test at each chosen refinement. -/
theorem sqUniversalBarInputTransitionEventuallyRange_iff_generators
    (h : ℕ) :
    SqUniversalBarInputTransitionEventuallyRange h ↔
      ∀ {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U'),
        ∃ W : OpenNormalSubgroup (DSq h : Type), ∃ hWU : W ≤ U,
          ∀ (g q r : (DSq h : Type) ⧸ W.toSubgroup),
            sqUniversalBarInputTransitionCokernelObstruction h
              (hWU.trans hUU') (Finsupp.single (g, (q, r)) 1) = 0 := by
  rw [sqUniversalBarInputTransitionEventuallyRange_iff_obstruction]
  constructor
  · intro hzero U U' hUU'
    obtain ⟨W, hWU, hzeroW⟩ := hzero hUU'
    refine ⟨W, hWU, fun g q r => ?_⟩
    rw [hzeroW]
    rfl
  · intro hgen U U' hUU'
    obtain ⟨W, hWU, hgenW⟩ := hgen hUU'
    refine ⟨W, hWU, ?_⟩
    apply Finsupp.lhom_ext'
    intro p
    apply LinearMap.ext_ring
    rcases p with ⟨g, q, r⟩
    exact hgenW g q r

/-- Global transition range implies its cofinal weakening (take no additional refinement).
The converse is not used: exploiting the weaker premise would require rebuilding compactness on
a chosen cofinal subsystem. -/
theorem SqUniversalBarInputTransitionRange.toEventuallyRange
    {h : ℕ} (hrange : SqUniversalBarInputTransitionRange h) :
    SqUniversalBarInputTransitionEventuallyRange h := by
  intro U U' hUU'
  exact ⟨U, le_refl U, by simpa using hrange hUU'⟩

/-- Adding any bar-two chain at the coarser quotient cannot change the obstruction class.  Thus
a section-refinement homotopy made from coarser bar cells can represent the transported output
only if the original cokernel obstruction already vanishes. -/
theorem sqUniversalBarInputTransitionCokernelObstruction_add_coarserBar
    (h : ℕ) {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U')
    (b : FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup))
    (b' : FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U'.toSubgroup)) :
    (LinearMap.range (sqOpenQuotientBarToUniversalRelationTwo h U')).mkQ
        (sqUniversalRelationModuleTransition h hUU'
            (sqOpenQuotientBarToUniversalRelationTwo h U b) +
          sqOpenQuotientBarToUniversalRelationTwo h U' b') =
      sqUniversalBarInputTransitionCokernelObstruction h hUU' b := by
  rw [map_add]
  have hzero :
      (LinearMap.range (sqOpenQuotientBarToUniversalRelationTwo h U')).mkQ
        (sqOpenQuotientBarToUniversalRelationTwo h U' b') = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact LinearMap.mem_range_self _ b'
  rw [hzero, add_zero]
  rfl

/-- The explicit bar-two chain obtained from the corrected section coefficient through the
literal improved-relator Fox-to-bar map. -/
def SqOpenQuotientReverseSectionCoordinateSystem.sectionCorrectionBarTwo
    {h : ℕ} (S : SqOpenQuotientReverseSectionCoordinateSystem h)
    {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U') :
    FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup) →ₗ[ZMod 2]
      FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U'.toSubgroup) :=
  (sqOpenQuotientFoxToBarTwo h U').comp
    ((sqOpenQuotientSectionRefinementCorrection h (S.level hUU')).comp
      finiteModTwoBarBoundaryTwo)

/-- In particular, the canonical section-correction bar chain leaves the cokernel obstruction
unchanged.  The Fox-defect theorem controls the boundary image of this correction, but cannot
promote it to equality in the universal relation module. -/
theorem SqOpenQuotientReverseSectionCoordinateSystem.cokernelObstruction_add_sectionCorrectionBarTwo
    {h : ℕ} (S : SqOpenQuotientReverseSectionCoordinateSystem h)
    {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U')
    (b : FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup)) :
    (LinearMap.range (sqOpenQuotientBarToUniversalRelationTwo h U')).mkQ
        (sqUniversalRelationModuleTransition h hUU'
            (sqOpenQuotientBarToUniversalRelationTwo h U b) +
          sqOpenQuotientBarToUniversalRelationTwo h U'
            (S.sectionCorrectionBarTwo hUU' b)) =
      sqUniversalBarInputTransitionCokernelObstruction h hUU' b :=
  sqUniversalBarInputTransitionCokernelObstruction_add_coarserBar
    h hUU' b (S.sectionCorrectionBarTwo hUU' b)

/-- The range condition is exactly equivalent to a linear choice of transported bar inputs. -/
theorem sqUniversalBarInputTransitionRange_iff (h : ℕ) :
    SqUniversalBarInputTransitionRange h ↔
      SqUniversalBarInputTransitionLiftExists h := by
  classical
  constructor
  · intro hrange U U' hUU'
    let A := (sqUniversalRelationModuleTransition h hUU').comp
      (sqOpenQuotientBarToUniversalRelationTwo h U)
    let R := sqOpenQuotientBarToUniversalRelationTwo h U'
    let pre (p : ((DSq h : Type) ⧸ U.toSubgroup) ×
        (((DSq h : Type) ⧸ U.toSubgroup) ×
          ((DSq h : Type) ⧸ U.toSubgroup))) :
        FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U'.toSubgroup) :=
      Classical.choose
        (hrange hUU' (LinearMap.mem_range_self A (Finsupp.single p 1)))
    have hpre (p : ((DSq h : Type) ⧸ U.toSubgroup) ×
        (((DSq h : Type) ⧸ U.toSubgroup) ×
          ((DSq h : Type) ⧸ U.toSubgroup))) :
        R (pre p) = A (Finsupp.single p 1) :=
      Classical.choose_spec
        (hrange hUU' (LinearMap.mem_range_self A (Finsupp.single p 1)))
    let P : FiniteModTwoBarChainTwo
          ((DSq h : Type) ⧸ U.toSubgroup) →ₗ[ZMod 2]
        FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U'.toSubgroup) :=
      (Finsupp.lsum (ZMod 2)) fun p =>
        LinearMap.toSpanSingleton (ZMod 2) _ (pre p)
    refine ⟨P, ?_⟩
    apply Finsupp.lhom_ext'
    intro p
    apply LinearMap.ext_ring
    change R (P (Finsupp.single p 1)) = A (Finsupp.single p 1)
    rw [show P (Finsupp.single p 1) = pre p by
      simp [P, LinearMap.toSpanSingleton_apply]]
    exact hpre p
  · rintro hlift U U' hUU' z ⟨b, rfl⟩
    obtain ⟨P, hP⟩ := hlift hUU'
    refine ⟨P b, ?_⟩
    exact DFunLike.congr_fun hP b

/-- A range-good individual transition admits a linear lift on bar-two inputs. -/
theorem exists_sqUniversalBarInputTransitionLift_of_rangeAt
    (h : ℕ) {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U')
    (hrange : SqUniversalBarInputTransitionRangeAt h hUU') :
    ∃ P : FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup) →ₗ[ZMod 2]
        FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U'.toSubgroup),
      (sqOpenQuotientBarToUniversalRelationTwo h U').comp P =
        (sqUniversalRelationModuleTransition h hUU').comp
          (sqOpenQuotientBarToUniversalRelationTwo h U) := by
  classical
  let A := (sqUniversalRelationModuleTransition h hUU').comp
    (sqOpenQuotientBarToUniversalRelationTwo h U)
  let R := sqOpenQuotientBarToUniversalRelationTwo h U'
  let pre (p : ((DSq h : Type) ⧸ U.toSubgroup) ×
      (((DSq h : Type) ⧸ U.toSubgroup) ×
        ((DSq h : Type) ⧸ U.toSubgroup))) :
      FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U'.toSubgroup) :=
    Classical.choose (hrange (LinearMap.mem_range_self A (Finsupp.single p 1)))
  have hpre (p : ((DSq h : Type) ⧸ U.toSubgroup) ×
      (((DSq h : Type) ⧸ U.toSubgroup) ×
        ((DSq h : Type) ⧸ U.toSubgroup))) :
      R (pre p) = A (Finsupp.single p 1) :=
    Classical.choose_spec (hrange (LinearMap.mem_range_self A (Finsupp.single p 1)))
  let P : FiniteModTwoBarChainTwo
        ((DSq h : Type) ⧸ U.toSubgroup) →ₗ[ZMod 2]
      FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U'.toSubgroup) :=
    (Finsupp.lsum (ZMod 2)) fun p =>
      LinearMap.toSpanSingleton (ZMod 2) _ (pre p)
  refine ⟨P, ?_⟩
  apply Finsupp.lhom_ext'
  intro p
  apply LinearMap.ext_ring
  change R (P (Finsupp.single p 1)) = A (Finsupp.single p 1)
  rw [show P (Finsupp.single p 1) = pre p by
    simp [P, LinearMap.toSpanSingleton_apply]]
  exact hpre p

/-- The coupled defect associated to an arbitrary linear universal output at one quotient. -/
def sqFiniteUniversalOutputCocycleDefectAt
    (h : ℕ) {V U : OpenNormalSubgroup (DSq h : Type)}
    (hUV : U.toSubgroup ≤ V.toSubgroup)
    (output : SqAdjointInputThree h V →ₗ[ZMod 2]
      RegularModTwoRelationModule
        ((DSq h : Type) ⧸ U.toSubgroup)
        (FreeRelationKernel (sqOpenQuotientMarking h U))) :
    SqAdjointInputThree h V →ₗ[ZMod 2]
      FiniteModTwoBarCochainThree ((DSq h : Type) ⧸ U.toSubgroup) :=
  sqFiniteUniversalThreeAdjointCocycleTargetAt h hUV +
    (finiteUniversalRelationThreeFiniteSupportCorrection
      (sqOpenQuotientMarking h U)
      (sqOpenQuotientFreeEvaluation_surjective h U)).comp output

/-- The preceding linear map is exactly the raw bar defect plus universal finite-support defect
used in the cancellation fields. -/
theorem sqFiniteUniversalOutputCocycleDefectAt_eq_explicit
    (h : ℕ) {V U : OpenNormalSubgroup (DSq h : Type)}
    (hUV : U.toSubgroup ≤ V.toSubgroup)
    (output : SqAdjointInputThree h V →ₗ[ZMod 2]
      RegularModTwoRelationModule
        ((DSq h : Type) ⧸ U.toSubgroup)
        (FreeRelationKernel (sqOpenQuotientMarking h U)))
    (c : SqAdjointInputThree h V) :
    sqFiniteUniversalOutputCocycleDefectAt h hUV output c =
      finiteBarHomotopyTwoAdjointBarDefect
          (sqOpenQuotientMarking h U)
          (sqOpenQuotientFreeEvaluation_surjective h U)
          (sqFiniteModTwoBarRefineThree h hUV c) +
        finiteUniversalThreeAdjointFiniteSupportDefect
          (sqOpenQuotientMarking h U)
          (sqOpenQuotientFreeEvaluation_surjective h U)
          (sqFiniteModTwoBarRefineThree h hUV c) (output c) := by
  funext a
  simp only [sqFiniteUniversalOutputCocycleDefectAt,
    sqFiniteUniversalThreeAdjointCocycleTargetAt,
    finiteUniversalThreeAdjointCocycleTarget,
    finiteUniversalThreeAdjointFiniteSupportDefect,
    LinearMap.add_apply, LinearMap.comp_apply]
  change
    (finiteUniversalForwardReverseThreeCochainCorrection
          (sqOpenQuotientMarking h U)
          (sqOpenQuotientFreeEvaluation_surjective h U)
          (sqFiniteModTwoBarRefineThree h hUV c) a +
        finiteBarHomotopyTwoAdjointBarDefect
          (sqOpenQuotientMarking h U)
          (sqOpenQuotientFreeEvaluation_surjective h U)
          (sqFiniteModTwoBarRefineThree h hUV c) a) +
      finiteUniversalRelationThreeFiniteSupportCorrection
        (sqOpenQuotientMarking h U)
        (sqOpenQuotientFreeEvaluation_surjective h U) (output c) a =
    finiteBarHomotopyTwoAdjointBarDefect
        (sqOpenQuotientMarking h U)
        (sqOpenQuotientFreeEvaluation_surjective h U)
        (sqFiniteModTwoBarRefineThree h hUV c) a +
      (finiteUniversalForwardReverseThreeCochainCorrection
          (sqOpenQuotientMarking h U)
          (sqOpenQuotientFreeEvaluation_surjective h U)
          (sqFiniteModTwoBarRefineThree h hUV c) a +
        finiteUniversalRelationThreeFiniteSupportCorrection
          (sqOpenQuotientMarking h U)
          (sqOpenQuotientFreeEvaluation_surjective h U) (output c) a)
  abel

/-- Kernel-inclusion form of cancellation transport.  The source must be both an input cocycle
and a zero of the finer coupled defect; then it is a zero of the transported coarser defect. -/
def SqUniversalBarInputCocycleCancellationTransitionKernel
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type)) : Prop :=
  ∀ {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U')
    (B : SqAdjointInputThree h V →ₗ[ZMod 2]
      FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup))
    (hU'V : U'.toSubgroup ≤ V.toSubgroup),
    let d := (finiteModTwoBarDThree
      ((DSq h : Type) ⧸ V.toSubgroup)).toZModLinearMap 2
    let output := (sqOpenQuotientBarToUniversalRelationTwo h U).comp B
    let source := sqFiniteUniversalOutputCocycleDefectAt h
      (hUU'.trans hU'V) output
    let target := sqFiniteUniversalOutputCocycleDefectAt h hU'V
      ((sqUniversalRelationModuleTransition h hUU').comp output)
    LinearMap.ker d ⊓ LinearMap.ker source ≤ LinearMap.ker target

/-- The remaining adjoint coherence is a zero-locus statement on concrete bar inputs.  If a
bar input cancels the coupled defect at a finer quotient, its transported universal output must
cancel the coupled defect at the coarser quotient.  There is no direct cochain pushforward with
which to replace this implication by equality: both cochains are pullbacks from `V`. -/
def SqUniversalBarInputCocycleCancellationTransitionClosed
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type)) : Prop :=
  ∀ {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U')
    (B : SqAdjointInputThree h V →ₗ[ZMod 2]
      FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup))
    (hU'V : U'.toSubgroup ≤ V.toSubgroup)
    (c : SqAdjointInputThree h V),
    finiteModTwoBarDThree ((DSq h : Type) ⧸ V.toSubgroup) c = 0 →
      finiteBarHomotopyTwoAdjointBarDefect
          (sqOpenQuotientMarking h U)
          (sqOpenQuotientFreeEvaluation_surjective h U)
          (sqFiniteModTwoBarRefineThree h (hUU'.trans hU'V) c) +
        finiteUniversalThreeAdjointFiniteSupportDefect
          (sqOpenQuotientMarking h U)
          (sqOpenQuotientFreeEvaluation_surjective h U)
          (sqFiniteModTwoBarRefineThree h (hUU'.trans hU'V) c)
          (sqOpenQuotientBarToUniversalRelationTwo h U (B c)) = 0 →
      finiteBarHomotopyTwoAdjointBarDefect
          (sqOpenQuotientMarking h U')
          (sqOpenQuotientFreeEvaluation_surjective h U')
          (sqFiniteModTwoBarRefineThree h hU'V c) +
        finiteUniversalThreeAdjointFiniteSupportDefect
          (sqOpenQuotientMarking h U')
          (sqOpenQuotientFreeEvaluation_surjective h U')
          (sqFiniteModTwoBarRefineThree h hU'V c)
          (sqUniversalRelationModuleTransition h hUU'
            (sqOpenQuotientBarToUniversalRelationTwo h U (B c))) = 0

/-- The implication and finite kernel-inclusion formulations of cancellation transport are
equivalent. -/
theorem sqUniversalBarInputCocycleCancellationTransitionKernel_iff
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type)) :
    SqUniversalBarInputCocycleCancellationTransitionKernel h V ↔
      SqUniversalBarInputCocycleCancellationTransitionClosed h V := by
  constructor
  · intro hker U U' hUU' B hU'V c hc hsource
    let d := (finiteModTwoBarDThree
      ((DSq h : Type) ⧸ V.toSubgroup)).toZModLinearMap 2
    let output := (sqOpenQuotientBarToUniversalRelationTwo h U).comp B
    let source := sqFiniteUniversalOutputCocycleDefectAt h
      (hUU'.trans hU'V) output
    let target := sqFiniteUniversalOutputCocycleDefectAt h hU'V
      ((sqUniversalRelationModuleTransition h hUU').comp output)
    have hdc : c ∈ LinearMap.ker d := by
      rw [LinearMap.mem_ker]
      simpa [d] using hc
    have hsc : c ∈ LinearMap.ker source := by
      rw [LinearMap.mem_ker]
      rw [sqFiniteUniversalOutputCocycleDefectAt_eq_explicit]
      exact hsource
    have htc := hker hUU' B hU'V ⟨hdc, hsc⟩
    rw [LinearMap.mem_ker] at htc
    rw [sqFiniteUniversalOutputCocycleDefectAt_eq_explicit] at htc
    exact htc
  · intro hclosed U U' hUU' B hU'V
    dsimp only
    intro c hc
    rcases hc with ⟨hdc, hsource⟩
    have hdc' := (LinearMap.mem_ker).mp hdc
    have hsource' := (LinearMap.mem_ker).mp hsource
    rw [sqFiniteUniversalOutputCocycleDefectAt_eq_explicit] at hsource'
    apply (LinearMap.mem_ker).mpr
    rw [sqFiniteUniversalOutputCocycleDefectAt_eq_explicit]
    exact hclosed hUU' B hU'V c (by simpa using hdc') hsource'

/-- The exact transition-closure premise.  Pushforward of a candidate universal output is
required to remain bar-representable and to retain cocycle cancellation at the coarser level.
Fox-zero preservation is automatic from naturality of the universal Fox boundary. -/
def SqUniversalCocycleOutputTransitionClosed
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type)) : Prop :=
  ∀ {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U')
    (x : SqUniversalCocycleOutputFiber h V U),
    (∃ B' : SqAdjointInputThree h V →ₗ[ZMod 2]
        FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U'.toSubgroup),
      (sqUniversalRelationModuleTransition h hUU').comp x.output =
        (finiteBarToUniversalRelationTwo
          (sqOpenQuotientMarking h U')
          (sqOpenQuotientFreeEvaluation_surjective h U')).comp B') ∧
    (∀ (hU'V : U'.toSubgroup ≤ V.toSubgroup)
      (c : SqAdjointInputThree h V),
      finiteModTwoBarDThree ((DSq h : Type) ⧸ V.toSubgroup) c = 0 →
        finiteBarHomotopyTwoAdjointBarDefect
            (sqOpenQuotientMarking h U')
            (sqOpenQuotientFreeEvaluation_surjective h U')
            (sqFiniteModTwoBarRefineThree h hU'V c) +
          finiteUniversalThreeAdjointFiniteSupportDefect
            (sqOpenQuotientMarking h U')
            (sqOpenQuotientFreeEvaluation_surjective h U')
            (sqFiniteModTwoBarRefineThree h hU'V c)
            (sqUniversalRelationModuleTransition h hUU' (x.output c)) = 0)

/-- Fox-zero is the automatic part of transition closure. -/
theorem sqUniversalRelationModuleTransition_fox_zero
    {h : ℕ} {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U')
    (u : RegularModTwoRelationModule
      ((DSq h : Type) ⧸ U.toSubgroup)
      (FreeRelationKernel (sqOpenQuotientMarking h U)))
    (hu : (finiteUniversalRelationFoxBoundary
      (sqOpenQuotientMarking h U)).map u = 0) :
    (finiteUniversalRelationFoxBoundary
      (sqOpenQuotientMarking h U')).map
        (sqUniversalRelationModuleTransition h hUU' u) = 0 := by
  have hnatural := sqUniversalRelationFoxBoundary_natural h hUU' u
  rw [hu, map_zero] at hnatural
  exact hnatural.symm

/-- The two concrete obligations above imply the abstract fiber transition-closure premise.
Bar-input range supplies a linear coarser representative; cancellation transport supplies the
only remaining field.  Fox-zero is not assumed, since it is automatic by naturality. -/
theorem sqUniversalCocycleOutputTransitionClosed_of_barInputCoherence
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hrange : SqUniversalBarInputTransitionRange h)
    (hcancel : SqUniversalBarInputCocycleCancellationTransitionClosed h V) :
    SqUniversalCocycleOutputTransitionClosed h V := by
  classical
  have hlift : SqUniversalBarInputTransitionLiftExists h :=
    (sqUniversalBarInputTransitionRange_iff h).mp hrange
  intro U U' hUU' x
  let B : SqAdjointInputThree h V →ₗ[ZMod 2]
      FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup) :=
    Classical.choose x.bar_representable
  have hB : x.output =
      (sqOpenQuotientBarToUniversalRelationTwo h U).comp B :=
    Classical.choose_spec x.bar_representable
  obtain ⟨P, hP⟩ := hlift hUU'
  constructor
  · refine ⟨P.comp B, ?_⟩
    apply LinearMap.ext
    intro c
    have hBc := DFunLike.congr_fun hB c
    simp only [LinearMap.comp_apply] at hBc ⊢
    rw [hBc]
    exact (DFunLike.congr_fun hP (B c)).symm
  · intro hU'V c hc
    have hsource := x.cancels_on_refinements (hUU'.trans hU'V) c hc
    have hBc := DFunLike.congr_fun hB c
    simp only [LinearMap.comp_apply] at hBc
    rw [hBc] at hsource ⊢
    exact hcancel hUU' B hU'V c hc hsource

/-- Kernel-inclusion version of the concrete transition-closure constructor. -/
theorem sqUniversalCocycleOutputTransitionClosed_of_barInputKernelCoherence
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hrange : SqUniversalBarInputTransitionRange h)
    (hkernel : SqUniversalBarInputCocycleCancellationTransitionKernel h V) :
    SqUniversalCocycleOutputTransitionClosed h V :=
  sqUniversalCocycleOutputTransitionClosed_of_barInputCoherence h V hrange
    ((sqUniversalBarInputCocycleCancellationTransitionKernel_iff h V).mp hkernel)

/-- Push a candidate fiber point to a coarser quotient under the exact closure premise. -/
noncomputable def sqUniversalCocycleOutputFiberTransition
    {h : ℕ} {V U U' : OpenNormalSubgroup (DSq h : Type)}
    (hclosed : SqUniversalCocycleOutputTransitionClosed h V)
    (hUU' : U ≤ U') :
    SqUniversalCocycleOutputFiber h V U →
      SqUniversalCocycleOutputFiber h V U' := fun x => by
  let output' := (sqUniversalRelationModuleTransition h hUU').comp x.output
  refine {
    output := output'
    bar_representable := (hclosed hUU' x).1
    fox_zero_on_cocycles := fun c hc => ?_
    cancels_on_refinements := (hclosed hUU' x).2
  }
  have hfox := sqUniversalRelationFoxBoundary_natural h hUU' (x.output c)
  rw [x.fox_zero_on_cocycles c hc, map_zero] at hfox
  exact hfox.symm

@[simp] theorem sqUniversalCocycleOutputFiberTransition_output
    {h : ℕ} {V U U' : OpenNormalSubgroup (DSq h : Type)}
    (hclosed : SqUniversalCocycleOutputTransitionClosed h V)
    (hUU' : U ≤ U') (x : SqUniversalCocycleOutputFiber h V U) :
    (sqUniversalCocycleOutputFiberTransition hclosed hUU' x).output =
      (sqUniversalRelationModuleTransition h hUU').comp x.output := by
  rfl

/-- Universal relation-module transition is the identity at an identity refinement. -/
theorem sqUniversalRelationModuleTransition_id
    (h : ℕ) (U : OpenNormalSubgroup (DSq h : Type))
    (c : RegularModTwoRelationModule
      ((DSq h : Type) ⧸ U.toSubgroup)
      (FreeRelationKernel (sqOpenQuotientMarking h U))) :
    sqUniversalRelationModuleTransition h (le_refl U) c = c := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add p a c hp ha ih =>
      rcases p with ⟨g, r⟩
      simp only [map_add, ih, sqUniversalRelationModuleTransition_single]
      congr 2
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup g
      rfl

/-- Universal relation-module transitions compose along refinement towers. -/
theorem sqUniversalRelationModuleTransition_comp
    (h : ℕ) {U U' U'' : OpenNormalSubgroup (DSq h : Type)}
    (hUU' : U ≤ U') (hU'U'' : U' ≤ U'')
    (c : RegularModTwoRelationModule
      ((DSq h : Type) ⧸ U.toSubgroup)
      (FreeRelationKernel (sqOpenQuotientMarking h U))) :
    sqUniversalRelationModuleTransition h hU'U''
        (sqUniversalRelationModuleTransition h hUU' c) =
      sqUniversalRelationModuleTransition h (hUU'.trans hU'U'') c := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add p a c hp ha ih =>
      rcases p with ⟨g, r⟩
      simp only [map_add, ih, sqUniversalRelationModuleTransition_single]
      congr 2
      apply Prod.ext
      · exact DFunLike.congr_fun
          (modTwoQuotientTransition_comp (DSq h : Type) hUU' hU'U'') g
      · apply Subtype.ext
        rfl

/-! ## The cofinal category of range-good transitions -/

theorem sqUniversalBarInputTransitionRangeAt_id
    (h : ℕ) (U : OpenNormalSubgroup (DSq h : Type)) :
    SqUniversalBarInputTransitionRangeAt h (le_refl U) := by
  intro z hz
  obtain ⟨b, rfl⟩ := hz
  refine ⟨b, ?_⟩
  simpa only [LinearMap.comp_apply] using
    (sqUniversalRelationModuleTransition_id h U
      (sqOpenQuotientBarToUniversalRelationTwo h U b)).symm

theorem sqUniversalBarInputTransitionRangeAt_comp
    (h : ℕ) {U U' U'' : OpenNormalSubgroup (DSq h : Type)}
    (hUU' : U ≤ U') (hU'U'' : U' ≤ U'')
    (hgood₁ : SqUniversalBarInputTransitionRangeAt h hUU')
    (hgood₂ : SqUniversalBarInputTransitionRangeAt h hU'U'') :
    SqUniversalBarInputTransitionRangeAt h (hUU'.trans hU'U'') := by
  intro z hz
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨b', hb'⟩ := hgood₁ (LinearMap.mem_range_self
    ((sqUniversalRelationModuleTransition h hUU').comp
      (sqOpenQuotientBarToUniversalRelationTwo h U)) b)
  obtain ⟨b'', hb''⟩ := hgood₂ (LinearMap.mem_range_self
    ((sqUniversalRelationModuleTransition h hU'U'').comp
      (sqOpenQuotientBarToUniversalRelationTwo h U')) b')
  refine ⟨b'', ?_⟩
  calc
    sqOpenQuotientBarToUniversalRelationTwo h U'' b'' =
        sqUniversalRelationModuleTransition h hU'U''
          (sqOpenQuotientBarToUniversalRelationTwo h U' b') := hb''
    _ = sqUniversalRelationModuleTransition h hU'U''
          (sqUniversalRelationModuleTransition h hUU'
            (sqOpenQuotientBarToUniversalRelationTwo h U b)) :=
      congrArg (sqUniversalRelationModuleTransition h hU'U'') hb'
    _ = sqUniversalRelationModuleTransition h (hUU'.trans hU'U'')
          (sqOpenQuotientBarToUniversalRelationTwo h U b) :=
      sqUniversalRelationModuleTransition_comp h hUU' hU'U'' _

/-- Same open-normal objects, but only range-good quotient transitions are retained. -/
structure SqUniversalBarTransitionIndex (h : ℕ) where
  subgroup : OpenNormalSubgroup (DSq h : Type)

instance (h : ℕ) : Nonempty (SqUniversalBarTransitionIndex h) :=
  ⟨⟨⟨⊤, Subgroup.normal_top⟩⟩⟩

def SqUniversalBarTransitionHom {h : ℕ}
    (X Y : SqUniversalBarTransitionIndex h) :=
  {hXY : X.subgroup ≤ Y.subgroup //
    SqUniversalBarInputTransitionRangeAt h hXY}

instance {h : ℕ} (X Y : SqUniversalBarTransitionIndex h) :
    Subsingleton (SqUniversalBarTransitionHom X Y) := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

instance sqUniversalBarTransitionIndexCategory (h : ℕ) :
    Category (SqUniversalBarTransitionIndex h) where
  Hom := SqUniversalBarTransitionHom
  id X := ⟨le_refl X.subgroup,
    sqUniversalBarInputTransitionRangeAt_id h X.subgroup⟩
  comp f g := ⟨f.1.trans g.1,
    sqUniversalBarInputTransitionRangeAt_comp h f.1 g.1 f.2 g.2⟩
  assoc _ _ _ := Subsingleton.elim _ _
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _

/-- Simultaneous range-good common refinements are exactly what the preorder-valued
range-good transition category needs for cofilteredness (parallel arrows are subsingletons). -/
@[reducible] def sqUniversalBarTransitionIndexIsCofilteredOrEmptyOfCommonRefinement
    (h : ℕ) (hcommon : SqUniversalBarInputTransitionCommonRefinementRange h) :
    IsCofilteredOrEmpty (SqUniversalBarTransitionIndex h) where
  cone_objs X Y := by
    obtain ⟨W, hWX, hWY, hgoodX, hgoodY⟩ := hcommon X.subgroup Y.subgroup
    exact ⟨⟨W⟩, ⟨hWX, hgoodX⟩, ⟨hWY, hgoodY⟩, trivial⟩
  cone_maps := by
    intro X Y f g
    refine ⟨X, 𝟙 X, ?_⟩
    apply Subtype.ext
    exact Subsingleton.elim _ _

/-- Convenient sufficient instance obtained from pairwise eventual range and downward
stability. -/
@[reducible] def sqUniversalBarTransitionIndexIsCofilteredOrEmpty
    (h : ℕ) (heventual : SqUniversalBarInputTransitionEventuallyRange h)
    (hstable : SqUniversalBarInputTransitionRangeDownwardStable h) :
    IsCofilteredOrEmpty (SqUniversalBarTransitionIndex h) :=
  sqUniversalBarTransitionIndexIsCofilteredOrEmptyOfCommonRefinement h
    (sqUniversalBarInputTransitionCommonRefinementRange_of_eventuallyRange_downwardStable
      heventual hstable)

/-- A range-good transition pushes a local fiber under the cancellation-kernel premise. -/
noncomputable def sqUniversalCocycleOutputFiberTransitionOfRange
    {h : ℕ} {V U U' : OpenNormalSubgroup (DSq h : Type)}
    (hkernel : SqUniversalBarInputCocycleCancellationTransitionKernel h V)
    (hUU' : U ≤ U') (hrange : SqUniversalBarInputTransitionRangeAt h hUU') :
    SqUniversalCocycleOutputFiber h V U →
      SqUniversalCocycleOutputFiber h V U' := fun x => by
  classical
  let B : SqAdjointInputThree h V →ₗ[ZMod 2]
      FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup) :=
    Classical.choose x.bar_representable
  have hB : x.output =
      (sqOpenQuotientBarToUniversalRelationTwo h U).comp B :=
    Classical.choose_spec x.bar_representable
  let hPexists := exists_sqUniversalBarInputTransitionLift_of_rangeAt
    h hUU' hrange
  let P := Classical.choose hPexists
  have hP := Classical.choose_spec hPexists
  let output' := (sqUniversalRelationModuleTransition h hUU').comp x.output
  refine {
    output := output'
    bar_representable := ⟨P.comp B, ?_⟩
    fox_zero_on_cocycles := fun c hc => ?_
    cancels_on_refinements := fun hU'V c hc => ?_
  }
  · apply LinearMap.ext
    intro c
    have hBc := DFunLike.congr_fun hB c
    simp only [LinearMap.comp_apply] at hBc ⊢
    change sqUniversalRelationModuleTransition h hUU' (x.output c) =
      sqOpenQuotientBarToUniversalRelationTwo h U' (P (B c))
    rw [hBc]
    exact (DFunLike.congr_fun hP (B c)).symm
  · exact sqUniversalRelationModuleTransition_fox_zero hUU' (x.output c)
      (x.fox_zero_on_cocycles c hc)
  · have hcancel : SqUniversalBarInputCocycleCancellationTransitionClosed h V :=
      (sqUniversalBarInputCocycleCancellationTransitionKernel_iff h V).mp hkernel
    have hsource := x.cancels_on_refinements (hUU'.trans hU'V) c hc
    have hBc := DFunLike.congr_fun hB c
    simp only [LinearMap.comp_apply] at hBc
    rw [hBc] at hsource
    change finiteBarHomotopyTwoAdjointBarDefect
          (sqOpenQuotientMarking h U')
          (sqOpenQuotientFreeEvaluation_surjective h U')
          (sqFiniteModTwoBarRefineThree h hU'V c) +
        finiteUniversalThreeAdjointFiniteSupportDefect
          (sqOpenQuotientMarking h U')
          (sqOpenQuotientFreeEvaluation_surjective h U')
          (sqFiniteModTwoBarRefineThree h hU'V c)
          (sqUniversalRelationModuleTransition h hUU' (x.output c)) = 0
    rw [hBc]
    exact hcancel hUU' B hU'V c hc hsource

@[simp] theorem sqUniversalCocycleOutputFiberTransitionOfRange_output
    {h : ℕ} {V U U' : OpenNormalSubgroup (DSq h : Type)}
    (hkernel : SqUniversalBarInputCocycleCancellationTransitionKernel h V)
    (hUU' : U ≤ U') (hrange : SqUniversalBarInputTransitionRangeAt h hUU')
    (x : SqUniversalCocycleOutputFiber h V U) :
    (sqUniversalCocycleOutputFiberTransitionOfRange hkernel hUU' hrange x).output =
      (sqUniversalRelationModuleTransition h hUU').comp x.output := by
  rfl

/-- The finite fibers form a functor on the cofinal category of range-good transitions. -/
noncomputable def sqUniversalCocycleOutputGoodTransitionFunctor
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hkernel : SqUniversalBarInputCocycleCancellationTransitionKernel h V) :
    SqUniversalBarTransitionIndex h ⥤ Type where
  obj U := SqUniversalCocycleOutputFiber h V U.subgroup
  map f := ↾(sqUniversalCocycleOutputFiberTransitionOfRange hkernel f.1 f.2)
  map_id U := by
    ext x c z
    change ((sqUniversalCocycleOutputFiberTransitionOfRange hkernel
      (𝟙 U : U ⟶ U).1 (𝟙 U : U ⟶ U).2 x).output c) z = (x.output c) z
    rw [sqUniversalCocycleOutputFiberTransitionOfRange_output]
    exact congrArg (fun y => y z)
      (sqUniversalRelationModuleTransition_id h U.subgroup (x.output c))
  map_comp f g := by
    ext x c z
    change ((sqUniversalCocycleOutputFiberTransitionOfRange hkernel
        (f ≫ g).1 (f ≫ g).2 x).output c) z =
      ((sqUniversalCocycleOutputFiberTransitionOfRange hkernel g.1 g.2
        (sqUniversalCocycleOutputFiberTransitionOfRange hkernel f.1 f.2 x)).output c) z
    rw [sqUniversalCocycleOutputFiberTransitionOfRange_output,
      sqUniversalCocycleOutputFiberTransitionOfRange_output,
      sqUniversalCocycleOutputFiberTransitionOfRange_output]
    exact congrArg (fun y => y z)
      (sqUniversalRelationModuleTransition_comp h f.1 g.1 (x.output c)).symm

/-- The finite cocycle-output fibers form a cofiltered functor once the exact transition-closure
equations are supplied. -/
noncomputable def sqUniversalCocycleOutputFiberFunctor
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hclosed : SqUniversalCocycleOutputTransitionClosed h V) :
    OpenNormalSubgroup (DSq h : Type) ⥤ Type where
  obj U := SqUniversalCocycleOutputFiber h V U
  map f := ↾(sqUniversalCocycleOutputFiberTransition hclosed (leOfHom f))
  map_id U := by
    ext x c z
    exact congrArg (fun y => y z)
      (sqUniversalRelationModuleTransition_id h U (x.output c))
  map_comp f g := by
    ext x c z
    exact congrArg (fun y => y z)
      (sqUniversalRelationModuleTransition_comp h
        (leOfHom f) (leOfHom g) (x.output c)).symm

/-- Output of the finite compactness argument: a literally compatible universal bar syzygy,
with completed Fox boundary zero on input cocycles and with the required cancellation at the
input quotient. -/
structure SqCompatibleUniversalCocycleCancellingSyzygyAt
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type)) where
  universalSyzygy : SqCompatibleFiniteUniversalBarSyzygyAt h V
  fox_zero_on_cocycles : ∀ c,
    finiteModTwoBarDThree ((DSq h : Type) ⧸ V.toSubgroup) c = 0 →
      universalSyzygy.toCompletedFox c = 0
  cancels_at_input : ∀ c,
    finiteModTwoBarDThree ((DSq h : Type) ⧸ V.toSubgroup) c = 0 →
      finiteBarHomotopyTwoAdjointBarDefect
          (sqOpenQuotientMarking h V)
          (sqOpenQuotientFreeEvaluation_surjective h V)
          (sqFiniteModTwoBarRefineThree h (le_refl V.toSubgroup) c) +
        finiteUniversalThreeAdjointFiniteSupportDefect
          (sqOpenQuotientMarking h V)
          (sqOpenQuotientFreeEvaluation_surjective h V)
          (sqFiniteModTwoBarRefineThree h (le_refl V.toSubgroup) c)
          (universalSyzygy.coordinate V c) = 0

/-- Concrete cofinal local obligation: below every requested quotient, find a common
refinement of it and the input quotient where the coupled target lifts through the correction
map restricted to the Fox kernel. -/
def SqFiniteUniversalThreeAdjointCocycleSyzygyBarCofinalRangeAt
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type)) : Prop :=
  ∀ U : OpenNormalSubgroup (DSq h : Type),
    ∃ W : OpenNormalSubgroup (DSq h : Type), ∃ _hWU : W ≤ U,
      ∃ hWV : W ≤ V,
        SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeAt h V W hWV

/-- The local condition exactly synchronized with the range-good subsystem: below each
requested quotient there is a range-good source where the Fox-kernel lifting problem is
solvable. -/
def SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeGoodCofinalAt
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type)) : Prop :=
  ∀ U : OpenNormalSubgroup (DSq h : Type),
    ∃ W : OpenNormalSubgroup (DSq h : Type), ∃ hWU : W ≤ U,
      SqUniversalBarInputTransitionRangeAt h hWU ∧
        ∃ hWV : W ≤ V,
          SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeAt h V W hWV

/-- Ordinary cofinal local solvability becomes range-good cofinal solvability under eventual
range and downward stability. -/
theorem sqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeGoodCofinalAt_of_eventualStable
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (hlocal : SqFiniteUniversalThreeAdjointCocycleSyzygyBarCofinalRangeAt h V)
    (heventual : SqUniversalBarInputTransitionEventuallyRange h)
    (hstable : SqUniversalBarInputTransitionRangeDownwardStable h) :
    SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeGoodCofinalAt h V := by
  intro U
  obtain ⟨W, hWU, hgoodWU⟩ := heventual (le_refl U)
  obtain ⟨Y, hYW, hYV, hrangeY⟩ := hlocal W
  exact ⟨Y, hYW.trans (hWU.trans (le_refl U)),
    hstable hYW (hWU.trans (le_refl U)) hgoodWU, hYV, hrangeY⟩

/-- Exact obstruction form of range-good cofinal local solvability. -/
theorem sqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeGoodCofinalAt_iff_obstruction
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type)) :
    SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeGoodCofinalAt h V ↔
      ∀ U : OpenNormalSubgroup (DSq h : Type),
        ∃ W : OpenNormalSubgroup (DSq h : Type), ∃ hWU : W ≤ U,
          sqUniversalBarInputTransitionCokernelObstruction h hWU = 0 ∧
            ∃ hWV : W ≤ V,
              SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeAt h V W hWV := by
  constructor
  · intro hrange U
    obtain ⟨W, hWU, hgood, hWV, hlocal⟩ := hrange U
    exact ⟨W, hWU,
      (sqUniversalBarInputTransitionRangeAt_iff_obstruction_eq_zero h hWU).mp hgood,
      hWV, hlocal⟩
  · intro hzero U
    obtain ⟨W, hWU, hzeroW, hWV, hlocal⟩ := hzero U
    exact ⟨W, hWU,
      (sqUniversalBarInputTransitionRangeAt_iff_obstruction_eq_zero h hWU).mpr hzeroW,
      hWV, hlocal⟩

/-- Finite-generator form of range-good cofinal local solvability. -/
theorem sqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeGoodCofinalAt_iff_generators
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type)) :
    SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeGoodCofinalAt h V ↔
      ∀ U : OpenNormalSubgroup (DSq h : Type),
        ∃ W : OpenNormalSubgroup (DSq h : Type), ∃ hWU : W ≤ U,
          (∀ (g q r : (DSq h : Type) ⧸ W.toSubgroup),
            sqUniversalBarInputTransitionCokernelObstruction h hWU
              (Finsupp.single (g, (q, r)) 1) = 0) ∧
            ∃ hWV : W ≤ V,
              SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeAt h V W hWV := by
  constructor
  · intro hrange U
    obtain ⟨W, hWU, hgood, hWV, hlocal⟩ := hrange U
    exact ⟨W, hWU,
      (sqUniversalBarInputTransitionRangeAt_iff_generators h hWU).mp hgood,
      hWV, hlocal⟩
  · intro hgen U
    obtain ⟨W, hWU, hgenW, hWV, hlocal⟩ := hgen U
    exact ⟨W, hWU,
      (sqUniversalBarInputTransitionRangeAt_iff_generators h hWU).mpr hgenW,
      hWV, hlocal⟩

/-- **Finite cofiltered compactness for the corrected universal outputs.** Transition closure
and nonemptiness of every finite fiber produce a compatible universal syzygy.  No surjectivity
of transition maps is assumed. -/
theorem nonempty_sqCompatibleUniversalCocycleCancellingSyzygyAt_of_fibers
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hclosed : SqUniversalCocycleOutputTransitionClosed h V)
    (hnonempty : ∀ U : OpenNormalSubgroup (DSq h : Type),
      Nonempty (SqUniversalCocycleOutputFiber h V U)) :
    Nonempty (SqCompatibleUniversalCocycleCancellingSyzygyAt h V) := by
  classical
  let F := sqUniversalCocycleOutputFiberFunctor h V hclosed
  letI (U : OpenNormalSubgroup (DSq h : Type)) : Nonempty (F.obj U) :=
    hnonempty U
  letI (U : OpenNormalSubgroup (DSq h : Type)) : Finite (F.obj U) :=
    SqUniversalCocycleOutputFiber.instFinite h V U
  obtain ⟨sec, hsec⟩ := nonempty_sections_of_finite_cofiltered_system F
  let barRepresentative (U : OpenNormalSubgroup (DSq h : Type)) :
      SqAdjointInputThree h V →ₗ[ZMod 2]
        FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup) :=
    Classical.choose (sec U).bar_representable
  have hbarRepresentative (U : OpenNormalSubgroup (DSq h : Type)) :
      (sec U).output =
        (finiteBarToUniversalRelationTwo
          (sqOpenQuotientMarking h U)
          (sqOpenQuotientFreeEvaluation_surjective h U)).comp
            (barRepresentative U) :=
    Classical.choose_spec (sec U).bar_representable
  let S : SqCompatibleFiniteUniversalBarSyzygyAt h V := {
    barChain := fun U => (barRepresentative U).toAddMonoidHom
    compatible := by
      intro U U' hUU' c
      have hs := hsec (homOfLE hUU')
      have hsout := congrArg
        (fun z : SqUniversalCocycleOutputFiber h V U' => z.output c) hs
      have hsout' :
          (sqUniversalCocycleOutputFiberTransition hclosed hUU' (sec U)).output c =
            (sec U').output c := hsout
      have hbarU := DFunLike.congr_fun (hbarRepresentative U) c
      have hbarU' := DFunLike.congr_fun (hbarRepresentative U') c
      change sqUniversalRelationModuleTransition h hUU'
          (finiteBarToUniversalRelationTwo
            (sqOpenQuotientMarking h U)
            (sqOpenQuotientFreeEvaluation_surjective h U)
            (barRepresentative U c)) =
        finiteBarToUniversalRelationTwo
          (sqOpenQuotientMarking h U')
          (sqOpenQuotientFreeEvaluation_surjective h U')
          (barRepresentative U' c)
      calc
        _ = sqUniversalRelationModuleTransition h hUU' ((sec U).output c) :=
          congrArg (sqUniversalRelationModuleTransition h hUU') hbarU.symm
        _ = (sqUniversalCocycleOutputFiberTransition hclosed hUU' (sec U)).output c :=
          (DFunLike.congr_fun
            (sqUniversalCocycleOutputFiberTransition_output hclosed hUU' (sec U)) c).symm
        _ = (sec U').output c := hsout'
        _ = _ := hbarU'
  }
  refine ⟨{
    universalSyzygy := S
    fox_zero_on_cocycles := fun c hc => ?_
    cancels_at_input := fun c hc => ?_
  }⟩
  · apply ModTwoCompletedRegularModule.ext (DSq h : Type) (Fin (sqRank h))
    intro U
    rw [SqCompatibleFiniteUniversalBarSyzygyAt.coordinate_toCompletedFox]
    change (finiteUniversalRelationFoxBoundary
        (sqOpenQuotientMarking h U)).map
      (finiteBarToUniversalRelationTwo
        (sqOpenQuotientMarking h U)
        (sqOpenQuotientFreeEvaluation_surjective h U)
        (barRepresentative U c)) = 0
    have hbarU := DFunLike.congr_fun (hbarRepresentative U) c
    calc
      _ = (finiteUniversalRelationFoxBoundary
          (sqOpenQuotientMarking h U)).map ((sec U).output c) :=
        congrArg (finiteUniversalRelationFoxBoundary
          (sqOpenQuotientMarking h U)).map hbarU.symm
      _ = 0 := (sec U).fox_zero_on_cocycles c hc
  · change finiteBarHomotopyTwoAdjointBarDefect
        (sqOpenQuotientMarking h V)
        (sqOpenQuotientFreeEvaluation_surjective h V)
        (sqFiniteModTwoBarRefineThree h (le_refl V.toSubgroup) c) +
      finiteUniversalThreeAdjointFiniteSupportDefect
        (sqOpenQuotientMarking h V)
        (sqOpenQuotientFreeEvaluation_surjective h V)
        (sqFiniteModTwoBarRefineThree h (le_refl V.toSubgroup) c)
        (finiteBarToUniversalRelationTwo
          (sqOpenQuotientMarking h V)
          (sqOpenQuotientFreeEvaluation_surjective h V)
          (barRepresentative V c)) = 0
    have hbarV := DFunLike.congr_fun (hbarRepresentative V) c
    simp only [LinearMap.comp_apply] at hbarV
    rw [← hbarV]
    exact (sec V).cancels_on_refinements (le_refl V.toSubgroup) c hc

/-- **Cofinal compactness using only range-good transitions.**  Range-good cofinal local
solvability makes every fiber in the range-good subsystem nonempty.  Compactness produces a
section on that subsystem, and simultaneous common refinements recover compatibility across
an arbitrary quotient transition by comparing both endpoints at one finer source. -/
theorem nonempty_sqCompatibleUniversalCocycleCancellingSyzygyAt_of_rangeGoodCofinal
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hlocal : SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeGoodCofinalAt h V)
    (hcommon : SqUniversalBarInputTransitionCommonRefinementRange h)
    (hkernel : SqUniversalBarInputCocycleCancellationTransitionKernel h V) :
    Nonempty (SqCompatibleUniversalCocycleCancellingSyzygyAt h V) := by
  classical
  letI : IsCofilteredOrEmpty (SqUniversalBarTransitionIndex h) :=
    sqUniversalBarTransitionIndexIsCofilteredOrEmptyOfCommonRefinement h hcommon
  let F := sqUniversalCocycleOutputGoodTransitionFunctor h V hkernel
  have hobj (X : SqUniversalBarTransitionIndex h) : Nonempty (F.obj X) := by
    obtain ⟨Y, hYX, hgoodYX, hYV, hrangeY⟩ := hlocal X.subgroup
    let y := sqUniversalCocycleOutputFiberOfSyzygyBarRangeAt h V Y hYV hrangeY
    exact ⟨sqUniversalCocycleOutputFiberTransitionOfRange
      hkernel hYX hgoodYX y⟩
  letI (X : SqUniversalBarTransitionIndex h) : Nonempty (F.obj X) := hobj X
  letI (X : SqUniversalBarTransitionIndex h) : Finite (F.obj X) :=
    SqUniversalCocycleOutputFiber.instFinite h V X.subgroup
  obtain ⟨sec, hsec⟩ := nonempty_sections_of_finite_cofiltered_system F
  have houtputCompatibility
      {U U' : OpenNormalSubgroup (DSq h : Type)} (hUU' : U ≤ U')
      (c : SqAdjointInputThree h V) :
      sqUniversalRelationModuleTransition h hUU' ((sec ⟨U⟩).output c) =
        (sec ⟨U'⟩).output c := by
    obtain ⟨X, hXU, hXU', hgoodXU, hgoodXU'⟩ := hcommon U U'
    let fXU : (⟨X⟩ : SqUniversalBarTransitionIndex h) ⟶ ⟨U⟩ :=
      ⟨hXU, hgoodXU⟩
    let fXU' : (⟨X⟩ : SqUniversalBarTransitionIndex h) ⟶ ⟨U'⟩ :=
      ⟨hXU', hgoodXU'⟩
    have hsUraw := congrArg
      (fun z : SqUniversalCocycleOutputFiber h V U => z.output c) (hsec fXU)
    have hsU'raw := congrArg
      (fun z : SqUniversalCocycleOutputFiber h V U' => z.output c) (hsec fXU')
    have hsU :
        sqUniversalRelationModuleTransition h hXU
            ((sec ⟨X⟩).output c) =
          (sec ⟨U⟩).output c := by
      change (sqUniversalCocycleOutputFiberTransitionOfRange hkernel
        fXU.1 fXU.2 (sec ⟨X⟩)).output c = (sec ⟨U⟩).output c at hsUraw
      exact hsUraw
    have hsU' :
        sqUniversalRelationModuleTransition h hXU'
            ((sec ⟨X⟩).output c) =
          (sec ⟨U'⟩).output c := by
      change (sqUniversalCocycleOutputFiberTransitionOfRange hkernel
        fXU'.1 fXU'.2 (sec ⟨X⟩)).output c = (sec ⟨U'⟩).output c at hsU'raw
      exact hsU'raw
    calc
      sqUniversalRelationModuleTransition h hUU' ((sec ⟨U⟩).output c) =
          sqUniversalRelationModuleTransition h hUU'
            (sqUniversalRelationModuleTransition h hXU
              ((sec ⟨X⟩).output c)) := congrArg _ hsU.symm
      _ = sqUniversalRelationModuleTransition h
            (hXU.trans hUU') ((sec ⟨X⟩).output c) :=
        sqUniversalRelationModuleTransition_comp h hXU hUU' _
      _ = sqUniversalRelationModuleTransition h
            hXU' ((sec ⟨X⟩).output c) := by
        congr 2
      _ = (sec ⟨U'⟩).output c := hsU'
  let barRepresentative (U : OpenNormalSubgroup (DSq h : Type)) :
      SqAdjointInputThree h V →ₗ[ZMod 2]
        FiniteModTwoBarChainTwo ((DSq h : Type) ⧸ U.toSubgroup) :=
    Classical.choose (sec ⟨U⟩).bar_representable
  have hbarRepresentative (U : OpenNormalSubgroup (DSq h : Type)) :
      (sec ⟨U⟩).output =
        (finiteBarToUniversalRelationTwo
          (sqOpenQuotientMarking h U)
          (sqOpenQuotientFreeEvaluation_surjective h U)).comp
            (barRepresentative U) :=
    Classical.choose_spec (sec ⟨U⟩).bar_representable
  let S : SqCompatibleFiniteUniversalBarSyzygyAt h V := {
    barChain := fun U => (barRepresentative U).toAddMonoidHom
    compatible := by
      intro U U' hUU' c
      have hbarU := DFunLike.congr_fun (hbarRepresentative U) c
      have hbarU' := DFunLike.congr_fun (hbarRepresentative U') c
      change sqUniversalRelationModuleTransition h hUU'
          (finiteBarToUniversalRelationTwo
            (sqOpenQuotientMarking h U)
            (sqOpenQuotientFreeEvaluation_surjective h U)
            (barRepresentative U c)) =
        finiteBarToUniversalRelationTwo
          (sqOpenQuotientMarking h U')
          (sqOpenQuotientFreeEvaluation_surjective h U')
          (barRepresentative U' c)
      calc
        _ = sqUniversalRelationModuleTransition h hUU' ((sec ⟨U⟩).output c) :=
          congrArg (sqUniversalRelationModuleTransition h hUU') hbarU.symm
        _ = (sec ⟨U'⟩).output c := houtputCompatibility hUU' c
        _ = _ := hbarU'
  }
  refine ⟨{
    universalSyzygy := S
    fox_zero_on_cocycles := fun c hc => ?_
    cancels_at_input := fun c hc => ?_
  }⟩
  · apply ModTwoCompletedRegularModule.ext (DSq h : Type) (Fin (sqRank h))
    intro U
    rw [SqCompatibleFiniteUniversalBarSyzygyAt.coordinate_toCompletedFox]
    change (finiteUniversalRelationFoxBoundary
        (sqOpenQuotientMarking h U)).map
      (finiteBarToUniversalRelationTwo
        (sqOpenQuotientMarking h U)
        (sqOpenQuotientFreeEvaluation_surjective h U)
        (barRepresentative U c)) = 0
    have hbarU := DFunLike.congr_fun (hbarRepresentative U) c
    calc
      _ = (finiteUniversalRelationFoxBoundary
          (sqOpenQuotientMarking h U)).map ((sec ⟨U⟩).output c) :=
        congrArg (finiteUniversalRelationFoxBoundary
          (sqOpenQuotientMarking h U)).map hbarU.symm
      _ = 0 := (sec ⟨U⟩).fox_zero_on_cocycles c hc
  · change finiteBarHomotopyTwoAdjointBarDefect
        (sqOpenQuotientMarking h V)
        (sqOpenQuotientFreeEvaluation_surjective h V)
        (sqFiniteModTwoBarRefineThree h (le_refl V.toSubgroup) c) +
      finiteUniversalThreeAdjointFiniteSupportDefect
        (sqOpenQuotientMarking h V)
        (sqOpenQuotientFreeEvaluation_surjective h V)
        (sqFiniteModTwoBarRefineThree h (le_refl V.toSubgroup) c)
        (finiteBarToUniversalRelationTwo
          (sqOpenQuotientMarking h V)
          (sqOpenQuotientFreeEvaluation_surjective h V)
          (barRepresentative V c)) = 0
    have hbarV := DFunLike.congr_fun (hbarRepresentative V) c
    simp only [LinearMap.comp_apply] at hbarV
    rw [← hbarV]
    exact (sec ⟨V⟩).cancels_on_refinements (le_refl V.toSubgroup) c hc

/-- Pairwise eventual range and downward stability imply the exact simultaneous hypotheses
of the range-good compactness theorem. -/
theorem nonempty_sqCompatibleUniversalCocycleCancellingSyzygyAt_of_eventualTransitions
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hlocal : SqFiniteUniversalThreeAdjointCocycleSyzygyBarCofinalRangeAt h V)
    (heventual : SqUniversalBarInputTransitionEventuallyRange h)
    (hstable : SqUniversalBarInputTransitionRangeDownwardStable h)
    (hkernel : SqUniversalBarInputCocycleCancellationTransitionKernel h V) :
    Nonempty (SqCompatibleUniversalCocycleCancellingSyzygyAt h V) :=
  nonempty_sqCompatibleUniversalCocycleCancellingSyzygyAt_of_rangeGoodCofinal
    h V
      (sqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeGoodCofinalAt_of_eventualStable
        hlocal heventual hstable)
      (sqUniversalBarInputTransitionCommonRefinementRange_of_eventuallyRange_downwardStable
        heventual hstable)
      hkernel

/-- The cofinal version of local existence.  It is enough to find a candidate below every
finite quotient: transition closure then pushes that candidate to the requested quotient.
This is the exact refinement condition needed when literal nonemptiness of every fiber is not
available directly. -/
def SqUniversalCocycleOutputEventuallyNonempty
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type)) : Prop :=
  ∀ U : OpenNormalSubgroup (DSq h : Type),
    ∃ W : OpenNormalSubgroup (DSq h : Type), ∃ _hWU : W ≤ U,
      Nonempty (SqUniversalCocycleOutputFiber h V W)

/-- The cofinal strengthened range premise produces the exact eventual nonemptiness premise
used by finite cofiltered compactness. -/
theorem sqUniversalCocycleOutputEventuallyNonempty_of_syzygyBarCofinalRange
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (hrange : SqFiniteUniversalThreeAdjointCocycleSyzygyBarCofinalRangeAt h V) :
    SqUniversalCocycleOutputEventuallyNonempty h V := by
  intro U
  obtain ⟨W, hWU, hWV, hrangeW⟩ := hrange U
  exact ⟨W, hWU,
    ⟨sqUniversalCocycleOutputFiberOfSyzygyBarRangeAt h V W hWV hrangeW⟩⟩

theorem sqUniversalCocycleOutputFiber_nonempty_of_eventuallyNonempty
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (hclosed : SqUniversalCocycleOutputTransitionClosed h V)
    (heventual : SqUniversalCocycleOutputEventuallyNonempty h V)
    (U : OpenNormalSubgroup (DSq h : Type)) :
    Nonempty (SqUniversalCocycleOutputFiber h V U) := by
  obtain ⟨W, hWU, ⟨x⟩⟩ := heventual U
  exact ⟨sqUniversalCocycleOutputFiberTransition hclosed hWU x⟩

/-- Cofinal local existence plus transition closure gives the same compatible global package.
No transition-surjectivity hypothesis is needed. -/
theorem nonempty_sqCompatibleUniversalCocycleCancellingSyzygyAt_of_eventuallyNonempty
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hclosed : SqUniversalCocycleOutputTransitionClosed h V)
    (heventual : SqUniversalCocycleOutputEventuallyNonempty h V) :
    Nonempty (SqCompatibleUniversalCocycleCancellingSyzygyAt h V) :=
  nonempty_sqCompatibleUniversalCocycleCancellingSyzygyAt_of_fibers h V hclosed
    (sqUniversalCocycleOutputFiber_nonempty_of_eventuallyNonempty hclosed heventual)

/-- The boundary defect of `syzygyBoundary` with its defining property.  Kept out of the exposed
part of the module: only the property is used. -/
@[no_expose] noncomputable def SqCompatibleUniversalCocycleCancellingSyzygyAt.syzygyBoundaryDefect
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (S : SqCompatibleUniversalCocycleCancellingSyzygyAt h V) :
    {D : FiniteModTwoBarCochainFour ((DSq h : Type) ⧸ V.toSubgroup) →+
        ModTwoCompletedRegularModule (DSq h : Type) (Fin (sqRank h)) //
      ∀ c, S.universalSyzygy.toCompletedFox c = D (finiteModTwoBarDThree _ c)} := by
  let d := (finiteModTwoBarDThree
    ((DSq h : Type) ⧸ V.toSubgroup)).toZModLinearMap 2
  let T := S.universalSyzygy.toCompletedFox.toZModLinearMap 2
    (M := SqAdjointInputThree h V)
    (M₁ := ModTwoCompletedRegularModule (DSq h : Type) (Fin (sqRank h)))
  have hker : LinearMap.ker d ≤ LinearMap.ker T := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    apply S.fox_zero_on_cocycles c
    simpa [d] using hc
  let onRange : LinearMap.range d →ₗ[ZMod 2]
      ModTwoCompletedRegularModule (DSq h : Type) (Fin (sqRank h)) :=
    ((LinearMap.ker d).liftQ T (by exact hker)).comp
      d.quotKerEquivRange.symm.toLinearMap
  let hExtend := LinearMap.exists_extend
    (V' := ModTwoCompletedRegularModule (DSq h : Type) (Fin (sqRank h))) onRange
  let D := Classical.choose hExtend
  have hD := Classical.choose_spec hExtend
  refine ⟨D.toAddMonoidHom, fun c => ?_⟩
  change T c = D (d c)
  let dc : LinearMap.range d := ⟨d c, LinearMap.mem_range_self d c⟩
  symm
  calc
    D (d c) = D ((LinearMap.range d).subtype dc) := rfl
    _ = onRange dc := LinearMap.congr_fun hD dc
    _ = T c := by simp [onRange, dc]

/-- Fox-zero on cocycles is exactly the kernel condition needed to factor the completed
universal Fox output through `d³`.  The factorization is independent of the later adjoint
reconstruction factorization. -/
noncomputable def SqCompatibleUniversalCocycleCancellingSyzygyAt.syzygyBoundary
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (S : SqCompatibleUniversalCocycleCancellingSyzygyAt h V) :
    SqFiniteInputUniversalSyzygyBoundaryAt h V where
  universalSyzygy := S.universalSyzygy
  boundaryDefect := S.syzygyBoundaryDefect.1
  boundary_universalSyzygy := S.syzygyBoundaryDefect.2

/-- The combined fixed-quotient residual that must factor through `d³`.  It contains the
refined input, the `d²H₂†` term, and the finite-support universal correction chosen by the
compatible universal syzygy. -/
def sqFiniteInputUniversalAdjointReconstructionResidual
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (U : SqFiniteInputUniversalSyzygyBoundaryAt h V)
    (W : OpenNormalSubgroup (DSq h : Type))
    (hWV : W.toSubgroup ≤ V.toSubgroup) :
    SqAdjointInputThree h V →+
      FiniteModTwoBarCochainThree ((DSq h : Type) ⧸ W.toSubgroup) :=
  let m := sqOpenQuotientMarking h W
  let heval := sqOpenQuotientFreeEvaluation_surjective h W
  sqFiniteModTwoBarRefineThree h hWV +
    (finiteModTwoBarDTwo ((DSq h : Type) ⧸ W.toSubgroup)).comp
      ((finiteBarForwardReverseHomotopyTwoCochainAdjoint m heval).toAddMonoidHom.comp
        (sqFiniteModTwoBarRefineThree h hWV)) +
    (finiteUniversalRelationThreeFiniteSupportCorrection m heval).toAddMonoidHom.comp
      (U.universalSyzygy.coordinate W)

/-- The combined residual is exactly the sum of the `H₃†d³` term, the raw non-invariance
defect, and the universal finite-support defect.  In particular, truncating the unrestricted
universal adjoint kills only the last term; it does not make the raw bar defect factor through
`d³`. -/
theorem sqFiniteInputUniversalAdjointReconstructionResidual_eq_explicitDefects
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (U : SqFiniteInputUniversalSyzygyBoundaryAt h V)
    (W : OpenNormalSubgroup (DSq h : Type))
    (hWV : W.toSubgroup ≤ V.toSubgroup)
    (c : SqAdjointInputThree h V) :
    sqFiniteInputUniversalAdjointReconstructionResidual U W hWV c =
      finiteBarForwardReverseHomotopyThreeCochainAdjoint
          (sqOpenQuotientMarking h W)
          (sqOpenQuotientFreeEvaluation_surjective h W)
          (finiteModTwoBarDThree ((DSq h : Type) ⧸ W.toSubgroup)
            (sqFiniteModTwoBarRefineThree h hWV c)) +
        finiteBarHomotopyTwoAdjointBarDefect
          (sqOpenQuotientMarking h W)
          (sqOpenQuotientFreeEvaluation_surjective h W)
          (sqFiniteModTwoBarRefineThree h hWV c) +
        finiteUniversalThreeAdjointFiniteSupportDefect
          (sqOpenQuotientMarking h W)
          (sqOpenQuotientFreeEvaluation_surjective h W)
          (sqFiniteModTwoBarRefineThree h hWV c)
          (U.universalSyzygy.coordinate W c) := by
  let m := sqOpenQuotientMarking h W
  let heval := sqOpenQuotientFreeEvaluation_surjective h W
  let cW := sqFiniteModTwoBarRefineThree h hWV c
  let u := U.universalSyzygy.coordinate W c
  have hid := finiteBarForwardReverseHomotopyThree_cochain_identity_with_defects
    m heval cW u
  funext a
  have ha := congrFun hid a
  simp only [sqFiniteInputUniversalAdjointReconstructionResidual,
    AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
  let A : ZMod 2 := finiteBarForwardReverseHomotopyThreeCochainAdjoint m heval
    (finiteModTwoBarDThree ((DSq h : Type) ⧸ W.toSubgroup) cW) a
  let D : ZMod 2 := finiteModTwoBarDTwo ((DSq h : Type) ⧸ W.toSubgroup)
    (finiteBarForwardReverseHomotopyTwoCochainAdjoint m heval cW) a
  let F : ZMod 2 := finiteUniversalRelationThreeFiniteSupportCorrection m heval u a
  let B : ZMod 2 := finiteBarHomotopyTwoAdjointBarDefect m heval cW a
  let T : ZMod 2 := finiteUniversalThreeAdjointFiniteSupportDefect m heval cW u a
  let C : ZMod 2 := cW a
  change C + D + F = A + B + T
  change A + D + F + B + T = C at ha
  calc
    C + D + F = (A + D + F + B + T) + D + F := by rw [ha]
    _ = A + B + T + (D + D) + (F + F) := by abel
    _ = A + B + T := by
      rw [ZModModule.add_self, ZModModule.add_self]
      simp

/-- On an input three-cocycle, the `H₃†d³` term vanishes after refinement.  The combined
residual is therefore exactly the raw bar defect plus the universal finite-support defect. -/
theorem sqFiniteInputUniversalAdjointReconstructionResidual_of_cocycle
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (U : SqFiniteInputUniversalSyzygyBoundaryAt h V)
    (W : OpenNormalSubgroup (DSq h : Type))
    (hWV : W.toSubgroup ≤ V.toSubgroup)
    (c : SqAdjointInputThree h V)
    (hc : finiteModTwoBarDThree ((DSq h : Type) ⧸ V.toSubgroup) c = 0) :
    sqFiniteInputUniversalAdjointReconstructionResidual U W hWV c =
      finiteBarHomotopyTwoAdjointBarDefect
          (sqOpenQuotientMarking h W)
          (sqOpenQuotientFreeEvaluation_surjective h W)
          (sqFiniteModTwoBarRefineThree h hWV c) +
        finiteUniversalThreeAdjointFiniteSupportDefect
          (sqOpenQuotientMarking h W)
          (sqOpenQuotientFreeEvaluation_surjective h W)
          (sqFiniteModTwoBarRefineThree h hWV c)
          (U.universalSyzygy.coordinate W c) := by
  rw [sqFiniteInputUniversalAdjointReconstructionResidual_eq_explicitDefects]
  have hrefine := DFunLike.congr_fun (finiteModTwoBarDThree_refine h hWV) c
  simp only [AddMonoidHom.comp_apply] at hrefine
  rw [hc, map_zero] at hrefine
  rw [hrefine, map_zero, zero_add]

/-- The exact quotient-coordinate condition needed from a compatible universal syzygy: on
three-cocycles, its universal defect cancels the raw non-invariance defect.  Requiring the
universal defect itself to vanish would be too strong in the wrong direction unless the raw bar
defect also vanished. -/
def SqFiniteInputUniversalAdjointCocycleCancellationAt
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (U : SqFiniteInputUniversalSyzygyBoundaryAt h V)
    (W : OpenNormalSubgroup (DSq h : Type))
    (hWV : W.toSubgroup ≤ V.toSubgroup) : Prop :=
  ∀ c : SqAdjointInputThree h V,
    finiteModTwoBarDThree ((DSq h : Type) ⧸ V.toSubgroup) c = 0 →
      finiteBarHomotopyTwoAdjointBarDefect
          (sqOpenQuotientMarking h W)
          (sqOpenQuotientFreeEvaluation_surjective h W)
          (sqFiniteModTwoBarRefineThree h hWV c) +
        finiteUniversalThreeAdjointFiniteSupportDefect
          (sqOpenQuotientMarking h W)
          (sqOpenQuotientFreeEvaluation_surjective h W)
          (sqFiniteModTwoBarRefineThree h hWV c)
          (U.universalSyzygy.coordinate W c) = 0

/-- The compactness output satisfies the exact fixed-input cancellation premise for its
induced universal syzygy boundary. -/
theorem SqCompatibleUniversalCocycleCancellingSyzygyAt.cocycleCancellation
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (S : SqCompatibleUniversalCocycleCancellingSyzygyAt h V) :
    SqFiniteInputUniversalAdjointCocycleCancellationAt
      S.syzygyBoundary V (le_refl V.toSubgroup) := by
  intro c hc
  exact S.cancels_at_input c hc

/-- Cocycle cancellation is precisely enough for the kernel inclusion required by the linear
factorization constructor. -/
theorem sqFiniteInputUniversalAdjoint_ker_le_ker_of_cocycleCancellation
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (U : SqFiniteInputUniversalSyzygyBoundaryAt h V)
    (W : OpenNormalSubgroup (DSq h : Type))
    (hWV : W.toSubgroup ≤ V.toSubgroup)
    (hcancel : SqFiniteInputUniversalAdjointCocycleCancellationAt U W hWV) :
    LinearMap.ker
        ((finiteModTwoBarDThree
          ((DSq h : Type) ⧸ V.toSubgroup)).toZModLinearMap 2) ≤
      LinearMap.ker
        ((sqFiniteInputUniversalAdjointReconstructionResidual U W hWV).toZModLinearMap 2) := by
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  have hc' : finiteModTwoBarDThree
      ((DSq h : Type) ⧸ V.toSubgroup) c = 0 := by
    simpa using hc
  simpa using (sqFiniteInputUniversalAdjointReconstructionResidual_of_cocycle
    U W hWV c hc').trans (hcancel c hc')

/-- The exact residual factorization needed by the existing universal degree-three comparison
interface.  The field is deliberately named for its role in that interface; it need not equal
the raw non-invariance defect of `H₂†`. -/
structure SqFiniteInputUniversalAdjointResidualFactorizationAt
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (U : SqFiniteInputUniversalSyzygyBoundaryAt h V)
    (W : OpenNormalSubgroup (DSq h : Type))
    (hWV : W.toSubgroup ≤ V.toSubgroup) where
  barDefect :
    SqAdjointInputFour h V →+
      FiniteModTwoBarCochainThree ((DSq h : Type) ⧸ W.toSubgroup)
  factor : ∀ c,
    barDefect (finiteModTwoBarDThree _ c) =
      sqFiniteInputUniversalAdjointReconstructionResidual U W hWV c

/-- Linear algebra turns the kernel criterion for the combined residual into the required
factorization.  First descend through `C³ / ker d³ ≃ range d³`, then extend the resulting map
from `range d³` to all of `C⁴`. -/
noncomputable def
    SqFiniteInputUniversalAdjointResidualFactorizationAt.of_ker_le_ker
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (U : SqFiniteInputUniversalSyzygyBoundaryAt h V)
    (W : OpenNormalSubgroup (DSq h : Type))
    (hWV : W.toSubgroup ≤ V.toSubgroup)
    (hker :
      LinearMap.ker
          ((finiteModTwoBarDThree
            ((DSq h : Type) ⧸ V.toSubgroup)).toZModLinearMap 2) ≤
        LinearMap.ker
          ((sqFiniteInputUniversalAdjointReconstructionResidual U W hWV).toZModLinearMap 2)) :
    SqFiniteInputUniversalAdjointResidualFactorizationAt U W hWV := by
  let d := (finiteModTwoBarDThree
    ((DSq h : Type) ⧸ V.toSubgroup)).toZModLinearMap 2
  let E :=
    (sqFiniteInputUniversalAdjointReconstructionResidual U W hWV).toZModLinearMap 2
  let onRange : LinearMap.range d →ₗ[ZMod 2]
      FiniteModTwoBarCochainThree ((DSq h : Type) ⧸ W.toSubgroup) :=
    ((LinearMap.ker d).liftQ E hker).comp
      d.quotKerEquivRange.symm.toLinearMap
  let hExtend := LinearMap.exists_extend onRange
  let D := Classical.choose hExtend
  have hD := Classical.choose_spec hExtend
  refine {
    barDefect := D.toAddMonoidHom
    factor := fun c => ?_
  }
  change D (d c) = E c
  let dc : LinearMap.range d := ⟨d c, LinearMap.mem_range_self d c⟩
  calc
    D (d c) = D ((LinearMap.range d).subtype dc) := rfl
    _ = onRange dc := LinearMap.congr_fun hD dc
    _ = E c := by
      simp [onRange, dc]

/-- A factorization of the combined residual through `d³` fills all fields of
`SqFiniteInputUniversalDegreeThreeComparisonAt` at the chosen finite quotient. -/
def SqFiniteInputUniversalDegreeThreeComparisonAt.ofAdjointResidualFactorization
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (U : SqFiniteInputUniversalSyzygyBoundaryAt h V)
    (W : OpenNormalSubgroup (DSq h : Type))
    (hWV : W.toSubgroup ≤ V.toSubgroup)
    (F : SqFiniteInputUniversalAdjointResidualFactorizationAt U W hWV) :
    SqFiniteInputUniversalDegreeThreeComparisonAt h V where
  W := W
  le := hWV
  homotopyTwo :=
    (finiteBarForwardReverseHomotopyTwoCochainAdjoint
      (sqOpenQuotientMarking h W)
      (sqOpenQuotientFreeEvaluation_surjective h W)).toAddMonoidHom.comp
        (sqFiniteModTwoBarRefineThree h hWV)
  universalSyzygy := U.universalSyzygy
  universalRelationError :=
    (finiteUniversalRelationThreeFiniteSupportCorrection
      (sqOpenQuotientMarking h W)
      (sqOpenQuotientFreeEvaluation_surjective h W)).toAddMonoidHom
  boundaryDefect := U.boundaryDefect
  barDefect := F.barDefect
  boundary_universalSyzygy := U.boundary_universalSyzygy
  reconstruct c := by
    rw [F.factor]
    funext a
    simp only [sqFiniteInputUniversalAdjointReconstructionResidual,
      AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
    let C : ZMod 2 := sqFiniteModTwoBarRefineThree h hWV c a
    let D : ZMod 2 := finiteModTwoBarDTwo ((DSq h : Type) ⧸ W.toSubgroup)
      (finiteBarForwardReverseHomotopyTwoCochainAdjoint
        (sqOpenQuotientMarking h W)
        (sqOpenQuotientFreeEvaluation_surjective h W)
        (sqFiniteModTwoBarRefineThree h hWV c)) a
    let R : ZMod 2 := finiteUniversalRelationThreeFiniteSupportCorrection
      (sqOpenQuotientMarking h W)
      (sqOpenQuotientFreeEvaluation_surjective h W)
      (U.universalSyzygy.coordinate W c) a
    change D + R + (C + D + R) = C
    calc
      D + R + (C + D + R) = C + (D + D) + (R + R) := by abel
      _ = C := by
        rw [ZModModule.add_self, ZModModule.add_self]
        simp

/-- Final fixed-quotient constructor: a compatible universal syzygy whose coordinate cancels
the raw bar defect on cocycles automatically supplies the residual factorization and hence the
full existing degree-three comparison interface. -/
noncomputable def
    SqFiniteInputUniversalDegreeThreeComparisonAt.ofAdjointCocycleCancellation
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (U : SqFiniteInputUniversalSyzygyBoundaryAt h V)
    (W : OpenNormalSubgroup (DSq h : Type))
    (hWV : W.toSubgroup ≤ V.toSubgroup)
    (hcancel : SqFiniteInputUniversalAdjointCocycleCancellationAt U W hWV) :
    SqFiniteInputUniversalDegreeThreeComparisonAt h V :=
  .ofAdjointResidualFactorization U W hWV
    (.of_ker_le_ker U W hWV
      (sqFiniteInputUniversalAdjoint_ker_le_ker_of_cocycleCancellation
        U W hWV hcancel))

/-- Once universal cocycle cancellation has produced the genuine comparison interface, the
existing eventual relation-generation theorem performs the logically separate lift from the
universal relation kernel to the single improved relator. -/
noncomputable def
    SqFiniteInputCompletedSyzygyBoundaryAt.ofAdjointCocycleCancellation
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (U : SqFiniteInputUniversalSyzygyBoundaryAt h V)
    (W : OpenNormalSubgroup (DSq h : Type))
    (hWV : W.toSubgroup ≤ V.toSubgroup)
    (hcancel : SqFiniteInputUniversalAdjointCocycleCancellationAt U W hWV)
    (hgen : SqEventualRelationFoxGeneration h) :
    SqFiniteInputCompletedSyzygyBoundaryAt h V :=
  (SqFiniteInputUniversalDegreeThreeComparisonAt.ofAdjointCocycleCancellation
    U W hWV hcancel).completedSyzygyBoundaryOfEventualGeneration hgen

/-- End-to-end constructor from the compactness output to the genuine universal
degree-three comparison. -/
noncomputable def
    SqCompatibleUniversalCocycleCancellingSyzygyAt.degreeThreeComparison
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (S : SqCompatibleUniversalCocycleCancellingSyzygyAt h V) :
    SqFiniteInputUniversalDegreeThreeComparisonAt h V :=
  .ofAdjointCocycleCancellation S.syzygyBoundary V (le_refl V.toSubgroup)
    S.cocycleCancellation

/-- Finite cofiltered compactness, stated directly at the genuine comparison endpoint. -/
theorem nonempty_sqFiniteInputUniversalDegreeThreeComparisonAt_of_fibers
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hclosed : SqUniversalCocycleOutputTransitionClosed h V)
    (hnonempty : ∀ U : OpenNormalSubgroup (DSq h : Type),
      Nonempty (SqUniversalCocycleOutputFiber h V U)) :
    Nonempty (SqFiniteInputUniversalDegreeThreeComparisonAt h V) :=
  (nonempty_sqCompatibleUniversalCocycleCancellingSyzygyAt_of_fibers
    h V hclosed hnonempty).map
      SqCompatibleUniversalCocycleCancellingSyzygyAt.degreeThreeComparison

/-- The cofinal/refinement form of the compactness endpoint. -/
theorem nonempty_sqFiniteInputUniversalDegreeThreeComparisonAt_of_eventuallyNonempty
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hclosed : SqUniversalCocycleOutputTransitionClosed h V)
    (heventual : SqUniversalCocycleOutputEventuallyNonempty h V) :
    Nonempty (SqFiniteInputUniversalDegreeThreeComparisonAt h V) :=
  (nonempty_sqCompatibleUniversalCocycleCancellingSyzygyAt_of_eventuallyNonempty
    h V hclosed heventual).map
      SqCompatibleUniversalCocycleCancellingSyzygyAt.degreeThreeComparison

/-- After the separate eventual relation-generation theorem, the same compactness output
reaches the completed single-relator syzygy boundary used by the counting theorem. -/
noncomputable def
    SqCompatibleUniversalCocycleCancellingSyzygyAt.completedSyzygyBoundary
    {h : ℕ} {V : OpenNormalSubgroup (DSq h : Type)}
    (S : SqCompatibleUniversalCocycleCancellingSyzygyAt h V)
    (hgen : SqEventualRelationFoxGeneration h) :
    SqFiniteInputCompletedSyzygyBoundaryAt h V :=
  S.degreeThreeComparison.completedSyzygyBoundaryOfEventualGeneration hgen

/-- Cofinal local solvability, transition closure, and the independent eventual
single-relator generation premise give the completed comparison package. -/
theorem nonempty_sqFiniteInputCompletedSyzygyBoundaryAt_of_eventuallyNonempty
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hclosed : SqUniversalCocycleOutputTransitionClosed h V)
    (heventual : SqUniversalCocycleOutputEventuallyNonempty h V)
    (hgen : SqEventualRelationFoxGeneration h) :
    Nonempty (SqFiniteInputCompletedSyzygyBoundaryAt h V) :=
  (nonempty_sqCompatibleUniversalCocycleCancellingSyzygyAt_of_eventuallyNonempty
    h V hclosed heventual).map fun S => S.completedSyzygyBoundary hgen

/-- Strongest honest endpoint from the local calculation: the Fox-kernel range condition is
required only cofinally, while quotient-transition closure remains a separate premise. -/
theorem nonempty_sqFiniteInputUniversalDegreeThreeComparisonAt_of_syzygyBarCofinalRange
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hclosed : SqUniversalCocycleOutputTransitionClosed h V)
    (hrange : SqFiniteUniversalThreeAdjointCocycleSyzygyBarCofinalRangeAt h V) :
    Nonempty (SqFiniteInputUniversalDegreeThreeComparisonAt h V) :=
  nonempty_sqFiniteInputUniversalDegreeThreeComparisonAt_of_eventuallyNonempty
    h V hclosed
      (sqUniversalCocycleOutputEventuallyNonempty_of_syzygyBarCofinalRange hrange)

/-- Adding the independent eventual generation of the improved relator reaches the completed
single-relator syzygy boundary. -/
theorem nonempty_sqFiniteInputCompletedSyzygyBoundaryAt_of_syzygyBarCofinalRange
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hclosed : SqUniversalCocycleOutputTransitionClosed h V)
    (hrange : SqFiniteUniversalThreeAdjointCocycleSyzygyBarCofinalRangeAt h V)
    (hgen : SqEventualRelationFoxGeneration h) :
    Nonempty (SqFiniteInputCompletedSyzygyBoundaryAt h V) :=
  nonempty_sqFiniteInputCompletedSyzygyBoundaryAt_of_eventuallyNonempty
    h V hclosed
      (sqUniversalCocycleOutputEventuallyNonempty_of_syzygyBarCofinalRange hrange) hgen

/-- Fully concrete endpoint with abstract transition closure eliminated.  The remaining inputs
are exactly: cofinal local lifting through the Fox kernel, range transport of reverse-two bar
inputs, and preservation of the coupled cancellation zero locus. -/
theorem nonempty_sqFiniteInputUniversalDegreeThreeComparisonAt_of_concreteCoherence
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hlocal : SqFiniteUniversalThreeAdjointCocycleSyzygyBarCofinalRangeAt h V)
    (hbar : SqUniversalBarInputTransitionRange h)
    (hcancel : SqUniversalBarInputCocycleCancellationTransitionKernel h V) :
    Nonempty (SqFiniteInputUniversalDegreeThreeComparisonAt h V) :=
  nonempty_sqFiniteInputUniversalDegreeThreeComparisonAt_of_syzygyBarCofinalRange
    h V
      (sqUniversalCocycleOutputTransitionClosed_of_barInputKernelCoherence
        h V hbar hcancel) hlocal

/-- The corresponding completed endpoint, retaining eventual improved-relator generation as
the independent final premise. -/
theorem nonempty_sqFiniteInputCompletedSyzygyBoundaryAt_of_concreteCoherence
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hlocal : SqFiniteUniversalThreeAdjointCocycleSyzygyBarCofinalRangeAt h V)
    (hbar : SqUniversalBarInputTransitionRange h)
    (hcancel : SqUniversalBarInputCocycleCancellationTransitionKernel h V)
    (hgen : SqEventualRelationFoxGeneration h) :
    Nonempty (SqFiniteInputCompletedSyzygyBoundaryAt h V) :=
  nonempty_sqFiniteInputCompletedSyzygyBoundaryAt_of_syzygyBarCofinalRange
    h V
      (sqUniversalCocycleOutputTransitionClosed_of_barInputKernelCoherence
        h V hbar hcancel) hlocal hgen

/-- Minimal cofinal range-good endpoint for the genuine universal degree-three comparison. -/
theorem nonempty_sqFiniteInputUniversalDegreeThreeComparisonAt_of_rangeGoodCofinal
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hlocal : SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeGoodCofinalAt h V)
    (hcommon : SqUniversalBarInputTransitionCommonRefinementRange h)
    (hkernel : SqUniversalBarInputCocycleCancellationTransitionKernel h V) :
    Nonempty (SqFiniteInputUniversalDegreeThreeComparisonAt h V) :=
  (nonempty_sqCompatibleUniversalCocycleCancellingSyzygyAt_of_rangeGoodCofinal
    h V hlocal hcommon hkernel).map
      SqCompatibleUniversalCocycleCancellingSyzygyAt.degreeThreeComparison

/-- Minimal cofinal range-good endpoint for the completed single-relator syzygy boundary. -/
theorem nonempty_sqFiniteInputCompletedSyzygyBoundaryAt_of_rangeGoodCofinal
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hlocal : SqFiniteUniversalThreeAdjointCocycleSyzygyBarRangeGoodCofinalAt h V)
    (hcommon : SqUniversalBarInputTransitionCommonRefinementRange h)
    (hkernel : SqUniversalBarInputCocycleCancellationTransitionKernel h V)
    (hgen : SqEventualRelationFoxGeneration h) :
    Nonempty (SqFiniteInputCompletedSyzygyBoundaryAt h V) :=
  (nonempty_sqCompatibleUniversalCocycleCancellingSyzygyAt_of_rangeGoodCofinal
    h V hlocal hcommon hkernel).map fun S =>
      S.completedSyzygyBoundary hgen

/-- Cofinal range-good transition gluing reaches the genuine universal degree-three
comparison without assuming range transport for every quotient transition. -/
theorem nonempty_sqFiniteInputUniversalDegreeThreeComparisonAt_of_eventualTransitionRange
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hlocal : SqFiniteUniversalThreeAdjointCocycleSyzygyBarCofinalRangeAt h V)
    (heventual : SqUniversalBarInputTransitionEventuallyRange h)
    (hstable : SqUniversalBarInputTransitionRangeDownwardStable h)
    (hkernel : SqUniversalBarInputCocycleCancellationTransitionKernel h V) :
    Nonempty (SqFiniteInputUniversalDegreeThreeComparisonAt h V) :=
  (nonempty_sqCompatibleUniversalCocycleCancellingSyzygyAt_of_eventualTransitions
    h V hlocal heventual hstable hkernel).map
      SqCompatibleUniversalCocycleCancellingSyzygyAt.degreeThreeComparison

/-- The same cofinal transition argument, followed by eventual generation of the improved
relator, reaches the completed single-relator syzygy boundary. -/
theorem nonempty_sqFiniteInputCompletedSyzygyBoundaryAt_of_eventualTransitionRange
    (h : ℕ) (V : OpenNormalSubgroup (DSq h : Type))
    (hlocal : SqFiniteUniversalThreeAdjointCocycleSyzygyBarCofinalRangeAt h V)
    (heventual : SqUniversalBarInputTransitionEventuallyRange h)
    (hstable : SqUniversalBarInputTransitionRangeDownwardStable h)
    (hkernel : SqUniversalBarInputCocycleCancellationTransitionKernel h V)
    (hgen : SqEventualRelationFoxGeneration h) :
    Nonempty (SqFiniteInputCompletedSyzygyBoundaryAt h V) :=
  (nonempty_sqCompatibleUniversalCocycleCancellingSyzygyAt_of_eventualTransitions
    h V hlocal heventual hstable hkernel).map fun S =>
      S.completedSyzygyBoundary hgen

end

end GQ2.Dyadic.Count
