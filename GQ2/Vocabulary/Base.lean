/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.Group
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Separation.Lemmas

@[expose] public section

/-!
# Vocabulary shared by the `ℚ₂` and the dyadic presentation statements.

Every declaration here imports Mathlib only, and this file is the source of the corresponding
Palomar challenge: `scripts/palomar/make_challenge.py` copies its declarations, shortening only
the docstrings.  Lean names auxiliary declarations by their position in a file, so the challenge
and the library agree constant for constant only while the declarations stay the same and in the
same order; do not add unrelated declarations here.
-/

/-! ### from `GQ2.Words` -/
namespace GQ2
open scoped Classical
/-- A concrete nonnegative-integer representative of the profinite idempotent `ω₂` modulo `n`:
the unique `e ∈ [0, n)` with `e ≡ 1 (mod 2^{v₂ n})` and `e ≡ 0 (mod oddpart n)`.
Realised as `(oddpart n) ^ (2^{v₂ n - 1})` (Euler: `m^{φ(2^a)} ≡ 1 mod 2^a`, and it is
`≡ 0 mod m`). -/
def omega2Exp (n : ℕ) : ℕ :=
  let a := n.factorization 2
  if a = 0 then 0 else (n / 2 ^ a) ^ (2 ^ (a - 1)) % n
/-- Right conjugation `x ^ g = g⁻¹ x g` (paper's convention). -/
def conjP {G : Type*} [Group G] (x g : G) : G := g⁻¹ * x * g
@[inherit_doc] scoped notation:max x " ^c " g => conjP x g
end GQ2

/-! ### from `GQ2.FreeProfinite` -/
open CategoryTheory
namespace GQ2
universe u
/-- The **free profinite group** on a type `X`: the profinite completion of the discrete free
group `FreeGroup X`. -/
noncomputable def FreeProfiniteGroup (X : Type u) : ProfiniteGrp.{u} :=
  ProfiniteGrp.profiniteCompletion.obj (GrpCat.of (FreeGroup X))
/-- The canonical inclusion of the generators `X → FreeProfiniteGroup X`. -/
noncomputable def FreeProfiniteGroup.of {X : Type u} (x : X) : FreeProfiniteGroup X :=
  ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (FreeGroup X)) (FreeGroup.of x)
end GQ2

/-! ### from `GQ2.ProfiniteQuotient` -/
open scoped Pointwise
namespace GQ2
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (N : Subgroup G) [N.Normal]
/-- For `G` profinite and `N` a closed normal subgroup, the clopen subsets of `G ⧸ N` form a
topological basis. -/
theorem isTopologicalBasis_clopen_quotient [IsClosed (N : Set G)] :
    TopologicalSpace.IsTopologicalBasis {s : Set (G ⧸ N) | IsClopen s} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun s hs => hs.2) ?_
  intro x u hxu hu
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
  -- `W = {g | p * g ∈ q⁻¹ u}` is an open neighbourhood of `1`.
  have hpre : IsOpen (QuotientGroup.mk ⁻¹' u : Set G) := hu.preimage continuous_coinduced_rng
  set W : Set G := (Homeomorph.mulLeft p) ⁻¹' (QuotientGroup.mk ⁻¹' u) with hW
  have hWopen : IsOpen W := hpre.preimage (Homeomorph.mulLeft p).continuous
  have hW1 : (1 : G) ∈ W := by simpa [hW] using hxu
  -- `G` profinite: some open normal subgroup `U` sits inside `W`.
  obtain ⟨U, hUW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWopen hW1
  -- The clopen coset `p · U` in `G`, pushed to `G ⧸ N`.
  set C : Set (G ⧸ N) := QuotientGroup.mk '' ((Homeomorph.mulLeft p) '' (U : Set G)) with hC
  have hNcompact : IsCompact (N : Set G) := IsClosed.isCompact ‹IsClosed (N : Set G)›
  have hcosetClopen : IsClopen ((Homeomorph.mulLeft p) '' (U : Set G)) :=
    ⟨(Homeomorph.mulLeft p).isClosedMap _ U.isClopen.1,
      (Homeomorph.mulLeft p).isOpenMap _ U.isClopen.2⟩
  have hCclopen : IsClopen C :=
    ⟨(QuotientGroup.isClosedMap_coe hNcompact) _ hcosetClopen.1,
      QuotientGroup.isOpenMap_coe _ hcosetClopen.2⟩
  refine ⟨C, hCclopen, ?_, ?_⟩
  · -- `x = q p ∈ C` since `p = p * 1 ∈ p · U`.
    exact ⟨p, ⟨1, U.one_mem, by simp⟩, rfl⟩
  · -- `C ⊆ u`: any `q (p * g)` with `g ∈ U ⊆ W` lands in `u`.
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have : p * g ∈ QuotientGroup.mk ⁻¹' u := hUW hg
    simpa using this
/-- **Total disconnectedness of `G ⧸ N`** for `G` profinite and `N` closed normal.  Together with
the ambient `CompactSpace`, `T2Space`, and `IsTopologicalGroup` instances this is the last piece of
profiniteness. -/
instance instTotallyDisconnectedSpace_quotient [IsClosed (N : Set G)] :
    TotallyDisconnectedSpace (G ⧸ N) :=
  haveI : TotallySeparatedSpace (G ⧸ N) :=
    totallySeparatedSpace_of_t0_of_basis_clopen (isTopologicalBasis_clopen_quotient N)
  inferInstance
/-- The quotient of a profinite group `G` by a closed normal subgroup `N`, packaged as an object of
`ProfiniteGrp`.  This is the construction underlying profinite presentations (e.g. the paper's
`Γ_A`): quotient the free profinite group by the closed normal closure of the relators. -/
def profiniteQuotient [IsClosed (N : Set G)] : ProfiniteGrp :=
  ProfiniteGrp.of (G ⧸ N)
end GQ2

/-! ### from `GQ2.Statement` -/
namespace GQ2
open scoped Classical
/-- `G_{ℚ₂}`, the absolute Galois group of the 2-adic numbers, as a topological group. -/
noncomputable abbrev AbsGalQ2 : Type := Field.absoluteGaloisGroup ℚ_[2]
end GQ2
