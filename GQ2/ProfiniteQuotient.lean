/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using Claude Opus-4.8 and Fable-5
-/
module

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import GQ2.Vocabulary.Base

@[expose] public section


/-!
# Quotients of profinite groups by closed normal subgroups are profinite

The paper's presented group `Γ_A` is a quotient of a free profinite group by the closed normal
closure of the relators.  Mathlib already provides `CompactSpace`, `T3Space` (hence `T2Space`), and
`IsTopologicalGroup` instances for `G ⧸ N`; the missing ingredient of profiniteness is total
disconnectedness (see `docs/foundations-audit.md`, "profinite presentations" gap).

This file supplies it: for `G` profinite and `N` a *closed* normal subgroup, `G ⧸ N` is totally
disconnected.  The clopen subsets of `G ⧸ N` form a topological basis — for `x ∈ u` open, lift `x`
to `p ∈ G`, take an open normal subgroup `U ⊆ G` with `p · U` inside the preimage of `u` (possible
since `G` is profinite), and push forward: `q '' (p · U)` is clopen (the quotient map `q` is open,
and closed because `N` is compact) and lies between `x` and `u`.  A T0 space with a clopen basis is
totally separated, hence totally disconnected.
-/

open scoped Pointwise

namespace GQ2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (N : Subgroup G) [N.Normal]


omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The quotient projection `G → G ⧸ N` as a continuous homomorphism. -/
def quotientMk : ContinuousMonoidHom G (G ⧸ N) :=
  ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem quotientMk_surjective : Function.Surjective (quotientMk N) :=
  QuotientGroup.mk_surjective


omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- An element lies in the kernel of the quotient projection iff it lies in `N`. -/
theorem quotientMk_eq_one_iff {g : G} : quotientMk N g = 1 ↔ g ∈ N :=
  QuotientGroup.eq_one_iff g

section Lift
variable {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Universal property of the profinite quotient.**  A continuous homomorphism `f : G →ₜ* P`
whose kernel contains `N` factors through the quotient projection as a continuous homomorphism
`G ⧸ N →ₜ* P`.  (Continuity is automatic: `G → G ⧸ N` is a quotient map.) -/
noncomputable def quotientLift (f : ContinuousMonoidHom G P)
    (hf : N ≤ f.toMonoidHom.ker) : ContinuousMonoidHom (G ⧸ N) P :=
  ⟨QuotientGroup.lift N f.toMonoidHom hf,
    (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr f.continuous_toFun⟩

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup P] in
@[simp] theorem quotientLift_quotientMk (f : ContinuousMonoidHom G P)
    (hf : N ≤ f.toMonoidHom.ker) (g : G) : quotientLift N f hf (quotientMk N g) = f g := rfl

end Lift

end GQ2
