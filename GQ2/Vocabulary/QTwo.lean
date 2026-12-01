/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe
-/
module

public import GQ2.Vocabulary.Base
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
# Vocabulary of the `ℚ₂` presentation statements: the candidate groups `Γ_A` and `Γ_R`.

Every declaration here depends on Mathlib only, and this file is the source of the corresponding
Palomar challenge: `scripts/palomar/make_challenge.py` copies everything below the first `###`
heading verbatim.  Lean names auxiliary declarations by their position in a file, so the challenge
and the library agree constant for constant only while the declarations stay the same and in the
same order; do not add unrelated declarations here.
-/

/-! ### Markings `(σ, τ, x₀, x₁)` and the relations of `Γ_A` -/
namespace GQ2
open scoped Classical
/-- `x ^ω₂`: the 2-primary part `x ^ omega2Exp (orderOf x)` of a finite-order element `x`.  It is
`1` when `x` has infinite order. -/
noncomputable def powOmega2 {G : Type*} [Monoid G] (x : G) : G := x ^ omega2Exp (orderOf x)
@[inherit_doc] scoped notation:max x "^ω₂" => powOmega2 x
/-- Commutator `[x, y] = x⁻¹ y⁻¹ x y`. -/
def commP {G : Type*} [Group G] (x y : G) : G := x⁻¹ * y⁻¹ * x * y
/-- A marking: an ordered quadruple `(σ, τ, x₀, x₁)` of elements of `G`. -/
structure Marking (G : Type*) where
  σ : G
  τ : G
  x₀ : G
  x₁ : G
deriving DecidableEq
namespace Marking
variable {G : Type*} [Group G] (t : Marking G)
noncomputable section
/-- `σ₂ = σ ^ ω₂`. -/
def sigma2 : G := powOmega2 t.σ
/-- `(x τ) ^ω₂`, for an element `x` of `G`. -/
def u (xi : G) : G := powOmega2 (xi * t.τ)
/-- `u₀ = (x₀ τ) ^ ω₂`. -/
def u0 : G := t.u t.x₀
/-- `u₁ = (x₁ τ) ^ ω₂`. -/
def u1 : G := t.u t.x₁
/-- `d₀ = u₀ x₀⁻¹`. -/
def d0 : G := t.u0 * t.x₀⁻¹
/-- `z₀ = x₀ ^ σ₂`. -/
def z0 : G := conjP t.x₀ t.sigma2
/-- `c₀ = [d₀, z₀]`. -/
def c0 : G := commP t.d0 t.z0
/-- `g₀ = σ₂²`. -/
def g0 : G := t.sigma2 ^ 2
/-- `d_g = d₀ ^ g₀`. -/
def dg : G := conjP t.d0 t.g0
/-- `h_c = [d_g, d₀]`. -/
def hc : G := commP t.dg t.d0
/-- `h₀ = x₀^{g₀} · x₀ · d_g · d₀ · d₀² · h_c`. -/
def h0 : G := (conjP t.x₀ t.g0) * t.x₀ * t.dg * t.d0 * t.d0 ^ 2 * t.hc
/-- The tame relation `τ^σ = τ²`. -/
def TameRel : Prop := conjP t.τ t.σ = t.τ ^ 2
/-- The wild relation `h₀ u₁⁻¹ x₁^σ c₀ = 1` of `Γ_A`. -/
def WildRel : Prop := t.h0 * t.u1⁻¹ * (conjP t.x₁ t.σ) * t.c0 = 1
/-- The marking generates `G`. -/
def Generates : Prop := Subgroup.closure {t.σ, t.τ, t.x₀, t.x₁} = ⊤
/-- The normal closure of `{x₀, x₁}` is a 2-group. -/
def Pro2Core : Prop := IsPGroup 2 (Subgroup.normalClosure {t.x₀, t.x₁})
/-- A marking is admissible if it generates `G`, satisfies the tame relation and the wild relation,
and the normal closure of its wild generators `x₀, x₁` is a 2-group. -/
def Admissible : Prop := t.Generates ∧ t.TameRel ∧ t.WildRel ∧ t.Pro2Core
end -- noncomputable section
end Marking
end GQ2

/-! ### Pushing a marking forward -/
namespace GQ2
open scoped Classical
namespace Marking
variable {G H : Type*} [Group G] [Group H]
/-- Push a marking forward along a group homomorphism. -/
def map (f : G →* H) (t : Marking G) : Marking H := ⟨f t.σ, f t.τ, f t.x₀, f t.x₁⟩
end Marking
end GQ2

/-! ### The group `Γ_A` -/
open CategoryTheory ProfiniteGrp
namespace GQ2
/-- The universal marking: the four generators of the free profinite group `F₄` on four letters,
in the order `σ, τ, x₀, x₁`. -/
noncomputable def univMarking : Marking (FreeProfiniteGroup (Fin 4)) :=
  ⟨FreeProfiniteGroup.of 0, FreeProfiniteGroup.of 1,
   FreeProfiniteGroup.of 2, FreeProfiniteGroup.of 3⟩
/-- An open normal subgroup `U ≤ F₄` is admissible if the image of the universal marking in the
finite quotient `F₄ ⧸ U` is admissible.  Open normal subgroups are exactly the kernels of
continuous homomorphisms to finite groups, so these are the admissible finite quotients of `F₄`. -/
def IsAdmissibleU (U : OpenNormalSubgroup (FreeProfiniteGroup (Fin 4))) : Prop :=
  (univMarking.map (QuotientGroup.mk' U.toSubgroup)).Admissible
/-- `N_A`: the intersection of all admissible open normal subgroups of `F₄`. -/
noncomputable def NA : Subgroup (FreeProfiniteGroup (Fin 4)) :=
  ⨅ U : {U : OpenNormalSubgroup (FreeProfiniteGroup (Fin 4)) // IsAdmissibleU U}, U.1.toSubgroup
instance NA_normal : NA.Normal :=
  Subgroup.normal_iInf_normal fun U => U.1.isNormal'
lemma NA_isClosed : IsClosed (NA : Set (FreeProfiniteGroup (Fin 4))) := by
  unfold NA
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun U => U.1.toOpenSubgroup.isClosed
/-- `Γ_A = F₄ ⧸ N_A`: the largest quotient of `F₄` all of whose finite quotients are admissible.
It is the profinite group topologically generated by `σ, τ, x₀, x₁`, subject to the tame relation
and the wild relation, in which the closed normal subgroup generated by `x₀, x₁` is pro-2. -/
noncomputable def GammaA : ProfiniteGrp :=
  haveI : IsClosed (NA : Set (FreeProfiniteGroup (Fin 4))) := NA_isClosed
  profiniteQuotient NA
end GQ2

/-! ### The wild relation of `Γ_R` -/
namespace GQ2
open scoped Classical
namespace Marking
variable {G : Type*} [Group G] (t : Marking G)
noncomputable section
/-- `a = (x₀⁻³ τ) ^ω₂`. -/
def aR : G := powOmega2 ((t.x₀ ^ 3)⁻¹ * t.τ)
/-- `y₁ = x₁ ^ σ₂`. -/
def y1R : G := conjP t.x₁ t.sigma2
/-- `c = [x₁, y₁]`. -/
def cR : G := commP t.x₁ t.y1R
/-- The wild relator `r_R = (x₀^σ)⁻¹ · a · x₁² · c` of `Γ_R`. -/
def wildValueR : G := (conjP t.x₀ t.σ)⁻¹ * t.aR * t.x₁ ^ 2 * t.cR
/-- The wild relation `r_R = 1` of `Γ_R`. -/
def WildRelR : Prop := t.wildValueR = 1
/-- A marking is `R`-admissible if it generates `G`, satisfies the tame relation and the wild
relation `r_R = 1`, and the normal closure of its wild generators `x₀, x₁` is a 2-group. -/
def AdmissibleR : Prop := t.Generates ∧ t.TameRel ∧ t.WildRelR ∧ t.Pro2Core
end -- noncomputable section
end Marking
end GQ2

/-! ### The group `Γ_R` -/
open CategoryTheory ProfiniteGrp
namespace GQ2
/-- An open normal subgroup `U ≤ F₄` is `R`-admissible if the image of the universal marking in the
finite quotient `F₄ ⧸ U` is `R`-admissible. -/
def IsAdmissibleUR (U : OpenNormalSubgroup (FreeProfiniteGroup (Fin 4))) : Prop :=
  (univMarking.map (QuotientGroup.mk' U.toSubgroup)).AdmissibleR
/-- `N_R`: the intersection of all `R`-admissible open normal subgroups of `F₄`. -/
noncomputable def NR : Subgroup (FreeProfiniteGroup (Fin 4)) :=
  ⨅ U : {U : OpenNormalSubgroup (FreeProfiniteGroup (Fin 4)) // IsAdmissibleUR U}, U.1.toSubgroup
instance NR_normal : NR.Normal :=
  Subgroup.normal_iInf_normal fun U => U.1.isNormal'
lemma NR_isClosed : IsClosed (NR : Set (FreeProfiniteGroup (Fin 4))) := by
  unfold NR
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun U => U.1.toOpenSubgroup.isClosed
/-- `Γ_R = F₄ ⧸ N_R`: the largest quotient of `F₄` all of whose finite quotients are `R`-admissible.
It is built as `Γ_A` is, with the wild relation `r_R = 1` in place of that of `Γ_A`. -/
noncomputable def GammaR : ProfiniteGrp :=
  haveI : IsClosed (NR : Set (FreeProfiniteGroup (Fin 4))) := NR_isClosed
  profiniteQuotient NR
end GQ2
