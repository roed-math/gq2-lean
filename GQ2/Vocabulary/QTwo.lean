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

Every declaration here imports Mathlib only, and this file is the source of the corresponding
Palomar challenge: `scripts/palomar/make_challenge.py` copies its declarations, shortening only
the docstrings.  Lean names auxiliary declarations by their position in a file, so the challenge
and the library agree constant for constant only while the declarations stay the same and in the
same order; do not add unrelated declarations here.
-/

/-! ### from `GQ2.Words` -/
namespace GQ2
open scoped Classical
/-- `x ^ ω₂`: the 2-primary part of a finite-order element.
Noncomputable because it uses `orderOf`; a computable variant parametrized by an explicit
exponent (a multiple of `Monoid.exponent G`) is a follow-up for the App. B cross-check. -/
noncomputable def powOmega2 {G : Type*} [Monoid G] (x : G) : G := x ^ omega2Exp (orderOf x)
@[inherit_doc] scoped notation:max x "^ω₂" => powOmega2 x
/-- Commutator `[x, y] = x⁻¹ y⁻¹ x y` (paper's convention). -/
def commP {G : Type*} [Group G] (x y : G) : G := x⁻¹ * y⁻¹ * x * y
/-- A "marking": an ordered quadruple of group elements `(σ, τ, x₀, x₁)`. -/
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
/-- `u i = (xᵢ τ) ^ ω₂`, with `u 0` and `u 1` the two used in the paper. -/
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
/-- `h₀ = (x₀ ^ g₀) · x₀ · d_g · d₀ · d₀² · h_c`.  (Note the bare `d₀` between `d_g` and `d₀²` —
paper eq. (3) and the App. B machine block agree on `dg*d0*d0^2`; it is what makes `h₀` an
instance of the class-two word `h_ϕ(X,D) = ϕ(X)·X·ϕ(D)·D·D²·[ϕ(D),D]` of paper Lemma 5.2.
A step-1 transcription dropped it; see `docs/erratum-h0-transcription.md`.) -/
def h0 : G := (conjP t.x₀ t.g0) * t.x₀ * t.dg * t.d0 * t.d0 ^ 2 * t.hc
/-- The tame relation `τ^σ = τ²`  (eq. 5). -/
def TameRel : Prop := conjP t.τ t.σ = t.τ ^ 2
/-- The wild relation `h₀ u₁⁻¹ x₁^σ c₀ = 1`  (eq. 6). -/
def WildRel : Prop := t.h0 * t.u1⁻¹ * (conjP t.x₁ t.σ) * t.c0 = 1
/-- The marking generates the whole group. -/
def Generates : Prop := Subgroup.closure {t.σ, t.τ, t.x₀, t.x₁} = ⊤
/-- The 2-core condition: the normal closure of `{x₀, x₁}` is a 2-group (paper Prop. 2.3:
equivalent to `x₀, x₁ ∈ O₂(G)`). -/
def Pro2Core : Prop := IsPGroup 2 (Subgroup.normalClosure {t.x₀, t.x₁})
/-- A marking is **admissible** if it generates, satisfies both relations, and its wild
generators have 2-group normal closure (paper §2, "admissible marked generating quadruple"). -/
def Admissible : Prop := t.Generates ∧ t.TameRel ∧ t.WildRel ∧ t.Pro2Core
end -- noncomputable section
end Marking
end GQ2

/-! ### from `GQ2.Subdirect` -/
namespace GQ2
open scoped Classical
namespace Marking
variable {G H : Type*} [Group G] [Group H]
/-- Push a marking forward along a group homomorphism. -/
def map (f : G →* H) (t : Marking G) : Marking H := ⟨f t.σ, f t.τ, f t.x₀, f t.x₁⟩
end Marking
end GQ2

/-! ### from `GQ2.GammaA` -/
open CategoryTheory ProfiniteGrp
namespace GQ2
/-- The **universal marking**: the four generators of the free profinite group on four letters,
in the paper's order `σ, τ, x₀, x₁`. -/
noncomputable def univMarking : Marking (FreeProfiniteGroup (Fin 4)) :=
  ⟨FreeProfiniteGroup.of 0, FreeProfiniteGroup.of 1,
   FreeProfiniteGroup.of 2, FreeProfiniteGroup.of 3⟩
/-- An open normal subgroup `U ≤ F₄` is **admissible** (paper §2.1) if the canonical finite
quotient `F₄ ⧸ U` carries an admissible pushed marking: the images of `σ, τ, x₀, x₁` generate,
satisfy relations (5) and (6) — equivalently (by `map_tameRelator_eq_one_iff` /
`map_wildRelator_eq_one_iff`) the profinite relator words die — and the normal closure of the
images of `x₀, x₁` is a 2-group.  Open normal subgroups are exactly the kernels of continuous
homs to finite discrete groups, so this encodes the paper's class `Q_A` of admissible finite
quotients (see `NA_le_ker` for the certificate). -/
def IsAdmissibleU (U : OpenNormalSubgroup (FreeProfiniteGroup (Fin 4))) : Prop :=
  (univMarking.map (QuotientGroup.mk' U.toSubgroup)).Admissible
/-- **`N_A`** (paper eq. (7)): the intersection of the kernels of all admissible finite
quotients of `F₄`, encoded as the intersection of all admissible open normal subgroups. -/
noncomputable def NA : Subgroup (FreeProfiniteGroup (Fin 4)) :=
  ⨅ U : {U : OpenNormalSubgroup (FreeProfiniteGroup (Fin 4)) // IsAdmissibleU U}, U.1.toSubgroup
instance NA_normal : NA.Normal :=
  Subgroup.normal_iInf_normal fun U => U.1.isNormal'
lemma NA_isClosed : IsClosed (NA : Set (FreeProfiniteGroup (Fin 4))) := by
  unfold NA
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun U => U.1.toOpenSubgroup.isClosed
/-- **`Γ_A`** (paper §2.1, eq. (7)): the marked quotient `F₄ ⧸ N_A` — the profinite group
"topologically generated by `σ, τ, x₀, x₁`, with the closed normal subgroup generated by
`x₀, x₁` pro-2, subject to relations (5) and (6)" of Theorem 1.2, constructed exactly as in the
paper as the largest quotient of `F₄` all of whose finite quotients are admissible. -/
noncomputable def GammaA : ProfiniteGrp :=
  haveI : IsClosed (NA : Set (FreeProfiniteGroup (Fin 4))) := NA_isClosed
  profiniteQuotient NA
end GQ2

/-! ### from `GQ2.Roe.Words` -/
namespace GQ2
open scoped Classical
namespace Marking
variable {G : Type*} [Group G] (t : Marking G)
noncomputable section
/-- `a = (x₀⁻³ τ)^ω₂` — note eq. (1.1) ⟦eq:defwords⟧, verbatim `a=(x_0^{-3}\tau)^{\omegaTwo}`.
Here `x₀⁻³ = (x₀³)⁻¹`.  (The `R` suffix avoids clashing with variables named `a`.) -/
def aR : G := powOmega2 ((t.x₀ ^ 3)⁻¹ * t.τ)
/-- `y₁ = x₁ ^ σ₂` — note eq. (1.1) ⟦eq:defwords⟧, verbatim `y_1=x_1^{\sigma_2}`, with
`σ₂ = σ^ω₂ = Marking.sigma2` (shared with `Γ_A`) and the conjugation convention
`x ^c g = g⁻¹xg`. -/
def y1R : G := conjP t.x₁ t.sigma2
/-- `c = [x₁, y₁]` — note eq. (1.1) ⟦eq:defwords⟧, verbatim `c=[x_1,y_1]`, with the commutator
convention `[x, y] = x⁻¹y⁻¹xy`. -/
def cR : G := commP t.x₁ t.y1R
/-- The **Roe wild relator value** `r_R` at a marking — note eq. (1.2) ⟦eq:relators⟧, verbatim
`\rR=(x_0^\sigma)^{-1}a\,x_1^2c`, i.e.

  `r_R = (x₀ ^c σ)⁻¹ · a · x₁² · c`   **in exactly this order**,

with `a = Marking.aR` and `c = Marking.cR`.  The `Γ_A` analogue is `Marking.wildValue`.  The two
`ω₂`-powers sit inside `aR` and inside `cR`'s `sigma2`; the finite-exponent form (for a concrete
integer representative of `ω₂`) is `wildValueExpR`. -/
def wildValueR : G := (conjP t.x₀ t.σ)⁻¹ * t.aR * t.x₁ ^ 2 * t.cR
/-- The **Roe wild relation** `r_R = 1` (note eq. (1.2) ⟦eq:relators⟧ / Definition 1.1
⟦def:GammaR⟧) — the Roe-candidate counterpart of `Marking.WildRel`. -/
def WildRelR : Prop := t.wildValueR = 1
/-- A marking is **`R`-admissible** if it generates, satisfies the tame relation and the Roe wild
relation, and its wild generators have 2-group normal closure — note Definition 1.1 ⟦def:GammaR⟧:
"the distinguished tuple generates the quotient, the two words in eq. (1.2) vanish, and the normal
closure of the images of `x₀, x₁` is a 2-group".  `Generates`, `TameRel` and `Pro2Core` are reused
verbatim from the `Γ_A` development (`GQ2.Words`); only the wild relation differs. -/
def AdmissibleR : Prop := t.Generates ∧ t.TameRel ∧ t.WildRelR ∧ t.Pro2Core
end -- noncomputable section
end Marking
end GQ2

/-! ### from `GQ2.Roe.GammaR` -/
open CategoryTheory ProfiniteGrp
namespace GQ2
/-- An open normal subgroup `U ≤ F₄` is **`R`-admissible** (note Definition 1.1 ⟦def:GammaR⟧) if
the canonical finite quotient `F₄ ⧸ U` carries an `R`-admissible pushed marking: the images of
`σ, τ, x₀, x₁` generate, satisfy the tame relation and the Roe wild relation — equivalently (by
`map_tameRelator_eq_one_iff` / `map_wildRelatorR_eq_one_iff`) the profinite relator words die —
and the normal closure of the images of `x₀, x₁` is a 2-group.  Roe counterpart of
`GQ2.IsAdmissibleU`. -/
def IsAdmissibleUR (U : OpenNormalSubgroup (FreeProfiniteGroup (Fin 4))) : Prop :=
  (univMarking.map (QuotientGroup.mk' U.toSubgroup)).AdmissibleR
/-- **`N_R`** (note Definition 1.1 ⟦def:GammaR⟧): the intersection of the kernels of all
`R`-admissible finite quotients of `F₄`, encoded as the intersection of all `R`-admissible open
normal subgroups.  Roe counterpart of `GQ2.NA`. -/
noncomputable def NR : Subgroup (FreeProfiniteGroup (Fin 4)) :=
  ⨅ U : {U : OpenNormalSubgroup (FreeProfiniteGroup (Fin 4)) // IsAdmissibleUR U}, U.1.toSubgroup
instance NR_normal : NR.Normal :=
  Subgroup.normal_iInf_normal fun U => U.1.isNormal'
lemma NR_isClosed : IsClosed (NR : Set (FreeProfiniteGroup (Fin 4))) := by
  unfold NR
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun U => U.1.toOpenSubgroup.isClosed
/-- **`Γ_R`** (note Definition 1.1 ⟦def:GammaR⟧): the marked quotient `F₄ ⧸ N_R` — the largest
quotient of `F₄` all of whose finite quotients are `R`-admissible, constructed exactly as `Γ_A`
but with the Roe wild relation.  Roe counterpart of `GQ2.GammaA`. -/
noncomputable def GammaR : ProfiniteGrp :=
  haveI : IsClosed (NR : Set (FreeProfiniteGroup (Fin 4))) := NR_isClosed
  profiniteQuotient NR
end GQ2
