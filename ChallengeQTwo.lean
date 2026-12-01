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
# A presentation of the absolute Galois group of `ℚ₂`

Let `F₄` be the free profinite group on `σ, τ, x₀, x₁`.  A finite quotient of `F₄` is *admissible*
when the images of the generators generate it, satisfy the tame relation `τ^σ = τ²` and one wild
relation, and the normal closure of the images of `x₀, x₁` is a 2-group.  The candidate group is
`F₄ ⧸ N`, with `N` the intersection of the kernels of all admissible finite quotients.

Two wild relations give two candidates: `GQ2.GammaA`, with `h₀ u₁⁻¹ x₁^σ c₀ = 1`
(`GQ2.Marking.WildRel`), and `GQ2.GammaR`, with `(x₀^σ)⁻¹ a x₁² c = 1` (`GQ2.Marking.WildRelR`).
Both theorems at the end of this file say the candidate is isomorphic, as a topological group, to
`Gal(ℚ̄₂/ℚ₂)`.

Conventions: `x^g = g⁻¹xg`, `[x,y] = x⁻¹y⁻¹xy`, and `x^ω₂` is the 2-primary part of a finite-order
element `x`.

Every declaration imports Mathlib only.  The definitions are those of the library
(`GQ2/Vocabulary/`), copied by `scripts/palomar/make_challenge.py` with shortened docstrings.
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
`map_wildRelator_eq_one_iff`) the profinite relator words die — and the normal closure of the -/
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
`\rR=(x_0^\sigma)^{-1}a\,x_1^2c`, i.e. -/
def wildValueR : G := (conjP t.x₀ t.σ)⁻¹ * t.aR * t.x₁ ^ 2 * t.cR
/-- The **Roe wild relation** `r_R = 1` (note eq. (1.2) ⟦eq:relators⟧ / Definition 1.1
⟦def:GammaR⟧) — the Roe-candidate counterpart of `Marking.WildRel`. -/
def WildRelR : Prop := t.wildValueR = 1
/-- A marking is **`R`-admissible** if it generates, satisfies the tame relation and the Roe wild
relation, and its wild generators have 2-group normal closure — note Definition 1.1 ⟦def:GammaR⟧:
"the distinguished tuple generates the quotient, the two words in eq. (1.2) vanish, and the normal
closure of the images of `x₀, x₁` is a 2-group". -/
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
`map_tameRelator_eq_one_iff` / `map_wildRelatorR_eq_one_iff`) the profinite relator words die — -/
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

/-! ### The statement -/
namespace GQ2

/-- The absolute Galois group of `ℚ₂` is isomorphic, as a topological group, to `Γ_A`. -/
theorem gammaA_equiv_absGalQ2 :
    Nonempty (ContinuousMulEquiv GammaA AbsGalQ2) := sorry

/-- The absolute Galois group of `ℚ₂` is isomorphic, as a topological group, to `Γ_R`. -/
theorem gammaR_equiv_absGalQ2 :
    Nonempty (ContinuousMulEquiv GammaR AbsGalQ2) := sorry

end GQ2
