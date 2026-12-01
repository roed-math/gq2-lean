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
# Presentations of the absolute Galois groups of finite extensions of `ℚ₂`

For `n, q : ℕ` and a word `R` in the letters `σ, τ, x₀, …, x_n`, the group `Γ(n, q, R)`
(`GQ2.Dyadic.GammaR`) is the largest quotient of the free profinite group on those letters all of
whose finite quotients satisfy `τ^σ = τ^q` and `R = 1` and have the normal closure of the images of
the `x_i` a 2-group.

The theorem at the end of this file: let `K` be a finite extension of `ℚ₂` such that `K(√-1)/K` is
ramified (`GQ2.HasEqualNormValueGroups` fails).  Then `Gal(ℚ̄₂/K)` is isomorphic, as a topological
group, to `Γ(n, q, R)` with `n = [K : ℚ₂]`, `q` the residue cardinality of `K`, and `R` a word in
one of the six families of `GQ2.Dyadic.IsBranchWord`.

Words are syntax (`GQ2.Dyadic.PWord`): products, inverses, conjugates `u^g = g⁻¹ug`, commutators
`[u,v] = u⁻¹v⁻¹uv`, and powers with exponents in `ℤ`, `ℤ₂` or `ℤ̂`; `ω₂ ∈ ℤ̂` is the idempotent
projecting onto the pro-2 component, and `σ₂ = σ^{ω₂}`.

Every declaration depends on Mathlib only.  The definitions are those of the library
(`GQ2/Vocabulary/`), copied verbatim by `scripts/palomar/make_challenge.py`.
-/

/-! ### Conventions: the exponent `ω₂` and conjugation -/
namespace GQ2
open scoped Classical
/-- An integer representative modulo `n` of the profinite idempotent `ω₂ ∈ ℤ̂`: the residue
`e ∈ [0, n)` with `e ≡ 1` modulo the 2-part `2^{v₂ n}` of `n` and `e ≡ 0` modulo its odd part `m`,
computed as `m ^ (2^{v₂ n - 1}) % n`.  It is `0` when `n` is odd. -/
def omega2Exp (n : ℕ) : ℕ :=
  let a := n.factorization 2
  if a = 0 then 0 else (n / 2 ^ a) ^ (2 ^ (a - 1)) % n
/-- Right conjugation `x ^c g = g⁻¹ x g`. -/
def conjP {G : Type*} [Group G] (x g : G) : G := g⁻¹ * x * g
@[inherit_doc] scoped notation:max x " ^c " g => conjP x g
end GQ2

/-! ### Free profinite groups -/
open CategoryTheory
namespace GQ2
universe u
/-- The free profinite group on a type `X`: the profinite completion of the discrete free group
`FreeGroup X`. -/
noncomputable def FreeProfiniteGroup (X : Type u) : ProfiniteGrp.{u} :=
  ProfiniteGrp.profiniteCompletion.obj (GrpCat.of (FreeGroup X))
/-- The generator of `FreeProfiniteGroup X` attached to `x : X`. -/
noncomputable def FreeProfiniteGroup.of {X : Type u} (x : X) : FreeProfiniteGroup X :=
  ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (FreeGroup X)) (FreeGroup.of x)
end GQ2

/-! ### Quotients of profinite groups by closed normal subgroups -/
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
/-- `G ⧸ N` is totally disconnected for `G` profinite and `N` closed normal.  With the ambient
compactness, Hausdorff and topological-group instances, this makes `G ⧸ N` profinite. -/
instance instTotallyDisconnectedSpace_quotient [IsClosed (N : Set G)] :
    TotallyDisconnectedSpace (G ⧸ N) :=
  haveI : TotallySeparatedSpace (G ⧸ N) :=
    totallySeparatedSpace_of_t0_of_basis_clopen (isTopologicalBasis_clopen_quotient N)
  inferInstance
/-- The quotient of a profinite group `G` by a closed normal subgroup `N`, as an object of
`ProfiniteGrp`. -/
def profiniteQuotient [IsClosed (N : Set G)] : ProfiniteGrp :=
  ProfiniteGrp.of (G ⧸ N)
end GQ2

/-! ### The absolute Galois group of `ℚ₂` -/
namespace GQ2
open scoped Classical
/-- `G_{ℚ₂} = Gal(ℚ̄₂/ℚ₂)`, the absolute Galois group of the 2-adic numbers, as a topological group.
-/
noncomputable abbrev AbsGalQ2 : Type := Field.absoluteGaloisGroup ℚ_[2]
end GQ2

/-! ### The alphabet `σ, τ, x₀, …, x_n` and the numerical parameters -/
namespace GQ2.Dyadic
/-- The alphabet of the presentation in degree `n`: `σ` (a Frobenius lift), `τ` (a tame generator)
and the wild generators `x₀, …, x_n`. -/
inductive Generator (n : ℕ)
  /-- The Frobenius-lift generator `σ`. -/
  | sigma
  /-- The tame generator `τ`. -/
  | tau
  /-- The wild generator `x i`, `0 ≤ i ≤ n`. -/
  | wild (i : Fin (n + 1))
  deriving DecidableEq, Fintype, Repr
/-- A marking of the alphabet in `G`: an element of `G` for each letter `σ, τ, x₀, …, x_n`. -/
structure Marking (n : ℕ) (G : Type*) where
  /-- The underlying assignment of a group element to each generator letter. -/
  toFun : Generator n → G
namespace Marking
variable {n : ℕ} {G H K : Type*}
instance instFunLike : FunLike (Marking n G) (Generator n) G where
  coe := Marking.toFun
  coe_injective := by rintro ⟨f⟩ ⟨g⟩ h; exact congrArg Marking.mk h
variable (t : Marking n G)
end Marking
/-- `m = 2^{α-1}`. -/
def m (α : ℕ) : ℕ := 2 ^ (α - 1)
/-- `s = 2^r`. -/
def s (r : ℕ) : ℕ := 2 ^ r
/-- The sign parameter `ε` as a number: `1` if `ε` is true, `0` otherwise. -/
def epsVal (ε : Bool) : ℕ := cond ε 1 0
/-- `p = ε · 2^{r-1}`, the exponent of `σ₂` in the letter `B = x₁ σ₂^p` of the procyclic `M` family.
-/
def p (ε : Bool) (r : ℕ) : ℕ := epsVal ε * 2 ^ (r - 1)
end GQ2.Dyadic

/-! ### Compatibility of the `ω₂` exponents across levels -/
namespace GQ2
open scoped Classical
/-- The odd part of `n` divides `omega2Exp n`. -/
theorem oddPart_dvd_omega2Exp (n : ℕ) :
    (n / 2 ^ n.factorization 2) ∣ omega2Exp n := by
  unfold omega2Exp
  by_cases haz : n.factorization 2 = 0
  · simp [haz]
  · simp only [haz, if_false]
    rw [Nat.dvd_mod_iff (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))]
    exact dvd_pow_self _ (by positivity)
/-- `omega2Exp n ≡ 1` modulo the 2-part `2 ^ v₂(n)` of `n`, when `n` is even. -/
theorem omega2Exp_modEq_one {n : ℕ} (hn : n ≠ 0) (ha : n.factorization 2 ≠ 0) :
    omega2Exp n ≡ 1 [MOD 2 ^ n.factorization 2] := by
  set a := n.factorization 2 with hadef
  have h2a : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  -- `x % n ≡ x` modulo `2^a` since `2^a ∣ n`.
  have hmodn : omega2Exp n ≡ (n / 2 ^ a) ^ (2 ^ (a - 1)) [MOD 2 ^ a] := by
    unfold omega2Exp
    simp only [← hadef, ha, if_false]
    exact (Nat.mod_modEq _ _).of_dvd h2a
  -- The odd part is coprime to `2^a`, so Euler applies with `φ(2^a) = 2^(a-1)`.
  have hnd : ¬ (2 : ℕ) ∣ (n / 2 ^ a) := Nat.not_dvd_ordCompl Nat.prime_two hn
  have hcop : Nat.Coprime (n / 2 ^ a) (2 ^ a) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hnd).symm).pow_right a
  have htot : Nat.totient (2 ^ a) = 2 ^ (a - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.pos_of_ne_zero ha)]; simp
  exact hmodn.trans (htot ▸ Nat.ModEq.pow_totient hcop)
/-- For `N ∣ M` with `M ≠ 0`, `omega2Exp M ≡ omega2Exp N [MOD N]`.  This makes the family
`(omega2Exp N)_N` an element of `ℤ̂ = lim ℤ/N`. -/
theorem omega2Exp_modEq {N M : ℕ} (hdvd : N ∣ M) (hM : M ≠ 0) :
    omega2Exp M ≡ omega2Exp N [MOD N] := by
  have hN : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hdvd
  -- Congruent modulo the 2-part `2 ^ v₂(N)` (both `≡ 1`).
  have h2 : omega2Exp M ≡ omega2Exp N [MOD 2 ^ N.factorization 2] := by
    by_cases hα : N.factorization 2 = 0
    · rw [hα, pow_zero]; exact Nat.modEq_one
    · have hle : N.factorization 2 ≤ M.factorization 2 :=
        (Nat.factorization_le_iff_dvd hN hM).mpr hdvd 2
      exact ((omega2Exp_modEq_one hM (fun h0 => hα (Nat.le_zero.mp (h0 ▸ hle)))).of_dvd
        (pow_dvd_pow 2 hle)).trans (omega2Exp_modEq_one hN hα).symm
  -- Congruent modulo the odd part `N / 2 ^ v₂(N)` (both `≡ 0`).
  have hodd : omega2Exp M ≡ omega2Exp N [MOD N / 2 ^ N.factorization 2] := by
    have e1 : (N / 2 ^ N.factorization 2) ∣ omega2Exp N := oddPart_dvd_omega2Exp N
    have e2 : (N / 2 ^ N.factorization 2) ∣ omega2Exp M :=
      (Nat.ordCompl_dvd_ordCompl_of_dvd hdvd 2).trans (oddPart_dvd_omega2Exp M)
    exact (Nat.modEq_zero_iff_dvd.mpr e2).trans (Nat.modEq_zero_iff_dvd.mpr e1).symm
  -- CRT: combine over the coprime factorisation `N = 2^{v₂ N} · (N / 2^{v₂ N})`.
  have hcop : Nat.Coprime (2 ^ N.factorization 2) (N / 2 ^ N.factorization 2) :=
    Nat.Coprime.pow_left _
      ((Nat.prime_two.coprime_iff_not_dvd).mpr (Nat.not_dvd_ordCompl Nat.prime_two hN))
  have hcrt := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, hodd⟩
  rwa [Nat.ordProj_mul_ordCompl_eq_self N 2] at hcrt
end GQ2

/-! ### `ℤ̂` and profinite powers -/
open CategoryTheory ProfiniteGrp
namespace GQ2
section IntLevel
/-- In the quotient of `Multiplicative ℤ` by a subgroup, the class of the generator has order the
index (`0` if the index is infinite). -/
lemma orderOf_mk_ofAdd_one (H : Subgroup (Multiplicative ℤ)) :
    orderOf ((Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) : Multiplicative ℤ ⧸ H)
      = H.index := by
  have hgen : ∀ y : Multiplicative ℤ ⧸ H,
      y ∈ Subgroup.zpowers
        ((Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) : Multiplicative ℤ ⧸ H) := by
    intro y
    induction y using QuotientGroup.induction_on with
    | H x =>
      refine Subgroup.mem_zpowers_iff.mpr ⟨x.toAdd, ?_⟩
      rw [← QuotientGroup.mk_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  rw [← Nat.card_zpowers, (Subgroup.eq_top_iff' _).mpr hgen, Subgroup.index_eq_card]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv
/-- Membership in a subgroup of `Multiplicative ℤ` is divisibility by its index. -/
lemma ofAdd_mem_iff_index_dvd {H : Subgroup (Multiplicative ℤ)} {a : ℤ} :
    Multiplicative.ofAdd a ∈ H ↔ (H.index : ℤ) ∣ a := by
  have hq : ((Multiplicative.ofAdd a : Multiplicative ℤ) : Multiplicative ℤ ⧸ H)
      = ((Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) : Multiplicative ℤ ⧸ H) ^ a := by
    rw [← QuotientGroup.mk_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [← QuotientGroup.eq_one_iff, hq, ← orderOf_dvd_iff_zpow_eq_one, orderOf_mk_ofAdd_one]
/-- Classes of integers in a quotient of `Multiplicative ℤ` are congruence classes modulo the
index. -/
lemma mk_ofAdd_eq_mk_ofAdd_iff {H : Subgroup (Multiplicative ℤ)} {a b : ℤ} :
    ((Multiplicative.ofAdd a : Multiplicative ℤ) : Multiplicative ℤ ⧸ H)
      = ((Multiplicative.ofAdd b : Multiplicative ℤ) : Multiplicative ℤ ⧸ H)
      ↔ (H.index : ℤ) ∣ b - a := by
  rw [QuotientGroup.eq, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub, ofAdd_mem_iff_index_dvd]
end IntLevel
open ProfiniteGrp.ProfiniteCompletion in
/-- `ℤ̂`, the profinite completion of the integers.  It is built as the completion of
`Multiplicative ℤ`, so its group operation is addition of exponents:
`x ^ᶻ (γ * δ) = x ^ᶻ γ * x ^ᶻ δ`. -/
def Zhat : ProfiniteGrp :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ))
namespace Zhat
/-- The canonical map `ℤ → ℤ̂`, written multiplicatively: `ofInt (a + b) = ofInt a * ofInt b`. -/
def ofInt (n : ℤ) : Zhat :=
  ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Multiplicative ℤ)) (Multiplicative.ofAdd n)
end Zhat
set_option backward.isDefEq.respectTransparency false in
/-- The idempotent `ω₂ ∈ ℤ̂`: the element that is `1` in the pro-2 component and `0` in the odd
components.  Its component at a finite-index subgroup `H ≤ ℤ` is the class of
`omega2Exp [ℤ : H]`. -/
noncomputable def omega2 : Zhat :=
  ⟨fun H => QuotientGroup.mk (Multiplicative.ofAdd (omega2Exp H.toSubgroup.index : ℤ)),
   fun H K π => by
    show QuotientGroup.map H.toSubgroup K.toSubgroup (MonoidHom.id _) π.le
        (QuotientGroup.mk (Multiplicative.ofAdd (omega2Exp H.toSubgroup.index : ℤ)))
      = QuotientGroup.mk (Multiplicative.ofAdd (omega2Exp K.toSubgroup.index : ℤ))
    rw [QuotientGroup.map_mk, MonoidHom.id_apply]
    exact mk_ofAdd_eq_mk_ofAdd_iff.mpr
      ((omega2Exp_modEq (Subgroup.index_dvd_of_le π.le)
        Subgroup.FiniteIndex.index_ne_zero).dvd)⟩
section ZpowHat
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
/-- For `x` in a profinite group `G`, the continuous homomorphism `ℤ̂ ⟶ G` extending `n ↦ xⁿ`. -/
noncomputable def zpowHatHom (x : G) : Zhat ⟶ ProfiniteGrp.of G :=
  ProfiniteGrp.ProfiniteCompletion.lift (P := ProfiniteGrp.of G) (GrpCat.ofHom (zpowersHom G x))
/-- `x ^ᶻ γ`: the power of an element `x` of a profinite group by a profinite exponent `γ : ℤ̂`.  It
extends integer powers continuously. -/
noncomputable def zpowHat (x : G) (γ : Zhat) : G := zpowHatHom x γ
@[inherit_doc] scoped infixr:75 " ^ᶻ " => zpowHat
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H]
end ZpowHat
end GQ2

/-! ### Exponents in `ℤ₂`, and word syntax -/
namespace GQ2.Dyadic
section PadicExponent
open PadicInt
/-- An integer representative modulo `N` of the profinite exponent `z · ω₂`, for `z : ℤ₂`: it is
`≡ z` modulo the 2-part of `N` and `≡ 0` modulo its odd part. -/
noncomputable def padicOmega2Exp (z : ℤ_[2]) (N : ℕ) : ℕ :=
  (toZModPow (N.factorization 2) z).val * omega2Exp N
/-- For `α ≤ β`, the residues of `z : ℤ₂` modulo `2^β` and modulo `2^α` agree modulo `2^α`. -/
theorem val_toZModPow_modEq {α β : ℕ} (h : α ≤ β) (z : ℤ_[2]) :
    (toZModPow β z).val ≡ (toZModPow α z).val [MOD 2 ^ α] := by
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_val]
  have := congrArg (fun f => (f : ℤ_[2] →+* ZMod (2 ^ α)) z)
    (zmod_cast_comp_toZModPow (p := 2) α β h)
  simpa [ZMod.castHom_apply] using this
/-- For `N ∣ M` with `M ≠ 0`, `padicOmega2Exp z M ≡ padicOmega2Exp z N [MOD N]`. -/
theorem padicOmega2Exp_modEq {N M : ℕ} (hdvd : N ∣ M) (hM : M ≠ 0) (z : ℤ_[2]) :
    padicOmega2Exp z M ≡ padicOmega2Exp z N [MOD N] := by
  have hN : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hdvd
  have hle : N.factorization 2 ≤ M.factorization 2 :=
    (Nat.factorization_le_iff_dvd hN hM).mpr hdvd 2
  -- Congruent modulo the `2`-part `2 ^ v₂(N)`: there `ω₂ ≡ 1` at both levels.
  have h2 : padicOmega2Exp z M ≡ padicOmega2Exp z N [MOD 2 ^ N.factorization 2] := by
    by_cases hα : N.factorization 2 = 0
    · rw [hα, pow_zero]; exact Nat.modEq_one
    · have hoM : omega2Exp M ≡ 1 [MOD 2 ^ N.factorization 2] :=
        (omega2Exp_modEq_one hM (fun h0 => hα (Nat.le_zero.mp (h0 ▸ hle)))).of_dvd
          (pow_dvd_pow 2 hle)
      have hoN : omega2Exp N ≡ 1 [MOD 2 ^ N.factorization 2] := omega2Exp_modEq_one hN hα
      calc padicOmega2Exp z M
          ≡ (toZModPow (N.factorization 2) z).val * 1 [MOD 2 ^ N.factorization 2] :=
            Nat.ModEq.mul (val_toZModPow_modEq hle z) hoM
        _ ≡ (toZModPow (N.factorization 2) z).val * omega2Exp N [MOD 2 ^ N.factorization 2] :=
            Nat.ModEq.mul_left _ hoN.symm
  -- Congruent modulo the odd part `N / 2 ^ v₂(N)`: there both sides are `≡ 0`.
  have hodd : padicOmega2Exp z M ≡ padicOmega2Exp z N [MOD N / 2 ^ N.factorization 2] := by
    have e1 : (N / 2 ^ N.factorization 2) ∣ padicOmega2Exp z N :=
      Dvd.dvd.mul_left (oddPart_dvd_omega2Exp N) _
    have e2 : (N / 2 ^ N.factorization 2) ∣ padicOmega2Exp z M :=
      Dvd.dvd.mul_left
        ((Nat.ordCompl_dvd_ordCompl_of_dvd hdvd 2).trans (oddPart_dvd_omega2Exp M)) _
    exact (Nat.modEq_zero_iff_dvd.mpr e2).trans (Nat.modEq_zero_iff_dvd.mpr e1).symm
  -- CRT over the coprime factorisation `N = 2^{v₂ N} · (N / 2^{v₂ N})`.
  have hcop : Nat.Coprime (2 ^ N.factorization 2) (N / 2 ^ N.factorization 2) :=
    Nat.Coprime.pow_left _
      ((Nat.prime_two.coprime_iff_not_dvd).mpr (Nat.not_dvd_ordCompl Nat.prime_two hN))
  have hcrt := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, hodd⟩
  rwa [Nat.ordProj_mul_ordCompl_eq_self N 2] at hcrt
set_option backward.isDefEq.respectTransparency false in
/-- The embedding `ℤ₂ ↪ ℤ̂`, `z ↦ z · ω₂`: the element whose pro-2 component is `z` and whose odd
components vanish. -/
noncomputable def padicOmega2 (z : ℤ_[2]) : Zhat :=
  ⟨fun H => QuotientGroup.mk (Multiplicative.ofAdd (padicOmega2Exp z H.toSubgroup.index : ℤ)),
   fun H K π => by
    show QuotientGroup.map H.toSubgroup K.toSubgroup (MonoidHom.id _) π.le
        (QuotientGroup.mk (Multiplicative.ofAdd (padicOmega2Exp z H.toSubgroup.index : ℤ)))
      = QuotientGroup.mk (Multiplicative.ofAdd (padicOmega2Exp z K.toSubgroup.index : ℤ))
    rw [QuotientGroup.map_mk, MonoidHom.id_apply]
    exact mk_ofAdd_eq_mk_ofAdd_iff.mpr
      ((padicOmega2Exp_modEq (Subgroup.index_dvd_of_le π.le)
        Subgroup.FiniteIndex.index_ne_zero z).dvd)⟩
/-- `η̂ ∈ ℤ̂` for `η : ℤ₂`: the exponent whose pro-2 component is `η` and whose odd components are
all `1`.  Additively, `η̂ = 1 + (η − 1) · ω₂`. -/
noncomputable def etaHatZ (η : ℤ_[2]) : Zhat := Zhat.ofInt 1 * padicOmega2 (η - 1)
end PadicExponent
/-- A pair of integers `(num, den)` standing for the 2-adic number `η = num · den⁻¹`, with `den`
meant to be odd. -/
structure EtaData where
  /-- The numerator of `η = num / den`. -/
  num : ℤ
  /-- The denominator of `η = num / den`; odd, hence a `2`-adic unit. -/
  den : ℤ
  deriving DecidableEq, Repr
namespace EtaData
/-- The 2-adic integer `num · den⁻¹`; it is `0` when `den` is even. -/
noncomputable def toPadic (e : EtaData) : ℤ_[2] := (e.num : ℤ_[2]) * PadicInt.inv (e.den : ℤ_[2])
/-- The exponent `η̂ ∈ ℤ̂` of an `EtaData` pair. -/
noncomputable def toZhat (e : EtaData) : Zhat := etaHatZ e.toPadic
end EtaData
/-- Words over an alphabet `Gen`, as syntax: products, inverses, right conjugates `u^g = g⁻¹ u g`,
commutators `[u, v] = u⁻¹ v⁻¹ u v`, and powers with exponents in `ℤ`, `ℤ₂` or `ℤ̂`. -/
inductive PWord (Gen : Type*) where
  /-- The empty word. -/
  | one : PWord Gen
  /-- A generator letter. -/
  | gen (g : Gen) : PWord Gen
  /-- An ordered product `u · v`. -/
  | mul (u v : PWord Gen) : PWord Gen
  /-- The inverse `u⁻¹`. -/
  | inv (u : PWord Gen) : PWord Gen
  /-- Right conjugation `u ^ g = g⁻¹ u g`. -/
  | conj (u g : PWord Gen) : PWord Gen
  /-- The commutator `[u, v] = u⁻¹ v⁻¹ u v`. -/
  | comm (u v : PWord Gen) : PWord Gen
  /-- An integer power `u ^ k`. -/
  | zpow (u : PWord Gen) (k : ℤ) : PWord Gen
  /-- A 2-adic power `u ^ z`, evaluated as the profinite power by `z · ω₂`.  When `u` lies in a
  pro-2 subgroup this is the usual `ℤ₂`-power. -/
  | z2pow (u : PWord Gen) (z : ℤ_[2]) : PWord Gen
  /-- A profinite power `u ^ γ`, `γ ∈ ℤ̂`. -/
  | profPow (u : PWord Gen) (γ : Zhat) : PWord Gen
namespace PWord
variable {Gen Gen' : Type*}
/-- `u ^ ω₂`. -/
noncomputable def omega2Pow (u : PWord Gen) : PWord Gen := .profPow u omega2
/-- The product of a list of words, associated to the right and ending in `one`. -/
def prodList : List (PWord Gen) → PWord Gen
  | [] => .one
  | w :: ws => .mul w (prodList ws)
/-- Substitute a word for each letter. -/
def subst (f : Gen → PWord Gen') : PWord Gen → PWord Gen'
  | .one => .one
  | .gen g => f g
  | .mul u v => .mul (subst f u) (subst f v)
  | .inv u => .inv (subst f u)
  | .conj u g => .conj (subst f u) (subst f g)
  | .comm u v => .comm (subst f u) (subst f v)
  | .zpow u k => .zpow (subst f u) k
  | .z2pow u z => .z2pow (subst f u) z
  | .profPow u γ => .profPow (subst f u) γ
end PWord
section Letters
variable {n : ℕ}
/-- The word `σ₂ = σ^{ω₂}`. -/
noncomputable def sigma2W : PWord (Generator n) := (PWord.gen .sigma).omega2Pow
end Letters
end GQ2.Dyadic

/-! ### Conjugation and commutator conventions -/
namespace GQ2.Dyadic
open scoped commutatorElement
variable {G H : Type*} [Group G] [Group H]
/-- Right conjugation `x ^ g = g⁻¹ x g`. -/
def conjR (x g : G) : G := g⁻¹ * x * g
/-- Commutator `[x, y] = x⁻¹ y⁻¹ x y`. -/
def commR (x y : G) : G := x⁻¹ * y⁻¹ * x * y
end GQ2.Dyadic

/-! ### The value of a word in a profinite group -/
namespace GQ2.Dyadic
namespace PWord
section Eval
variable {X : Type*} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
/-- The value of a word in a profinite group `G`, given the values `μ` of the letters.  A
`ℤ̂`-power is `GQ2.zpowHat`, and a `ℤ₂`-power `z2pow u z` is the `ℤ̂`-power by `padicOmega2 z`. -/
noncomputable def eval (μ : X → G) : PWord X → G
  | .one => 1
  | .gen g => μ g
  | .mul u v => eval μ u * eval μ v
  | .inv u => (eval μ u)⁻¹
  | .conj u g => conjR (eval μ u) (eval μ g)
  | .comm u v => commR (eval μ u) (eval μ v)
  | .zpow u k => eval μ u ^ k
  | .z2pow u z => eval μ u ^ᶻ padicOmega2 z
  | .profPow u γ => eval μ u ^ᶻ γ
variable (μ : X → G)
end Eval
end PWord
namespace Marking
variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
/-- The value of a word at a marking. -/
noncomputable def eval (t : Marking n G) (w : PWord (Generator n)) : G := PWord.eval ⇑t w
end Marking
end GQ2.Dyadic

/-! ### Orbit products -/
namespace GQ2.Dyadic.Export
variable {Gen : Type*}
/-- The list `z^{u}, z^{u²}, …, z^{u^m}` of conjugates of `z` by the powers of `u`. -/
def orbitNormFactors (z u : PWord Gen) (m : Nat) : List (PWord Gen) :=
  (List.range m).map fun j => .conj z (.zpow u (j + 1 : ℤ))
end GQ2.Dyadic.Export

/-! ### The group `Γ(n, q, R)` -/
namespace GQ2.Dyadic
open scoped Pointwise
section Relators
variable {n q : ℕ}
/-- The tautological marking of the free profinite group on `σ, τ, x₀, …, x_n`. -/
noncomputable def freeMarking (n : ℕ) : Marking n ((FreeProfiniteGroup (Generator n)) : Type) :=
  ⟨FreeProfiniteGroup.of⟩
/-- The tame relator `τ^σ · (τ^q)⁻¹` in the free profinite group on `σ, τ, x₀, …, x_n`. -/
noncomputable def tameRelatorGen (n q : ℕ) : FreeProfiniteGroup (Generator n) :=
  conjP (FreeProfiniteGroup.of (Generator.tau (n := n)))
      (FreeProfiniteGroup.of (Generator.sigma (n := n)))
    * ((FreeProfiniteGroup.of (Generator.tau (n := n))) ^ q)⁻¹
/-- The two relators of `Γ(n, q, R)`: the tame relator at `q` and the value of the word `R`. -/
noncomputable def gammaRelators (n q : ℕ) (R : PWord (Generator n)) :
    Set (FreeProfiniteGroup (Generator n)) :=
  {tameRelatorGen n q, (freeMarking n).eval R}
/-- The wild generators `x₀, …, x_n` in the free profinite group. -/
noncomputable def wildFree (n : ℕ) : Set (FreeProfiniteGroup (Generator n)) :=
  Set.range fun i : Fin (n + 1) => FreeProfiniteGroup.of (Generator.wild i)
end Relators
section Admissible
variable {n q : ℕ} {R : PWord (Generator n)}
/-- An open normal subgroup `U` of the free profinite group `F` on `σ, τ, x₀, …, x_n` is admissible
for `(n, q, R)` if it contains both relators and the image in `F ⧸ U` of the normal closure of the
wild generators is a 2-group. -/
def IsAdmissibleU (n q : ℕ) (R : PWord (Generator n))
    (U : OpenNormalSubgroup (FreeProfiniteGroup (Generator n))) : Prop :=
  (∀ r ∈ gammaRelators n q R, r ∈ U.toSubgroup) ∧
    IsPGroup 2 ((Subgroup.normalClosure (wildFree n)).map (QuotientGroup.mk' U.toSubgroup))
/-- `N(n, q, R)`: the intersection of all open normal subgroups admissible for `(n, q, R)`. -/
noncomputable def NR (n q : ℕ) (R : PWord (Generator n)) :
    Subgroup (FreeProfiniteGroup (Generator n)) :=
  ⨅ U : {U : OpenNormalSubgroup (FreeProfiniteGroup (Generator n)) // IsAdmissibleU n q R U},
    U.1.toSubgroup
instance NR_normal (n q : ℕ) (R : PWord (Generator n)) : (NR n q R).Normal :=
  Subgroup.normal_iInf_normal fun U => U.1.isNormal'
theorem NR_isClosed (n q : ℕ) (R : PWord (Generator n)) :
    IsClosed ((NR n q R) : Set (FreeProfiniteGroup (Generator n))) := by
  unfold NR
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun U => U.1.toOpenSubgroup.isClosed
end Admissible
section GammaRDef
variable {n q : ℕ} {R : PWord (Generator n)}
/-- `Γ(n, q, R) = ⟨σ, τ, x₀, …, x_n ∣ τ^σ = τ^q, R = 1, ⟪x₀, …, x_n⟫ pro-2⟩`: the quotient
`F ⧸ N(n, q, R)` of the free profinite group, the largest quotient all of whose finite quotients
are admissible.  The pro-2 condition on the wild generators is part of the definition. -/
noncomputable def GammaR (n q : ℕ) (R : PWord (Generator n)) : ProfiniteGrp :=
  haveI : IsClosed ((NR n q R) : Set (FreeProfiniteGroup (Generator n))) := NR_isClosed n q R
  profiniteQuotient (NR n q R)
end GammaRDef
end GQ2.Dyadic

/-! ### Finite extensions of `ℚ₂`: the ramification hypothesis and `G_K` -/
open scoped Classical
namespace GQ2
/-- `k(δ)` and `k` have the same norm value group: every nonzero `z = x + y·δ` with `x, y ∈ k` has
the norm of some nonzero element of `k`.  For `δ` quadratic over `k` this says that `k(δ)/k` has
ramification index `1`, that is, is unramified; it holds trivially when `δ ∈ k`.

The theorem below takes the negation at `δ = √-1` as the hypothesis that `K(√-1)/K` is ramified.
The equivalence with a ramification notion of Mathlib is not proved in this project. -/
def HasEqualNormValueGroups
    (k : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2]))
    (δa : AlgebraicClosure ℚ_[2]) : Prop :=
  ∀ z : AlgebraicClosure ℚ_[2], z ≠ 0 →
    (∃ x y : ↥k, z = (x : AlgebraicClosure ℚ_[2]) + (y : AlgebraicClosure ℚ_[2]) * δa) →
    ∃ w : ↥k, w ≠ 0 ∧ ‖z‖ = ‖(w : AlgebraicClosure ℚ_[2])‖
end GQ2
namespace GQ2.Dyadic
noncomputable section
section Vocabulary
variable (K : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2]))
/-- `Gal(ℚ̄₂/K)` as a subgroup of `Gal(ℚ̄₂/ℚ₂)`. -/
abbrev GalKsub : Subgroup AbsGalQ2 := K.fixingSubgroup
/-- `G_K = Gal(ℚ̄₂/K)`, the absolute Galois group of `K`. -/
abbrev GalK : Type := ↥(GalKsub K)
end Vocabulary
end
end GQ2.Dyadic

/-! ### Core letters and handles in even degree `n = 2 + 2h` -/
namespace GQ2.Dyadic.Words
/-- The core wild letters `x₀, x₁, x₂`. -/
def coreLetter (h : ℕ) (i : Fin 3) : Generator (2 + 2 * h) :=
  .wild ⟨(i : ℕ), by have := i.isLt; linarith⟩
/-- The first letter `x_{3+2j}` of the `j`-th handle pair. -/
def handleU {h : ℕ} (j : Fin h) : Generator (2 + 2 * h) :=
  .wild ⟨3 + 2 * (j : ℕ), by have := j.isLt; linarith⟩
/-- The second letter `x_{4+2j}` of the `j`-th handle pair. -/
def handleV {h : ℕ} (j : Fin h) : Generator (2 + 2 * h) :=
  .wild ⟨4 + 2 * (j : ℕ), by have := j.isLt; linarith⟩
/-- The handle block `H_h = ∏_{j<h} [x_{3+2j}, x_{4+2j}]`. -/
def handlesW (h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList ((List.finRange h).map fun j => .comm (.gen (handleU j)) (.gen (handleV j)))
/-- The handle block as a list of factors: empty for `h = 0`, and `[H_h]` otherwise. -/
noncomputable def handleTailW : (h : ℕ) → List (PWord (Generator (2 + 2 * h)))
  | 0 => []
  | h + 1 => [handlesW (h + 1)]
end GQ2.Dyadic.Words

/-! ### The compact `N` family -/
namespace GQ2.Dyadic.Words
/-- The compact `N` word in degree `n = 2 + 2h`:

```
R = x₀^{2+2^α} · [x₀, x₁] · (x₂^σ)⁻¹ · (x₂τ)^{ω₂} · H_h
```

The conjugator is `σ`, not `σ₂`. -/
noncomputable def nCompactW (α h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    [.zpow (.gen (coreLetter h 0)) (2 + 2 ^ α),
     .comm (.gen (coreLetter h 0)) (.gen (coreLetter h 1)),
     .inv (.conj (.gen (coreLetter h 2)) (.gen .sigma)),
     PWord.omega2Pow (PWord.prodList [.gen (coreLetter h 2), .gen .tau]),
     handlesW h]
end GQ2.Dyadic.Words

/-! ### The odd-degree family, `n = 2h + 1` -/
namespace GQ2.Dyadic.Words.LSq
variable {h : ℕ}
/-- The core wild letters `x₀, x₁`. -/
def coreLetter (h : ℕ) (i : Fin 2) : Generator (2 * h + 1) :=
  .wild ⟨(i : ℕ), by have := i.isLt; linarith⟩
/-- The first letter `x_{2+2j}` of the `j`-th handle pair. -/
def handleU {h : ℕ} (j : Fin h) : Generator (2 * h + 1) :=
  .wild ⟨2 + 2 * (j : ℕ), by have := j.isLt; linarith⟩
/-- The second letter `x_{3+2j}` of the `j`-th handle pair. -/
def handleV {h : ℕ} (j : Fin h) : Generator (2 * h + 1) :=
  .wild ⟨3 + 2 * (j : ℕ), by have := j.isLt; linarith⟩
/-- The handle block `H_h = ∏_{j<h} [x_{2+2j}, x_{3+2j}]`. -/
def handlesW (h : ℕ) : PWord (Generator (2 * h + 1)) :=
  PWord.prodList ((List.finRange h).map fun j => .comm (.gen (handleU j)) (.gen (handleV j)))
/-- The four core factors `(x₀^σ)⁻¹`, `(x₀⁻³τ)^{ω₂}`, `x₁²`, `[x₁, x₁^{σ₂}]`. -/
noncomputable def lSqCore (h : ℕ) : List (PWord (Generator (2 * h + 1))) :=
  [.inv (.conj (.gen (coreLetter h 0)) (.gen .sigma)),
   PWord.omega2Pow (PWord.prodList [.zpow (.gen (coreLetter h 0)) (-3), .gen .tau]),
   .zpow (.gen (coreLetter h 1)) 2,
   .comm (.gen (coreLetter h 1)) (.conj (.gen (coreLetter h 1)) sigma2W)]
/-- The handle block as a list of factors: empty for `h = 0`, and `[H_h]` otherwise. -/
def handleTail : (h : ℕ) → List (PWord (Generator (2 * h + 1)))
  | 0 => []
  | k + 1 => [handlesW (k + 1)]
/-- The odd-degree word, in degree `n = 2h + 1`:

```
R = (x₀^σ)⁻¹ · (x₀⁻³τ)^{ω₂} · x₁² · [x₁, x₁^{σ₂}] · H_h
```

The conjugator inside the commutator is `σ₂ = σ^{ω₂}`, not `σ`.  For `h = 0` this is the wild
relator `(x₀^σ)⁻¹ a x₁² c` of the presentation `Γ_R` of `G_{ℚ₂}`. -/
noncomputable def lSqW (h : ℕ) : PWord (Generator (2 * h + 1)) :=
  PWord.prodList (lSqCore h ++ handleTail h)
end GQ2.Dyadic.Words.LSq

/-! ### The procyclic `N` family -/
namespace GQ2.Dyadic.Words
namespace Npc
/-- `δ₀ = (x₀τ)^{ω₂} · x₀⁻¹`. -/
noncomputable def deltaZeroW (h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    [PWord.omega2Pow (PWord.prodList [.gen (coreLetter h 0), .gen .tau]),
     .inv (.gen (coreLetter h 0))]
/-- The conjugator `A = σ^{η̂}`. -/
noncomputable def aW (h : ℕ) (e : EtaData) : PWord (Generator (2 + 2 * h)) :=
  .profPow (.gen .sigma) e.toZhat
/-- The conjugator `B = σ^{2^r}`. -/
def bW (h r : ℕ) : PWord (Generator (2 + 2 * h)) :=
  .zpow (.gen .sigma) (2 ^ r)
/-- `D = δ₀^A · (δ₀ · δ₀^A)^{B⁻¹}`. -/
noncomputable def dBlockW (h r : ℕ) (e : EtaData) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    [.conj (deltaZeroW h) (aW h e),
     .conj (PWord.prodList [deltaZeroW h, .conj (deltaZeroW h) (aW h e)]) (.inv (bW h r))]
/-- `E = [D, x₁]`. -/
noncomputable def eBlockW (h r : ℕ) (e : EtaData) : PWord (Generator (2 + 2 * h)) :=
  .comm (dBlockW h r e) (.gen (coreLetter h 1))
/-- The procyclic `N` word in degree `n = 2 + 2h`:

```
R = x₀^{2+2^α} · [x₀, A] · (x₂^g)⁻¹ · (x₂τ)^{ω₂} · E · H_h
```

with `A = σ^{η̂}`, `g = x₁ σ^{2^r}` and `E = [D, x₁]`. -/
noncomputable def npcW (α r h : ℕ) (e : EtaData) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    [.zpow (.gen (coreLetter h 0)) (2 + 2 ^ α),
     .comm (.gen (coreLetter h 0)) (aW h e),
     .inv (.conj (.gen (coreLetter h 2)) (PWord.prodList [.gen (coreLetter h 1), bW h r])),
     PWord.omega2Pow (PWord.prodList [.gen (coreLetter h 2), .gen .tau]),
     eBlockW h r e,
     handlesW h]
end Npc
end GQ2.Dyadic.Words

/-! ### The compact `M` family -/
namespace GQ2.Dyadic.Words.MCompact
/-- `m = 2^{α−1}`. -/
def mOf (α : ℕ) : ℕ := 2 ^ (α - 1)
/-- `δ_i = (x_iτ)^{ω₂} · x_i⁻¹`, for a core letter `x_i`. -/
noncomputable def deltaC (h : ℕ) (i : Fin 3) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [PWord.omega2Pow (PWord.prodList [.gen (coreLetter h i), .gen .tau]),
    .inv (.gen (coreLetter h i))]
/-- `A₀ = x₀⁻¹ · σ₂^{−m}`. -/
noncomputable def a0W (α h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [.inv (.gen (coreLetter h 0)), .zpow sigma2W (-(mOf α : ℤ))]
/-- `J₂ = (x₂^σ)⁻¹ · (x₂τ)^{ω₂}`. -/
noncomputable def j2W (h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [.inv (.conj (.gen (coreLetter h 2)) (.gen .sigma)),
    PWord.omega2Pow (PWord.prodList [.gen (coreLetter h 2), .gen .tau])]
/-- `E_m = δ₁^{σ₂^{2m}} · δ₁^{σ₂^{m}} · δ₀^{σ₂^{m}} · δ₀`. -/
noncomputable def eRevW (α h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    [.conj (deltaC h 1) (.zpow sigma2W (2 * (mOf α : ℤ))),
     .conj (deltaC h 1) (.zpow sigma2W (mOf α : ℤ)),
     .conj (deltaC h 0) (.zpow sigma2W (mOf α : ℤ)),
     deltaC h 0]
/-- The five non-handle factors `A₀²`, `[A₀, x₁]`, `σ₂^{2m}`, `J₂`, `E_m` of the compact `M` word.
-/
noncomputable def mFactors (α h : ℕ) : List (PWord (Generator (2 + 2 * h))) :=
  [.zpow (a0W α h) 2,
   .comm (a0W α h) (.gen (coreLetter h 1)),
   .zpow sigma2W (2 * (mOf α : ℤ)),
   j2W h,
   eRevW α h]
/-- The compact `M` word in degree `n = 2 + 2h`, with `m = 2^{α−1}`:

```
R = A₀² · [A₀, x₁] · σ₂^{2m} · J₂ · E_m · H_h
```

The handle block is omitted when `h = 0`. -/
noncomputable def mCompactW (α h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList (mFactors α h ++ handleTailW h)
end GQ2.Dyadic.Words.MCompact

/-! ### The procyclic `M` family: letters and blocks -/
namespace GQ2.Dyadic.Words.Mpc
section Word
variable (h : ℕ)
/-- `u_i = (x_iτ)^{ω₂}`, for a core letter `x_i`. -/
noncomputable def uW (i : Fin 3) : PWord (Generator (2 + 2 * h)) :=
  PWord.omega2Pow (PWord.prodList [.gen (coreLetter h i), .gen .tau])
/-- `δ_i = u_i · x_i⁻¹`. -/
noncomputable def dW (i : Fin 3) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [uW h i, .inv (.gen (coreLetter h i))]
/-- `σ₂^k`, written as the bare `σ₂` when `k = 1`. -/
noncomputable def sig2PowW : ℕ → PWord (Generator (2 + 2 * h))
  | 1 => sigma2W
  | k => .zpow sigma2W (k : ℤ)
/-- `C₀ = x₂ · σ₂^s`. -/
noncomputable def c0W (s : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [.gen (coreLetter h 2), .zpow sigma2W (s : ℤ)]
/-- `A = x₀⁻¹ · C₀⁻ᵐ`. -/
noncomputable def aW (s m : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [.inv (.gen (coreLetter h 0)), .zpow (c0W h s) (-(m : ℤ))]
/-- `B = x₁ · σ₂^p`, written as the bare `x₁` when `p = 0`. -/
noncomputable def bW : ℕ → PWord (Generator (2 + 2 * h))
  | 0 => .gen (coreLetter h 1)
  | p => PWord.prodList [.gen (coreLetter h 1), sig2PowW h p]
/-- `E₀₁ = (δ₁^{σ₂^b} · δ₁ · δ₀)^{σ₂^a} · δ₀`. -/
noncomputable def e01W (a b : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    [.conj (PWord.prodList [.conj (dW h 1) (.zpow sigma2W (b : ℤ)), dW h 1, dW h 0])
      (.zpow sigma2W (a : ℤ)),
     dW h 0]
/-- `z = δ₂ · δ₂^{σ₂^p}`, written as `δ₂²` when `p = 0`. -/
noncomputable def zW : ℕ → PWord (Generator (2 + 2 * h))
  | 0 => .zpow (dW h 2) ((2 : ℕ) : ℤ)
  | p => PWord.prodList [dW h 2, .conj (dW h 2) (sig2PowW h p)]
/-- `E₂ = δ₂^U · (z^U · z^{U²} ⋯ z^{U^m})^{σ₂^{sm}}`, with `U = σ₂^s`. -/
noncomputable def e2W (s m p : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    [.conj (dW h 2) (.zpow sigma2W (s : ℤ)),
     .conj (PWord.prodList (Export.orbitNormFactors (zW h p) (.zpow sigma2W (s : ℤ)) m))
       (.zpow sigma2W ((s * m : ℕ) : ℤ))]
/-- `Ĉ₀ = σ₂^s`: the letter `C₀` with `x₂` removed. -/
noncomputable def c0HatW (s : ℕ) : PWord (Generator (2 + 2 * h)) :=
  .zpow sigma2W (s : ℤ)
/-- `Â = δ₀⁻¹ · Ĉ₀⁻ᵐ`: the letter `A` with `δ₀` in place of `x₀`. -/
noncomputable def aHatW (s m : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [.inv (dW h 0), .zpow (c0HatW h s) (-(m : ℤ))]
/-- `B̂ = δ₁ · σ₂^p`, written as the bare `δ₁` when `p = 0`: the letter `B` with `δ₁` in place of
`x₁`. -/
noncomputable def bHatW : ℕ → PWord (Generator (2 + 2 * h))
  | 0 => dW h 1
  | p => PWord.prodList [dW h 1, sig2PowW h p]
end Word
end GQ2.Dyadic.Words.Mpc

/-! ### The procyclic `M` family: the word -/
namespace GQ2.Dyadic
open GQ2
namespace Words.Mpc
/-- The first six factors of the procyclic `M` word, for a given letter `D`: `A²`, `[A, B]`,
`C₀^{2^α}`, `[C₀, D]`, `E₀₁`, `E₂`, where `s = 2^r`, `m = 2^{α-1}`, `a = p + sm` and `b = sm`. -/
noncomputable def linFactorsAt (alpha r p h : ℕ) (D : PWord (Generator (2 + 2 * h))) :
    List (PWord (Generator (2 + 2 * h))) :=
  [.zpow (aW h (s r) (m alpha)) ((2 : ℕ) : ℤ),
   .comm (aW h (s r) (m alpha)) (bW h p),
   .zpow (c0W h (s r)) ((2 ^ alpha : ℕ) : ℤ),
   .comm (c0W h (s r)) D,
   e01W h (p + s r * m alpha) (s r * m alpha),
   e2W h (s r) (m alpha) p]
/-- The next five factors: `Â²`, `[Â, B̂]`, `Ĉ₀^{2^α}`, `[Ĉ₀, D]`, `E₀₁`. -/
noncomputable def hatFactorsAt (alpha r p h : ℕ) (D : PWord (Generator (2 + 2 * h))) :
    List (PWord (Generator (2 + 2 * h))) :=
  [.zpow (aHatW h (s r) (m alpha)) ((2 : ℕ) : ℤ),
   .comm (aHatW h (s r) (m alpha)) (bHatW h p),
   .zpow (c0HatW h (s r)) ((2 ^ alpha : ℕ) : ℤ),
   .comm (c0HatW h (s r)) D,
   e01W h (p + s r * m alpha) (s r * m alpha)]
/-- The procyclic `M` word in degree `n = 2 + 2h`, for a given letter `D`: the eleven factors of
`linFactorsAt` and `hatFactorsAt`, then `δ₀²` and `[δ₀, δ₁]`, then the handle block `H_h` when
`h ≥ 1`. -/
noncomputable def mpcWAt (alpha r p h : ℕ) (D : PWord (Generator (2 + 2 * h))) :
    PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    (linFactorsAt alpha r p h D ++ hatFactorsAt alpha r p h D ++
      [.zpow (dW h 0) ((2 : ℕ) : ℤ), .comm (dW h 0) (dW h 1)] ++ handleTailW h)
/-- The procyclic `M` word at a unit `η ∈ ℤ₂ˣ`: `mpcWAt` with `D = σ^{η̂}`. -/
noncomputable def mpcWUnit (alpha r p : ℕ) (eta : ℤ_[2]ˣ) (h : ℕ) :
  PWord (Generator (2 + 2 * h)) :=
  mpcWAt alpha r p h (.profPow (.gen .sigma) (etaHatZ (eta : ℤ_[2])))
end Words.Mpc
end GQ2.Dyadic

/-! ### Splicing the tame part of a word -/
namespace GQ2.Dyadic
noncomputable section
open GQ2
/-- The substitution `σ ↦ σ`, `τ ↦ 1`, `x_i ↦ (x_iτ)^{ω₂} · (τ^{ω₂})⁻¹`. -/
def tameShadowSubst {n : ℕ} : Generator n → PWord (Generator n)
  | .sigma => .gen .sigma
  | .tau => .one
  | .wild i => .mul (.profPow (.mul (.gen (.wild i)) (.gen .tau)) omega2)
      (.inv (.profPow (.gen .tau) omega2))
/-- The tame shadow `R♭` of a word `R`: apply `tameShadowSubst` to every letter. -/
def tameShadow {n : ℕ} (w : PWord (Generator n)) : PWord (Generator n) :=
  PWord.subst tameShadowSubst w
/-- `tameSplice R H = R♭ · H · (H♭)⁻¹`. -/
def tameSplice {n : ℕ} (R H : PWord (Generator n)) : PWord (Generator n) :=
  .mul (.mul (tameShadow R) H) (.inv (tameShadow H))
end
end GQ2.Dyadic

/-! ### The residue cardinality and the word families -/
namespace GQ2.Dyadic
open GQ2 GQ2.Dyadic.Words
local notation "ℚ̄₂" => AlgebraicClosure ℚ_[2]
/-- The cardinality of the residue field of `K`: the number of classes of `{x ∈ K | ‖x‖ ≤ 1}`
modulo `‖x - y‖ < 1`. -/
noncomputable def residueCard (K : IntermediateField ℚ_[2] ℚ̄₂) : ℕ :=
  Nat.card (Quot fun x y : {x : K // ‖(x : ℚ̄₂)‖ ≤ 1} => ‖((x : K) : ℚ̄₂) - ((y : K) : ℚ̄₂)‖ < 1)
/-- The substitution `x_i ↦ x_i · σ^{k_i · ω₂}` fixing `σ` and `τ`, for 2-adic exponents `k_i`. -/
noncomputable def wildShear {n : ℕ} (k : Fin (n + 1) → ℤ_[2]) : Generator n → PWord (Generator n)
  | .sigma => .gen .sigma
  | .tau => .gen .tau
  | .wild i => .mul (.gen (.wild i)) (.profPow (.gen .sigma) (padicOmega2 (k i)))
/-- Exchange `σ` with the first letter, and `x₂` with the second letter, of the `j`-th handle pair.
-/
def handlePairSwap {h : ℕ} (j : Fin h) (g : Generator (2 + 2 * h)) : Generator (2 + 2 * h) :=
  Equiv.swap .sigma (handleU j) (Equiv.swap (coreLetter h 2) (handleV j) g)
/-- `spliceW R H c = tameSplice (R · τ^{-c}) H`. -/
noncomputable def spliceW {n : ℕ} (R H : PWord (Generator n)) (c : Zhat) : PWord (Generator n) :=
  tameSplice (.mul R (.inv (.profPow (.gen .tau) c))) H
/-- The six families of words.  The theorem below says that `G_K` is presented by a word in one of
them; it does not say which family, nor relate the parameters to invariants of `K`. -/
inductive IsBranchWord : (n : ℕ) → PWord (Generator n) → Prop
  /-- The odd-degree family. -/
  | L (h : ℕ) : IsBranchWord (2 * h + 1) (LSq.lSqW h)
  /-- The compact `N` family. -/
  | N0 (α h : ℕ) : IsBranchWord (2 + 2 * h) (nCompactW α h)
  /-- The procyclic `N` family. -/
  | Npc (α r h : ℕ) (e : EtaData) : IsBranchWord (2 + 2 * h) (Npc.npcW α r h e)
  /-- The compact `M` family. -/
  | M0 (α h : ℕ) : IsBranchWord (2 + 2 * h) (MCompact.mCompactW α h)
  /-- The compact `M` word with `σ, x₂` exchanged with the `j`-th handle pair and the wild letters
  sheared, spliced with the compact `M` word. -/
  | M0splice (α h : ℕ) (j : Fin h) (k : Fin (2 + 2 * h + 1) → ℤ_[2]) (c : Zhat) :
      IsBranchWord (2 + 2 * h)
        (spliceW (PWord.subst (wildShear k)
          (PWord.subst (fun g => .gen (handlePairSwap j g)) (MCompact.mCompactW α h)))
          (MCompact.mCompactW α h) c)
  /-- The procyclic `M` word with the wild letters sheared, spliced with the compact `M` word. -/
  | Mpc (α r : ℕ) (ε : Bool) (η : ℤ_[2]ˣ) (h : ℕ) (k : Fin (2 + 2 * h + 1) → ℤ_[2]) (c : Zhat) :
      IsBranchWord (2 + 2 * h)
        (spliceW (PWord.subst (wildShear k) (Mpc.mpcWUnit α r (p ε r) η h))
          (MCompact.mCompactW α h) c)
end GQ2.Dyadic

/-! ### The statement -/
namespace GQ2.Dyadic

open GQ2

local notation "ℚ̄₂" => AlgebraicClosure ℚ_[2]

/-- Let `K` be a finite extension of `ℚ₂` and `δ` a square root of `-1` such that `K(δ)/K` is
ramified.  Then `Gal(ℚ̄₂/K)` is isomorphic, as a topological group, to `Γ(n, q, R)`, where
`n = [K : ℚ₂]`, `q` is the residue cardinality of `K`, and `R` is a word in one of the six families
of `IsBranchWord`. -/
theorem exists_gammaR_equiv_galK (K : IntermediateField ℚ_[2] ℚ̄₂) [FiniteDimensional ℚ_[2] K]
    (δ : ℚ̄₂) (hδ : δ ^ 2 = -1) (hram : ¬ HasEqualNormValueGroups K δ) :
    ∃ R : PWord (Generator (Module.finrank ℚ_[2] K)),
      IsBranchWord (Module.finrank ℚ_[2] K) R ∧
      Nonempty (ContinuousMulEquiv
        (GammaR (Module.finrank ℚ_[2] K) (residueCard K) R) (GalK K)) := sorry

end GQ2.Dyadic
