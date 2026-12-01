/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using Claude Opus-4.8 and Fable-5
-/
module

public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Separation.Lemmas
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import GQ2.Omega2
public import GQ2.Vocabulary.Dyadic

@[expose] public section

/-!
# `ℤ̂` and `ẑ`-exponentiation: the profinite home of `ω₂`

The paper's presentation `Γ_A` uses words with *profinite* exponents: `τ^{ω₂}`, `x₀^{ω₂}` for the
idempotent `ω₂ ∈ ℤ̂` (`≡ 1` on the pro-2 part, `≡ 0` on the odd part).  This file provides that
machinery on top of Mathlib's `ProfiniteGrp.ProfiniteCompletion`:

* `GQ2.Zhat` — `ℤ̂`, the profinite completion of `ℤ` (as `Multiplicative ℤ`; the group law of
  `Zhat` is *addition of exponents*).
* `GQ2.Zhat.ofInt` — the canonical dense embedding `ℤ → ℤ̂` (`Zhat.denseRange_ofInt`).
* `GQ2.zpowHat` (notation `x ^ᶻ γ`) — for `x` in any profinite group, the continuous extension
  of `n ↦ xⁿ` to exponents `γ : ℤ̂`, via the universal property of the completion.
  Naturality: `map_zpowHat`.
* `GQ2.omega2` — `ω₂ ∈ ℤ̂`, constructed componentwise as the compatible family
  `(omega2Exp N)_N` (compatibility = `GQ2.omega2Exp_modEq`).
* **Headline** (`zpowHat_omega2`, `map_zpowHat_omega2`): through every finite quotient, the
  profinite `ω₂`-power computes the finite `ω₂`-calculus of Appendices A/B:
  `f (x ^ᶻ ω₂) = powOmega2 (f x)`.

Only the *group* structure of `ℤ̂` is provided; the ring structure (e.g. `ω₂ · ω₂ = ω₂`) is out
of scope until something needs it.
-/

open CategoryTheory ProfiniteGrp

namespace GQ2

/-! ## Finite-index subgroups of `ℤ`

Everything about `ℤ̂ = lim ℤ/H` reduces to: classes in `ℤ/H` are integers mod the index of `H`.
The two lemmas here make that precise without classifying the subgroups of `ℤ`: in the quotient,
the generator `1` has order exactly `[ℤ : H]`. -/

section IntLevel


end IntLevel

/-! ## A neighborhood-basis property of profinite completions -/

open ProfiniteGrp.ProfiniteCompletion in
set_option backward.isDefEq.respectTransparency false in
/-- **Congruence neighborhoods are a basis**: if `U ∋ γ` is open in the profinite completion of
`G`, there is a single finite-index level `H₀` such that every element agreeing with `γ` in
`G ⧸ H₀` already lies in `U`.  (Same cofinality argument as `ProfiniteCompletion.denseRange`.) -/
lemma completion_exists_level {G : GrpCat} {γ : completion G} {U : Set (completion G)}
    (hU : IsOpen U) (hγ : γ ∈ U) :
    ∃ H₀ : FiniteIndexNormalSubgroup G, ∀ δ : completion G, δ.1 H₀ = γ.1 H₀ → δ ∈ U := by
  obtain ⟨s, hsO, hsv⟩ := hU
  rw [← hsv, Set.mem_preimage] at hγ
  rcases (isOpen_pi_iff.mp hsO) _ hγ with ⟨J, fJ, hJ1, hJ2⟩
  let M : Subgroup G := iInf fun (j : J) => (j.val : Subgroup G)
  have hM : M.Normal := Subgroup.normal_iInf_normal fun j => inferInstance
  have hMFinite : M.FiniteIndex := Subgroup.finiteIndex_iInf fun j => inferInstance
  let m : FiniteIndexNormalSubgroup G := { toSubgroup := M }
  refine ⟨m, fun δ hδ => ?_⟩
  rw [← hsv]
  refine Set.mem_preimage.mpr (hJ2 fun a haJ => ?_)
  let π : m ⟶ a := (iInf_le (fun (j : J) => (j.val : Subgroup G)) ⟨a, haJ⟩).hom
  have hcomp : δ.1 a = γ.1 a := by rw [← δ.2 π, hδ, γ.2 π]
  exact Set.mem_of_eq_of_mem hcomp (hJ1 a haJ).2

/-! ## `ℤ̂` -/


namespace Zhat


@[simp] lemma ofInt_add (a b : ℤ) : ofInt (a + b) = ofInt a * ofInt b := rfl

@[simp] lemma ofInt_zero : ofInt 0 = 1 := rfl

/-- `ℤ` is dense in `ℤ̂`. -/
lemma denseRange_ofInt : DenseRange ofInt :=
  (ProfiniteGrp.ProfiniteCompletion.denseRange _).mono
    (Multiplicative.ofAdd.surjective.range_comp _).ge

/-- Two continuous maps out of `ℤ̂` agreeing on `ℤ` agree everywhere. -/
lemma funext_ofInt {X : Type*} [TopologicalSpace X] [T2Space X] {f g : Zhat → X}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n : ℤ, f (ofInt n) = g (ofInt n)) : f = g :=
  Continuous.ext_on denseRange_ofInt hf hg (by rintro _ ⟨n, rfl⟩; exact h n)


end Zhat

/-! ## `ω₂` as an element of `ℤ̂` -/


/-! ## `ẑ`-exponentiation -/

section ZpowHat

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]



lemma continuous_zpowHat (x : G) : Continuous (x ^ᶻ ·) :=
  (zpowHatHom x).hom.continuous_toFun

/-- `ẑ`-exponentiation extends ordinary (`ℤ`-)powers. -/
@[simp] lemma zpowHat_ofInt (x : G) (n : ℤ) : x ^ᶻ Zhat.ofInt n = x ^ n := by
  have h := ProfiniteGrp.ProfiniteCompletion.lift_eta
    (P := ProfiniteGrp.of G) (GrpCat.ofHom (zpowersHom G x))
  exact ConcreteCategory.congr_hom h (Multiplicative.ofAdd n)

/-- The exponent group law: `Zhat`-multiplication is addition of exponents. -/
@[simp] lemma zpowHat_mul (x : G) (γ δ : Zhat) : x ^ᶻ (γ * δ) = (x ^ᶻ γ) * (x ^ᶻ δ) :=
  map_mul (zpowHatHom x).hom γ δ

@[simp] lemma zpowHat_one (x : G) : x ^ᶻ (1 : Zhat) = 1 :=
  map_one (zpowHatHom x).hom

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H]

/-- **Naturality of `ẑ`-exponentiation**: continuous homomorphisms of profinite groups commute
with `^ᶻ`.  Both sides are continuous extensions of `n ↦ f x ^ n`, so this is uniqueness of the
lift through the completion (`ProfiniteCompletion.lift_unique`). -/
lemma map_zpowHat (f : ContinuousMonoidHom G H) (x : G) (γ : Zhat) :
    f (x ^ᶻ γ) = (f x) ^ᶻ γ := by
  have key : ProfiniteGrp.ProfiniteCompletion.lift (P := ProfiniteGrp.of G)
        (GrpCat.ofHom (zpowersHom G x)) ≫ ProfiniteGrp.ofHom f
      = ProfiniteGrp.ProfiniteCompletion.lift (P := ProfiniteGrp.of H)
        (GrpCat.ofHom (zpowersHom H (f x))) := by
    apply ProfiniteGrp.ProfiniteCompletion.lift_unique
    rw [Functor.map_comp, ← Category.assoc, ProfiniteGrp.ProfiniteCompletion.lift_eta,
      ProfiniteGrp.ProfiniteCompletion.lift_eta]
    exact GrpCat.ext fun m => show f (zpowersHom G x m) = zpowersHom H (f x) m by simp [map_zpow]
  simpa [ProfiniteGrp.comp_apply, zpowHat, zpowHatHom] using! ConcreteCategory.congr_hom key γ


/-! ## Evaluation of `ω₂` through finite quotients -/

set_option backward.isDefEq.respectTransparency false in
/-- **`ω₂` acts on finite groups as the 2-primary projection**: in a finite (discrete) group,
`x ^ᶻ ω₂ = powOmega2 x = x ^ omega2Exp (orderOf x)`.  This ties the profinite element `omega2`
to the entire finite `ω₂`-calculus of Appendices A/B (`GQ2.powOmega2`, `GQ2.markOmega2`, the
word ledger of `GQ2/Words.lean`). -/
theorem zpowHat_omega2 {P : Type} [Group P] [TopologicalSpace P] [DiscreteTopology P] [Finite P]
    (x : P) : x ^ᶻ omega2 = powOmega2 x := by
  have hU : IsOpen ((x ^ᶻ ·) ⁻¹' {x ^ᶻ omega2}) :=
    (continuous_zpowHat x).isOpen_preimage _ (isOpen_discrete _)
  have hmem : omega2 ∈ (x ^ᶻ ·) ⁻¹' {x ^ᶻ omega2} := rfl
  obtain ⟨H₀, hH₀⟩ := completion_exists_level hU hmem
  have hN₀ : H₀.toSubgroup.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hord : orderOf x ≠ 0 := (orderOf_pos x).ne'
  have hM : Nat.lcm H₀.toSubgroup.index (orderOf x) ≠ 0 := Nat.lcm_ne_zero hN₀ hord
  have hcomp : (Zhat.ofInt (omega2Exp (Nat.lcm H₀.toSubgroup.index (orderOf x)) : ℤ)).1 H₀
      = omega2.1 H₀ := by
    show ((Multiplicative.ofAdd (omega2Exp (Nat.lcm H₀.toSubgroup.index (orderOf x)) : ℤ) :
        Multiplicative ℤ) : Multiplicative ℤ ⧸ H₀.toSubgroup)
      = ((Multiplicative.ofAdd (omega2Exp H₀.toSubgroup.index : ℤ) :
        Multiplicative ℤ) : Multiplicative ℤ ⧸ H₀.toSubgroup)
    rw [mk_ofAdd_eq_mk_ofAdd_iff]
    exact (omega2Exp_modEq (Nat.dvd_lcm_left _ _) hM).dvd
  have hev : x ^ᶻ Zhat.ofInt (omega2Exp (Nat.lcm H₀.toSubgroup.index (orderOf x)) : ℤ)
      = x ^ᶻ omega2 := hH₀ _ hcomp
  rw [zpowHat_ofInt, zpow_natCast, powOmega2_pow_eq x (Nat.dvd_lcm_right _ _) hM] at hev
  exact hev.symm

/-- **Headline lemma of the profinite-exponentiation API**: for any continuous homomorphism `f` from a profinite group to a
finite (discrete) group, `f (x ^ᶻ ω₂) = powOmega2 (f x)` — the profinite `ω₂` and the paper's
finite `ω₂`-calculus compute the same thing through every finite quotient.  In particular the
`Γ_A`-relator words, once written with `^ᶻ omega2`, evaluate in finite markings to exactly the
words of `GQ2/Words.lean`. -/
theorem map_zpowHat_omega2 {P : Type} [Group P] [TopologicalSpace P] [DiscreteTopology P]
    [Finite P] (f : ContinuousMonoidHom G P) (x : G) :
    f (x ^ᶻ omega2) = powOmega2 (f x) := by
  rw [map_zpowHat f x omega2, zpowHat_omega2]

end ZpowHat

end GQ2
