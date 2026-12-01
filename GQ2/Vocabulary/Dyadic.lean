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
# Vocabulary of the dyadic presentation statement: word syntax, the candidate group
`Γ(n, q, R)`, and the word families.

Every declaration here imports Mathlib only, and this file is the source of the corresponding
Palomar challenge: `scripts/palomar/make_challenge.py` copies its declarations, shortening only
the docstrings.  Lean names auxiliary declarations by their position in a file, so the challenge
and the library agree constant for constant only while the declarations stay the same and in the
same order; do not add unrelated declarations here.
-/

/-! ### from `GQ2.Dyadic.Parameters` -/
namespace GQ2.Dyadic
/-- The generator alphabet of the candidate presentation over a field of degree `n`:
`σ` (Frobenius lift), `τ` (tame generator), and the wild generators `x₀, …, x_n`
(draft eq. 1.1 / plan §1: `Γ_R = ⟨σ, τ, x₀, …, x_n | τ^σ = τ^{q_K}, R = 1, ⋯⟩`).

Draft §10.2: this *semantic* alphabet is preferred to a bare `Fin (n + 3)` because it prevents
coordinate-order mistakes in the Fox complex while retaining the correct cardinality
(`card_generator`).  When a linear index really is wanted (matrix rows/columns), use
`Generator.equivFin`, whose ordering is `σ, τ, x₀, …, x_n`. -/
inductive Generator (n : ℕ)
  /-- The Frobenius-lift generator `σ`. -/
  | sigma
  /-- The tame generator `τ`. -/
  | tau
  /-- The wild generator `x i`, `0 ≤ i ≤ n`. -/
  | wild (i : Fin (n + 1))
  deriving DecidableEq, Fintype, Repr
/-- A **marking** of `Generator n` in `G`: an ordered `(n + 3)`-tuple `(σ, τ, x₀, …, x_n)` of
elements of `G`, packaged as a single function so that word evaluation is literally
"substitute the marking" (draft §10.2, where the layer is a three-field record; bundling the one
function instead makes `Marking.map` and the F2 denotation lemmas uniform in the letter).

`G` carries no algebraic structure here: markings are used for profinite groups, finite groups
and (in the Fox layer) modules alike. -/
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
/-- `m = 2^{α-1}`, the half-power occurring in the `M_α` coordinates
`x₀ = c^{-m} a^{-1}` and in `E_m^{rev}` (draft §2.2, §5.3). -/
def m (α : ℕ) : ℕ := 2 ^ (α - 1)
/-- `s = 2^r`, the unramified level of the marked datum: `A = ν_ur(ker χ) = 2^r ℤ₂`
(draft eq. 2.1), appearing in `C₀ = x₂ σ₂^s` (draft §5.3). -/
def s (r : ℕ) : ℕ := 2 ^ r
/-- The numeric value of the sign parameter `ε`: `λ(-1) = ε · 2^{r-1}` (packet §8).

`ε` is `Bool`-valued because `λ(-1)` has only two possible values: `-1` has order two in
`C = ⟨-1⟩ × ⟨u⟩`, so its image in `ℤ/2^r` is either `0` (`ε = false`, i.e. `-1 ∈ I = ker λ`) or
the unique element of order two, `2^{r-1}` (`ε = true`).  Both occur under the standing
ramified-`i` hypothesis: draft §7.3 computes `ℚ₂(√10)` with `B = x₁` (`ε = false`) while packet
Cor. 8.2 gives `ℚ₂(√-10)` with `ε = 1` (`ε = true`).

Alternative considered: `ε : ZMod 2` or `ε : Fin 2`.  `Bool` was chosen because `ε` is never
added to anything — it only selects between two exponents — and `Bool` gives `decide`-ability
and `Repr` for free. -/
def epsVal (ε : Bool) : ℕ := cond ε 1 0
/-- `p = ε · 2^{r-1}`, the exponent of `σ₂` in `B = x₁ σ₂^p` (draft §5.3).

Only meaningful for `r ≥ 1`, i.e. on the procyclic rows; the truncated `r - 1` makes
`p ε 0 = epsVal ε`, a value no word reads (on the compact rows `BranchData.eps` is `false`, so
`BranchData.pVal` is `0` there anyway). -/
def p (ε : Bool) (r : ℕ) : ℕ := epsVal ε * 2 ^ (r - 1)
end GQ2.Dyadic

/-! ### from `GQ2.Omega2` -/
namespace GQ2
open scoped Classical
/-- The odd part of `n` divides `omega2Exp n` (the "`ω₂ ≡ 0` on the odd part" condition). -/
theorem oddPart_dvd_omega2Exp (n : ℕ) :
    (n / 2 ^ n.factorization 2) ∣ omega2Exp n := by
  unfold omega2Exp
  by_cases haz : n.factorization 2 = 0
  · simp [haz]
  · simp only [haz, if_false]
    rw [Nat.dvd_mod_iff (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))]
    exact dvd_pow_self _ (by positivity)
/-- `omega2Exp n ≡ 1` modulo the 2-part `2 ^ v₂(n)` (the "`ω₂ ≡ 1` on the 2-part" condition),
for `n` with a nontrivial 2-part.  Uses Euler's theorem: the odd part is a unit mod `2^a`, and
`2^(a-1) = φ(2^a)`. -/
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
/-- **Compatibility of the `ω₂` exponents across levels.**  For `N ∣ M` (`M ≠ 0`), the exponents
at levels `M` and `N` agree modulo `N`: `omega2Exp M ≡ omega2Exp N [MOD N]`.  This is the
coherence making the family `(omega2Exp N)_N` a well-defined element `ω₂` of `ℤ̂ = lim ℤ/N`
(see `GQ2.omega2`): both sides are `≡ 1` on the 2-part of `N` and `≡ 0` on its odd part, and CRT
combines the two congruences over the coprime factorisation `N = 2^{v₂ N} · (N / 2^{v₂ N})`. -/
theorem omega2Exp_modEq {N M : ℕ} (hdvd : N ∣ M) (hM : M ≠ 0) :
    omega2Exp M ≡ omega2Exp N [MOD N] := by
  have hN : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hdvd
  -- Congruent modulo the 2-part `2 ^ v₂(N)` (both `≡ 1`).
  have h2 : omega2Exp M ≡ omega2Exp N [MOD 2 ^ N.factorization 2] := by
    by_cases hα : N.factorization 2 = 0
    · rw [hα, pow_zero]; exact Nat.modEq_one
    · have hle : N.factorization 2 ≤ M.factorization 2 :=
        (Nat.factorization_le_iff_dvd hN hM).mpr hdvd 2
      exact ((omega2Exp_modEq_one hM (fun h0 => hα (Nat.le_zero.mp (h0 ▸ hle)))).of_dvd (pow_dvd_pow 2 hle)).trans
        (omega2Exp_modEq_one hN hα).symm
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

/-! ### from `GQ2.Zhat` -/
open CategoryTheory ProfiniteGrp
namespace GQ2
section IntLevel
/-- In the quotient of `Multiplicative ℤ` by any subgroup, the class of the generator `ofAdd 1`
has order exactly the index (`0` if the index is infinite). -/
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
/-- Classes of integers in `ℤ/H` are congruence classes mod the index:
`[a] = [b] ↔ [ℤ : H] ∣ b - a`. -/
lemma mk_ofAdd_eq_mk_ofAdd_iff {H : Subgroup (Multiplicative ℤ)} {a b : ℤ} :
    ((Multiplicative.ofAdd a : Multiplicative ℤ) : Multiplicative ℤ ⧸ H)
      = ((Multiplicative.ofAdd b : Multiplicative ℤ) : Multiplicative ℤ ⧸ H)
      ↔ (H.index : ℤ) ∣ b - a := by
  rw [QuotientGroup.eq, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub, ofAdd_mem_iff_index_dvd]
end IntLevel
open ProfiniteGrp.ProfiniteCompletion in
/-- **`ℤ̂`** — the profinite completion of the integers, i.e. `lim_N ℤ/N` over all finite-index
subgroups.  The paper's profinite exponents (most importantly `ω₂`, cf. `GQ2.omega2`) live here.

Convention: `Zhat` is a completion of the *multiplicative* group `Multiplicative ℤ`, so the group
operation of `Zhat` corresponds to **addition of exponents**: `x ^ᶻ (γ * δ) = x ^ᶻ γ * x ^ᶻ δ`.
Only the group structure is provided (no ring structure yet). -/
def Zhat : ProfiniteGrp :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ))
namespace Zhat
/-- The canonical dense embedding `ℤ → ℤ̂` (written multiplicatively:
`ofInt (a + b) = ofInt a * ofInt b`). -/
def ofInt (n : ℤ) : Zhat :=
  ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (Multiplicative ℤ)) (Multiplicative.ofAdd n)
end Zhat
set_option backward.isDefEq.respectTransparency false in
/-- **The profinite idempotent `ω₂ ∈ ℤ̂`** (paper §1 and App. A/B): the unique element of
`ℤ̂ = lim_N ℤ/N` that is `≡ 1` on the pro-2 part and `≡ 0` on the odd part.  Constructed
componentwise: at a finite-index subgroup `H ≤ ℤ` the component is the integer representative
`omega2Exp [ℤ:H]` (at the Appendix-B modulus `85667662080` this is the paper's serialized value
`40491355905`, cf. `omega2Exp_appendixB_value`); compatibility of the family is exactly
`omega2Exp_modEq`. -/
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
/-- The `ẑ`-power morphism: for `x` in a profinite group `G`, the unique continuous extension of
`n ↦ xⁿ` to a morphism `ℤ̂ ⟶ G`, via the universal property of the profinite completion. -/
noncomputable def zpowHatHom (x : G) : Zhat ⟶ ProfiniteGrp.of G :=
  ProfiniteGrp.ProfiniteCompletion.lift (P := ProfiniteGrp.of G) (GrpCat.ofHom (zpowersHom G x))
/-- `x ^ᶻ γ`: the `γ`-th power of `x : G` for a profinite exponent `γ : ℤ̂` (`G` profinite).
Extends ordinary powers (`zpowHat_ofInt : x ^ᶻ ofInt n = x ^ n`) continuously; the paper's words
`τ^{ω₂}`, `x₀^{ω₂}` are instances (with `γ = GQ2.omega2`). -/
noncomputable def zpowHat (x : G) (γ : Zhat) : G := zpowHatHom x γ
@[inherit_doc] scoped infixr:75 " ^ᶻ " => zpowHat
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H]
end ZpowHat
end GQ2

/-! ### from `GQ2.Dyadic.Word.Syntax` -/
namespace GQ2.Dyadic
section PadicExponent
open PadicInt
/-- The integer representative modulo `N` of the profinite exponent `z · ω₂` for `z : ℤ₂`:
the unique residue that is `≡ z` on the `2`-part of `N` and `≡ 0` on its odd part.

This is `GQ2.omega2Exp` scaled by (a lift of) `z`: `ω₂` is `≡ 1` on the `2`-part and `≡ 0` on the
odd part, so multiplying by an integer congruent to `z` modulo `2^{v₂ N}` produces exactly the
required residue, and only the `2`-part of the lift matters. -/
noncomputable def padicOmega2Exp (z : ℤ_[2]) (N : ℕ) : ℕ :=
  (toZModPow (N.factorization 2) z).val * omega2Exp N
/-- The `2`-adic lift used by `padicOmega2Exp` is coherent across levels. -/
theorem val_toZModPow_modEq {α β : ℕ} (h : α ≤ β) (z : ℤ_[2]) :
    (toZModPow β z).val ≡ (toZModPow α z).val [MOD 2 ^ α] := by
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_val]
  have := congrArg (fun f => (f : ℤ_[2] →+* ZMod (2 ^ α)) z)
    (zmod_cast_comp_toZModPow (p := 2) α β h)
  simpa [ZMod.castHom_apply] using this
/-- **Compatibility of the `z·ω₂` exponents across levels** — the exact analogue of
`GQ2.omega2Exp_modEq`, and what makes `padicOmega2` a well-defined element of `ℤ̂`. -/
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
        (omega2Exp_modEq_one hM (fun h0 => hα (Nat.le_zero.mp (h0 ▸ hle)))).of_dvd (pow_dvd_pow 2 hle)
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
/-- **The canonical splitting `ℤ₂ ↪ ℤ̂`**, `z ↦ z·ω₂`: the element of `ℤ̂` whose `2`-component is
`z` and whose odd-primary components vanish.  Constructed componentwise from `padicOmega2Exp`,
exactly as `GQ2.omega2 = padicOmega2 1` is constructed from `GQ2.omega2Exp`; compatibility of the
family is `padicOmega2Exp_modEq`. -/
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
/-- **`η̂ ∈ ℤ̂`**: the profinite exponent with `2`-component `η` and *all* odd-primary components
equal to `1` (draft §5.2/§5.3; Python `EtaHat`).  Written additively, `η̂ = 1 + (η − 1)·ω₂`:
on the `2`-part `ω₂ ≡ 1` so the value is `η`, on every odd part `ω₂ ≡ 0` so the value is `1`. -/
noncomputable def etaHatZ (η : ℤ_[2]) : Zhat := Zhat.ofInt 1 * padicOmega2 (η - 1)
end PadicExponent
/-- The syntactic data of a Python `EtaHat(num, den)` node: the pair of (intended odd) integers
with `η = num · den⁻¹` read `2`-adically.  Kept as raw integers — oddness is a side condition
of the *use*, exactly as `LabuteType.Valid` is a predicate rather than a constructor argument
(`GQ2/Dyadic/Parameters.lean`). -/
structure EtaData where
  /-- The numerator of `η = num / den`. -/
  num : ℤ
  /-- The denominator of `η = num / den`; odd, hence a `2`-adic unit. -/
  den : ℤ
  deriving DecidableEq, Repr
namespace EtaData
/-- The `2`-adic unit denoted by an `EtaData` pair, `η = num · den⁻¹`. -/
noncomputable def toPadic (e : EtaData) : ℤ_[2] := (e.num : ℤ_[2]) * PadicInt.inv (e.den : ℤ_[2])
/-- The `ℤ̂`-exponent denoted by an `EtaData` pair. -/
noncomputable def toZhat (e : EtaData) : Zhat := etaHatZ e.toPadic
end EtaData
/-- **The reflected word syntax** of plan §3 A1 over an alphabet `Gen`.

`conj u g` is the paper's right conjugation `u^g = g⁻¹ u g` and `comm u v` the paper's commutator
`[u,v] = u⁻¹v⁻¹uv` (campaign §3, `GQ2/Dyadic/Word/Blocks.lean`); they are primitive constructors
rather than sugar because the Fox/Stokes/Hessian evaluators of the `WW` lane read them
structurally.

The three exponent constructors are kept apart on purpose (packet Rem. 2.3): `zpow` for genuine
integers, `z2pow` for `ℤ₂`-exponents, `profPow` for `ℤ̂`-exponents.  There is deliberately **no**
`x^{-g}` constructor — see `PWord.invConj`. -/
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
  /-- A `2`-adic power `u ^ z` (interpreted through `padicOmega2`, i.e. on the `2`-primary
  part; on a pro-`2` element this is the honest `ℤ₂`-power). -/
  | z2pow (u : PWord Gen) (z : ℤ_[2]) : PWord Gen
  /-- A profinite power `u ^ γ`, `γ ∈ ℤ̂`. -/
  | profPow (u : PWord Gen) (γ : Zhat) : PWord Gen
namespace PWord
variable {Gen Gen' : Type*}
/-- `u ^ ω₂`, the Python `Omega2Power` node ("semantically equal to `ZhatPower(word, Omega2())`;
normalization canonicalizes the latter to this node"). -/
noncomputable def omega2Pow (u : PWord Gen) : PWord Gen := .profPow u omega2
/-- The `n`-ary product of the Python `Multiply` node, folded to the right. -/
def prodList : List (PWord Gen) → PWord Gen
  | [] => .one
  | w :: ws => .mul w (prodList ws)
/-- Substitution of generators by words — the Lean form of
`dyadic_search.semantics.specialization.substitute_generators`.  Purely structural; profinite and
`ℤ₂` exponents ride along untouched. -/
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
/-- The letter **`σ₂ = σ^{ω₂}`** (packet Def. 2.1). -/
noncomputable def sigma2W : PWord (Generator n) := (PWord.gen .sigma).omega2Pow
end Letters
end GQ2.Dyadic

/-! ### from `GQ2.Dyadic.Word.Blocks` -/
namespace GQ2.Dyadic
open scoped commutatorElement
variable {G H : Type*} [Group G] [Group H]
/-- Right conjugation `x ^ g = g⁻¹ * x * g` (campaign §3 / paper convention; note this is the
opposite handedness from mathlib's `MulAut.conj`). -/
def conjR (x g : G) : G := g⁻¹ * x * g
/-- Commutator `[x, y] = x⁻¹ * y⁻¹ * x * y` (campaign §3 / paper convention).  Mathlib's
`⁅·,·⁆` is the other convention; see `commR_eq_commutatorElement`. -/
def commR (x y : G) : G := x⁻¹ * y⁻¹ * x * y
end GQ2.Dyadic

/-! ### from `GQ2.Dyadic.Word.Eval` -/
namespace GQ2.Dyadic
namespace PWord
section Eval
variable {X : Type*} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
/-- The **profinite denotation** of a reflected word: `ℤ̂`-exponents are evaluated by
`GQ2.zpowHat`, and a `ℤ₂`-exponent `z` through the canonical splitting `padicOmega2 : ℤ₂ ↪ ℤ̂`
(so `z2pow u z` is the honest `ℤ₂`-power whenever the value of `u` is a pro-`2` element, and its
`2`-primary truncation in general). -/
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
/-- The profinite denotation at a marking. -/
noncomputable def eval (t : Marking n G) (w : PWord (Generator n)) : G := PWord.eval ⇑t w
end Marking
end GQ2.Dyadic

/-! ### from `GQ2.Dyadic.Word.Export` -/
namespace GQ2.Dyadic.Export
variable {Gen : Type*}
/-- `ast.expand_orbit_norm`: the displayed product `z^{U^1} · z^{U^2} ⋯ z^{U^m}`.
`m = 0` gives the empty product. -/
def orbitNormFactors (z u : PWord Gen) (m : Nat) : List (PWord Gen) :=
  (List.range m).map fun j => .conj z (.zpow u (j + 1 : ℤ))
set_option maxRecDepth 8000
end GQ2.Dyadic.Export

/-! ### from `GQ2.Dyadic.AdmissibleR` -/
namespace GQ2.Dyadic
open scoped Pointwise
section Relators
variable {n q : ℕ}
/-- The tautological marking of the free profinite group on the general alphabet. -/
noncomputable def freeMarking (n : ℕ) : Marking n ((FreeProfiniteGroup (Generator n)) : Type) :=
  ⟨FreeProfiniteGroup.of⟩
/-- The tame relator `τ^σ · (τ^q)⁻¹` on the alphabet `{σ, τ, x₀, …, x_n}`. -/
noncomputable def tameRelatorGen (n q : ℕ) : FreeProfiniteGroup (Generator n) :=
  conjP (FreeProfiniteGroup.of (Generator.tau (n := n)))
      (FreeProfiniteGroup.of (Generator.sigma (n := n)))
    * ((FreeProfiniteGroup.of (Generator.tau (n := n))) ^ q)⁻¹
/-- The relator set of `Γ_R`: the tame relation at `q` and the wild word `R`. -/
noncomputable def gammaRelators (n q : ℕ) (R : PWord (Generator n)) :
    Set (FreeProfiniteGroup (Generator n)) :=
  {tameRelatorGen n q, (freeMarking n).eval R}
/-- The wild letters `x₀, …, x_n`, upstairs in the free profinite group.  Their normal closure is
what the pro-`2` clause of the definition constrains. -/
noncomputable def wildFree (n : ℕ) : Set (FreeProfiniteGroup (Generator n)) :=
  Set.range fun i : Fin (n + 1) => FreeProfiniteGroup.of (Generator.wild i)
end Relators
section Admissible
variable {n q : ℕ} {R : PWord (Generator n)}
/-- An open normal subgroup `U ≤ F` is **`R`-admissible** if the canonical finite quotient
`F ⧸ U` satisfies the two relations of `Γ_R` *and* the normal closure of the images of the wild
letters is a `2`-group.  Open normal subgroups are exactly the kernels of continuous homs to
finite discrete groups, so this encodes the class of admissible finite quotients of the packet's
`Γ_R`; `NR_le_ker` is the certificate. -/
def IsAdmissibleU (n q : ℕ) (R : PWord (Generator n))
    (U : OpenNormalSubgroup (FreeProfiniteGroup (Generator n))) : Prop :=
  (∀ r ∈ gammaRelators n q R, r ∈ U.toSubgroup) ∧
    IsPGroup 2 ((Subgroup.normalClosure (wildFree n)).map (QuotientGroup.mk' U.toSubgroup))
/-- **`N_R`**: the intersection of the kernels of all `R`-admissible finite quotients of `F`,
encoded as the intersection of all `R`-admissible open normal subgroups.  The `ℚ₂` precedent is
`GQ2.NA` (`GQ2/GammaA.lean:211`). -/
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
/-- **`Γ_R = ⟨σ, τ, x₀, …, x_n ∣ τ^σ = τ^{q_K}, R = 1, ⟪x₀,…,x_n⟫ pro-2⟩_prof`** (plan §1,
draft eq. 1.1): the marked quotient `F ⧸ N_R` — the largest quotient of the free profinite group
on the alphabet all of whose finite quotients are `R`-admissible.

⚠ The pro-`2` clause is **part of the definition**, exactly as for `Γ_A` (`GQ2/GammaA.lean:226`).
The bare two-relator presentation is `GammaBare` (§6), and it is a *different* group: CB-W's
`Count.not_isProP_two_wildPartBare` shows its wild part is never pro-`2`. -/
noncomputable def GammaR (n q : ℕ) (R : PWord (Generator n)) : ProfiniteGrp :=
  haveI : IsClosed ((NR n q R) : Set (FreeProfiniteGroup (Generator n))) := NR_isClosed n q R
  profiniteQuotient (NR n q R)
end GammaRDef
end GQ2.Dyadic

/-! ### from `GQ2.Dyadic.MarkedRecipBundle` -/
open scoped Classical
namespace GQ2
/-- **Equal norm value groups for `k(δa)/k` — the project's unramifiedness criterion.**  Every
nonzero `z = x + y·δa` (`x, y ∈ k`) has the same norm as some nonzero element of the base `k`,
i.e. `k(δa)` and `k` have equal norm value groups.  For a quadratic extension of complete
discretely valued fields this says `e(k(δa)/k) = 1`, the standard unramifiedness criterion
(Serre, *Local Fields*, Ch. I §4); the definition is named by what it literally asserts because
the equivalence with a bona-fide ramification-theoretic notion is *not* proved here (no Mathlib
ramification theory applies at these types yet — `IsNonarchimedeanLocalField` has no
extension/ramification layer as of 2026-07-24).  This is **not** a Mathlib unramifiedness notion
and is asserted by nothing (it is a `def`, not an axiom); it is the convention the §6 ledger
consumes, named and isolated per adversarial review rec 2 so a human reviewer can see exactly
where the project departs from a directly citable statement.  Named
`IsUnramifiedQuadraticSpectral` before 2026-07-24 (deprecated alias in
`GQ2/Foundations/Interfaces.lean`, next to the negative stress test
`not_hasEqualNormValueGroups_sqrt_two` and the B11b consumer, which are unchanged).

*Located here, rather than with those consumers, since 2026-07-29* (AX3 ticket, memo §7 R7 /
owner answer Q3): the `ki_unramified` clause of `MarkedRecip` below needs the convention, and
`GQ2/Foundations/Interfaces.lean` sits *above* `GQ2/Foundations/Axioms.lean`, which must import
this file at the AX3 census flip.  Moving the `def` breaks that cycle; the name, statement and
namespace are unchanged, so every call site is byte-identical. -/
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
/-- `G_K = Gal(ℚ̄₂/K)` as a subgroup of `AbsGalQ2`.  The type ascription is the R6 instance pin:
it forces the `Field.absoluteGaloisGroup` instance path, the one `chiCyc` and `commClosure` use. -/
abbrev GalKsub : Subgroup AbsGalQ2 := K.fixingSubgroup
/-- `G_K = Gal(ℚ̄₂/K)`, the repo's `K`-side vocabulary (B6/B9/B11a). -/
abbrev GalK : Type := ↥(GalKsub K)
end Vocabulary
section Bot
local notation "ℚ̄₂" => AlgebraicClosure ℚ_[2]
end Bot
end
end GQ2.Dyadic

/-! ### from `GQ2.Dyadic.Words.Alphabet` -/
namespace GQ2.Dyadic.Words
/-- The core wild letters `x₀, x₁, x₂`, present at every handle count. -/
def coreLetter (h : ℕ) (i : Fin 3) : Generator (2 + 2 * h) :=
  .wild ⟨(i : ℕ), by have := i.isLt; linarith⟩
/-- The first letter `x_{3+2j}` of the `j`-th handle pair. -/
def handleU {h : ℕ} (j : Fin h) : Generator (2 + 2 * h) :=
  .wild ⟨3 + 2 * (j : ℕ), by have := j.isLt; linarith⟩
/-- The second letter `x_{4+2j}` of the `j`-th handle pair. -/
def handleV {h : ℕ} (j : Fin h) : Generator (2 + 2 * h) :=
  .wild ⟨4 + 2 * (j : ℕ), by have := j.isLt; linarith⟩
/-- `H_h = ∏_{j<h} [x_{3+2j}, x_{4+2j}]`, the block the certificates write as
`HyperbolicHandles 3 h`. -/
def handlesW (h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList ((List.finRange h).map fun j => .comm (.gen (handleU j)) (.gen (handleV j)))
/-- The handle **tail** of the factor list: empty at `h = 0`, a one-element list otherwise —
the shape the `MCompact` and `Mpc` certificate trees need, which carry no `HyperbolicHandles`
child at all at `h = 0`. -/
noncomputable def handleTailW : (h : ℕ) → List (PWord (Generator (2 + 2 * h)))
  | 0 => []
  | h + 1 => [handlesW (h + 1)]
end GQ2.Dyadic.Words

/-! ### from `GQ2.Dyadic.Words.N0` -/
namespace GQ2.Dyadic.Words
/-- **The frozen compact-`N` branch word** (selection freeze row 2; draft eq. `Ncompact-word`)

```
R_{N,α,0} = x₀^{2+2^α} · [x₀,x₁] · x₂^{-σ} · (x₂τ)^{ω₂} · H_h
```

with `α ≥ 2` (`BranchData.Valid (.N0 α)`) and `h` hyperbolic handles.  The five factors are the
five children of the certificate's `Multiply` node, in order, and `x₂^{-σ}` is
`.inv (.conj …)` — the certificate's association, see the module docstring.

The conjugator is **`σ`**, not `σ₂`: at the marked pro-`2` boundary this is what turns the third
and fourth factors into the single commutator `[σ, x₂]` of MC2's core, and it is what gives
WN0-b its invertible `1 − S⁻¹` unramified block. -/
noncomputable def nCompactW (α h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    [.zpow (.gen (coreLetter h 0)) (2 + 2 ^ α),
     .comm (.gen (coreLetter h 0)) (.gen (coreLetter h 1)),
     .inv (.conj (.gen (coreLetter h 2)) (.gen .sigma)),
     PWord.omega2Pow (PWord.prodList [.gen (coreLetter h 2), .gen .tau]),
     handlesW h]
end GQ2.Dyadic.Words

/-! ### from `GQ2.Dyadic.Words.L` -/
namespace GQ2.Dyadic.Words.LSq
variable {h : ℕ}
/-- The core wild letters `x₀, x₁`, present at every handle count. -/
def coreLetter (h : ℕ) (i : Fin 2) : Generator (2 * h + 1) :=
  .wild ⟨(i : ℕ), by have := i.isLt; linarith⟩
/-- The first letter `x_{2+2j}` of the `j`-th handle pair (`j` counted from `0`; the freeze
displays `[x_{2j}, x_{2j+1}]` with `j` from `1`). -/
def handleU {h : ℕ} (j : Fin h) : Generator (2 * h + 1) :=
  .wild ⟨2 + 2 * (j : ℕ), by have := j.isLt; linarith⟩
/-- The second letter `x_{3+2j}` of the `j`-th handle pair. -/
def handleV {h : ℕ} (j : Fin h) : Generator (2 * h + 1) :=
  .wild ⟨3 + 2 * (j : ℕ), by have := j.isLt; linarith⟩
/-- `H_h = ∏_{j<h} [x_{2+2j}, x_{3+2j}]`, the block the certificate writes as
`HyperbolicHandles 2 h`.

Spelled as a `PWord.prodList` over `List.finRange h`, which is simultaneously what
`Export.handleFactors` expands the node to and how MC2's `handleWord` orders its factors — so both
bridges below are structural rather than a reindexing argument. -/
def handlesW (h : ℕ) : PWord (Generator (2 * h + 1)) :=
  PWord.prodList ((List.finRange h).map fun j => .comm (.gen (handleU j)) (.gen (handleV j)))
/-- The four core factors of `R^{sq}_{L,n}`, in the certificate's order:
`(x₀^σ)⁻¹`, `(x₀⁻³τ)^{ω₂}`, `x₁²`, `[x₁, x₁^{σ₂}]`.

Independent of `h` except through the alphabet — the degree enters only through the handle
tail. -/
noncomputable def lSqCore (h : ℕ) : List (PWord (Generator (2 * h + 1))) :=
  [.inv (.conj (.gen (coreLetter h 0)) (.gen .sigma)),
   PWord.omega2Pow (PWord.prodList [.zpow (.gen (coreLetter h 0)) (-3), .gen .tau]),
   .zpow (.gen (coreLetter h 1)) 2,
   .comm (.gen (coreLetter h 1)) (.conj (.gen (coreLetter h 1)) sigma2W)]
/-- The handle tail as a *list*: **empty** at `h = 0`, a single block otherwise.  The emptiness is
the certificate's, not a simplification — `L-sq-n1-v001` carries no `HyperbolicHandles` node (see
authoring rule 2). -/
def handleTail : (h : ℕ) → List (PWord (Generator (2 * h + 1)))
  | 0 => []
  | k + 1 => [handlesW (k + 1)]
/-- **The frozen odd-degree branch word** (selection freeze row 1; `R_sq(L,n)`, `n = 2h + 1`)

```
R^{sq}_{L,n} = (x₀^σ)⁻¹ (x₀⁻³τ)^{ω₂} x₁² [x₁, x₁^{σ₂}] · ∏_{j=1}^{h} [x_{2j}, x_{2j+1}]
```

The conjugator of the commutator block is **`σ₂ = σ^{ω₂}`**, not `σ`: it is what makes the block
survive into the pro-`2` core as `[x₁, x₁^σ]` while remaining invisible to every `2`-group at the
tame level, and it is the letter the `q_K = 4` pin below discriminates. -/
noncomputable def lSqW (h : ℕ) : PWord (Generator (2 * h + 1)) :=
  PWord.prodList (lSqCore h ++ handleTail h)
end GQ2.Dyadic.Words.LSq

/-! ### from `GQ2.Dyadic.Words.Npc` -/
namespace GQ2.Dyadic.Words
namespace Npc
/-- **The `δ`-letter `δ₀ = (x₀τ)^{ω₂} x₀⁻¹`** in the certificate's spelling.

The tree carries it as `Auxiliary "d0"` wrapping an `Auxiliary "u0"` — display and complexity
bookkeeping which `Export.denote` inlines — so what it denotes to is this two-element `prodList`.
Semantically this is F2's `deltaW 0`; syntactically it is not, because F2 uses binary `.mul`.  See
§4, divergence (D1). -/
noncomputable def deltaZeroW (h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    [PWord.omega2Pow (PWord.prodList [.gen (coreLetter h 0), .gen .tau]),
     .inv (.gen (coreLetter h 0))]
/-- **The conjugator `A = σ^{η̂}`**, the profinite `η̂`-power of `σ`.

`η` is carried as the syntactic `EtaData` pair `⟨num, den⟩` of the certificate's `etahat` spec,
and `EtaData.toZhat ⟨num, den⟩` is *by definition* `etaHatZ (num · den⁻¹)` — which is why the NC
lane's `PWord.etaPow` shape and this one agree on the nose (§4, non-divergence (D5)). -/
noncomputable def aW (h : ℕ) (e : EtaData) : PWord (Generator (2 + 2 * h)) :=
  .profPow (.gen .sigma) e.toZhat
/-- **The conjugator `B = σ^{2^r}`**, a genuine `ℤ`-power.  `r ≥ 1` is the noncompact condition;
nothing below needs it, and `r = 0` would give back a compact-shaped conjugator. -/
def bW (h r : ℕ) : PWord (Generator (2 + 2 * h)) :=
  .zpow (.gen .sigma) (2 ^ r)
/-- **The compressed `D`-block** `D_{r,η} = δ₀^A (δ₀ δ₀^A)^{B⁻¹}` (selection-freeze row 3).

The second conjugator is `.inv (bW h r)` — the certificate's `Inverse ∘ IntegerPower`, i.e.
`(σ^{2^r})⁻¹` and **not** `σ^{−2^r}`.  Both denote the same group element (`zpow_neg`), only one
of them hashes; see §4, divergence (D3). -/
noncomputable def dBlockW (h r : ℕ) (e : EtaData) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    [.conj (deltaZeroW h) (aW h e),
     .conj (PWord.prodList [deltaZeroW h, .conj (deltaZeroW h) (aW h e)]) (.inv (bW h r))]
/-- **The correction block** `E_{r,η} = [D_{r,η}, x₁]`.

This is the entire content of the S3.2 correction.  `E_{r,η}` is invisible at the tame boundary
(§5), invisible at the marked pro-`2` boundary (§6) and invisible at first Fox order, and it is
what makes the second-order cross operator `L_c = A⁻¹ + B + B·A⁻¹` rather than the draft's
`A⁻¹`: the three conjugators `A`, `1`, `B⁻¹` of the expanded `D`-block contribute the three
summands (NC lane, memo §3.2). -/
noncomputable def eBlockW (h r : ℕ) (e : EtaData) : PWord (Generator (2 + 2 * h)) :=
  .comm (dBlockW h r e) (.gen (coreLetter h 1))
/-- **The frozen corrected noncompact-`N` branch word** (selection freeze row 3; draft
eq. `Npc-word`, as corrected by S3.2)

```
R_{N,α,r,η} = x₀^{2+2^α} · [x₀, A] · x₂^{-g} · (x₂τ)^{ω₂} · E_{r,η} · H_h
```

with `α ≥ 2`, `r ≥ 1`, `η ∈ ℤ₂ˣ`, `A = σ^{η̂}`, `g = x₁σ^{2^r}`, and `h` hyperbolic handles.  The
**six** factors are the six children of the certificate's `Multiply` node, in order; the compact
row has five, and the extra one is `E_{r,η}`.

Two conjugator choices distinguish this word from the compact row and both are load-bearing:
the commutator's right argument is `A = σ^{η̂}` rather than `x₁`, and the boundary conjugator is
`g = x₁σ^{2^r}` rather than `σ`.  Together they are what turns the pro-`2` value into MC2's `N`
core *at twisted Labute letters* (§6). -/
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

/-! ### from `GQ2.Dyadic.Words.M0` -/
namespace GQ2.Dyadic.Words.MCompact
/-- The compact-`M` exponent **`m = 2^{α−1}`** (freeze row 4; the certificates carry it as the
parameter `m`, with `two_m = 2m`).  The word uses `σ₂^{−m}` inside `A₀`, `σ₂^{2m}` as its third
factor, and `σ₂^{m}`, `σ₂^{2m}` as the two conjugators of the `𝓔`-block. -/
def mOf (α : ℕ) : ℕ := 2 ^ (α - 1)
/-- The **`δ`-letter `δ_i = (x_iτ)^{ω₂} x_i⁻¹`** in the certificate's spelling: two nested
`Multiply` nodes, hence two `prodList`s with their trailing `PWord.one`s.  `GQ2.Dyadic.deltaW`
is the same letter written with binary `.mul`; `eval_deltaC_eq_deltaW` bridges them. -/
noncomputable def deltaC (h : ℕ) (i : Fin 3) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [PWord.omega2Pow (PWord.prodList [.gen (coreLetter h i), .gen .tau]),
    .inv (.gen (coreLetter h i))]
/-- **`A₀ = x₀⁻¹ σ₂^{−m}`**, the compact-`M` Labute letter `A` (certificate `auxiliary "A0"`).
It is the letter that carries the whole difference from the compact-`N` row: `N` has the bare
`x₀` there, `M` has `x₀` twisted by a negative power of `σ₂`. -/
noncomputable def a0W (α h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [.inv (.gen (coreLetter h 0)), .zpow sigma2W (-(mOf α : ℤ))]
/-- **`J₂ = x₂^{-σ}(x₂τ)^{ω₂}`** (certificate `auxiliary "J2"`), the unramified block — the same
two factors that stand third and fourth in the compact-`N` word, here bracketed together by the
certificate's `auxiliary` node.  The conjugator is `σ`. -/
noncomputable def j2W (h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [.inv (.conj (.gen (coreLetter h 2)) (.gen .sigma)),
    PWord.omega2Pow (PWord.prodList [.gen (coreLetter h 2), .gen .tau])]
/-- **The reversed `𝓔`-correction block**
`E_m^rev = δ₁^{σ₂^{2m}} δ₁^{σ₂^{m}} δ₀^{σ₂^{m}} δ₀` (certificate `auxiliary "Erev"`).

This is the expanded form of S1.9's `𝓔(σ₂^m, σ₂^m; δ₀, δ₁)`; `eval_eRevW_eq_eBlock` proves the
identification at every marking, so the group-level `eBlock` API applies to it.  The **order**
of the four factors is the R4 decision; see the mutant note at the end of this file. -/
noncomputable def eRevW (α h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    [.conj (deltaC h 1) (.zpow sigma2W (2 * (mOf α : ℤ))),
     .conj (deltaC h 1) (.zpow sigma2W (mOf α : ℤ)),
     .conj (deltaC h 0) (.zpow sigma2W (mOf α : ℤ)),
     deltaC h 0]
/-- The five non-handle factors of the compact-`M` word, in the certificate's order. -/
noncomputable def mFactors (α h : ℕ) : List (PWord (Generator (2 + 2 * h))) :=
  [.zpow (a0W α h) 2,
   .comm (a0W α h) (.gen (coreLetter h 1)),
   .zpow sigma2W (2 * (mOf α : ℤ)),
   j2W h,
   eRevW α h]
/-- **The frozen compact-`M` branch word** (selection freeze row 4; draft eq. `Mcompact-word`)

```
R_{M,0} = A₀² [A₀, x₁] σ₂^{2m} · J₂ · E_m^rev · H_h,
A₀ = x₀⁻¹σ₂⁻ᵐ,  J₂ = x₂^{-σ}(x₂τ)^{ω₂},  E_m^rev = 𝓔(σ₂^m, σ₂^m; δ₀, δ₁),  m = 2^{α−1}
```

with `α ≥ 2` (`BranchData.Valid (.M0 α)`) and `h` hyperbolic handles.  The handle block is a
factor only when `h ≥ 1` — the certificate's shape, see deviation 1 in the module docstring. -/
noncomputable def mCompactW (α h : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList (mFactors α h ++ handleTailW h)
end GQ2.Dyadic.Words.MCompact

/-! ### from `GQ2.Dyadic.Words.Mpc` -/
namespace GQ2.Dyadic.Words.Mpc
section Word
variable (h : ℕ)
/-- `u_i = (x_iτ)^{ω₂}` on a core letter, in the certificate's `prodList` spelling. -/
noncomputable def uW (i : Fin 3) : PWord (Generator (2 + 2 * h)) :=
  PWord.omega2Pow (PWord.prodList [.gen (coreLetter h i), .gen .tau])
/-- The δ-letter `δ_i = u_i x_i⁻¹` on a core letter, `prodList`-spelled. -/
noncomputable def dW (i : Fin 3) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [uW h i, .inv (.gen (coreLetter h i))]
/-- `σ₂^k` as displayed: bare `σ₂` at `k = 1`, an integer power otherwise (`k ≥ 2` in every
use; the `k = 0` arm is never reachable from a frozen tree). -/
noncomputable def sig2PowW : ℕ → PWord (Generator (2 + 2 * h))
  | 1 => sigma2W
  | k => .zpow sigma2W (k : ℤ)
/-- `C₀ = x₂σ₂^s` (`s = 2^r ≥ 2`, so the power display is uniform). -/
noncomputable def c0W (s : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [.gen (coreLetter h 2), .zpow sigma2W (s : ℤ)]
/-- `A = x₀⁻¹C₀⁻ᵐ`. -/
noncomputable def aW (s m : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [.inv (.gen (coreLetter h 0)), .zpow (c0W h s) (-(m : ℤ))]
/-- `B = x₁σ₂^p`, collapsing to the bare `x₁` at `p = 0`. -/
noncomputable def bW : ℕ → PWord (Generator (2 + 2 * h))
  | 0 => .gen (coreLetter h 1)
  | p => PWord.prodList [.gen (coreLetter h 1), sig2PowW h p]
/-- `E₀₁^pc = 𝓔(σ₂^a, σ₂^b; δ₀, δ₁) = (δ₁^{σ₂^b}δ₁δ₀)^{σ₂^a}·δ₀` with `a = p + sm`,
`b = sm` — the asymmetric procyclic conjugator pair (the compact row's `E_m^rev` is the
symmetric `𝓔(σ₂^m, σ₂^m; ·)`; the `p`-shift on the outer conjugator is the `ε`-visible part
of this block). -/
noncomputable def e01W (a b : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    [.conj (PWord.prodList [.conj (dW h 1) (.zpow sigma2W (b : ℤ)), dW h 1, dW h 0])
      (.zpow sigma2W (a : ℤ)),
     dW h 0]
/-- The orbit-norm base `z = δ₂δ₂^{σ₂^p}`, displaying as `δ₂²` at `p = 0`. -/
noncomputable def zW : ℕ → PWord (Generator (2 + 2 * h))
  | 0 => .zpow (dW h 2) ((2 : ℕ) : ℤ)
  | p => PWord.prodList [dW h 2, .conj (dW h 2) (sig2PowW h p)]
/-- `E₂^pc = δ₂^U · 𝒩_{U,m}(z)^{U^m}` with `U = σ₂^s`: the orbit-norm node, whose denotation
is the *expanded* product `Export.orbitNormFactors` (hash unaffected — it is of the unexpanded
tree), and whose Lean-facing form rides S1.9's `orbitNorm_eq`.  The outer conjugator `U^m` is
displayed as the single literal power `σ₂^{sm}`. -/
noncomputable def e2W (s m p : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    [.conj (dW h 2) (.zpow sigma2W (s : ℤ)),
     .conj (PWord.prodList (Export.orbitNormFactors (zW h p) (.zpow sigma2W (s : ℤ)) m))
       (.zpow sigma2W ((s * m : ℕ) : ℤ))]
/-- `Ĉ₀ = σ₂^s`: the hat copy of `C₀` — `Sh_M` kills the `x₂` and the display is the bare
power. -/
noncomputable def c0HatW (s : ℕ) : PWord (Generator (2 + 2 * h)) :=
  .zpow sigma2W (s : ℤ)
/-- `Â = δ₀⁻¹Ĉ₀⁻ᵐ`: the hat copy of `A` (`x₀ ↦ δ₀`, δ-letters atomic). -/
noncomputable def aHatW (s m : ℕ) : PWord (Generator (2 + 2 * h)) :=
  PWord.prodList [.inv (dW h 0), .zpow (c0HatW h s) (-(m : ℤ))]
/-- `B̂ = δ₁σ₂^p`: the hat copy of `B`, collapsing to the bare `δ₁` at `p = 0`. -/
noncomputable def bHatW : ℕ → PWord (Generator (2 + 2 * h))
  | 0 => dW h 1
  | p => PWord.prodList [dW h 1, sig2PowW h p]
end Word
set_option maxRecDepth 4000
end GQ2.Dyadic.Words.Mpc

/-! ### from `GQ2.Dyadic.SelectedEta` -/
namespace GQ2.Dyadic
open GQ2
namespace Words.Mpc
/-- The linear-copy factor list with the `D` letter supplied semantically. -/
noncomputable def linFactorsAt (alpha r p h : ℕ) (D : PWord (Generator (2 + 2 * h))) :
    List (PWord (Generator (2 + 2 * h))) :=
  [.zpow (aW h (s r) (m alpha)) ((2 : ℕ) : ℤ),
   .comm (aW h (s r) (m alpha)) (bW h p),
   .zpow (c0W h (s r)) ((2 ^ alpha : ℕ) : ℤ),
   .comm (c0W h (s r)) D,
   e01W h (p + s r * m alpha) (s r * m alpha),
   e2W h (s r) (m alpha) p]
/-- The hat-copy factor list with the `D` letter supplied semantically. -/
noncomputable def hatFactorsAt (alpha r p h : ℕ) (D : PWord (Generator (2 + 2 * h))) :
    List (PWord (Generator (2 + 2 * h))) :=
  [.zpow (aHatW h (s r) (m alpha)) ((2 : ℕ) : ℤ),
   .comm (aHatW h (s r) (m alpha)) (bHatW h p),
   .zpow (c0HatW h (s r)) ((2 ^ alpha : ℕ) : ℤ),
   .comm (c0HatW h (s r)) D,
   e01W h (p + s r * m alpha) (s r * m alpha)]
/-- The selected `Mpc` word with an arbitrary semantic `D` letter. -/
noncomputable def mpcWAt (alpha r p h : ℕ) (D : PWord (Generator (2 + 2 * h))) :
    PWord (Generator (2 + 2 * h)) :=
  PWord.prodList
    (linFactorsAt alpha r p h D ++ hatFactorsAt alpha r p h D ++
      [.zpow (dW h 0) ((2 : ℕ) : ℤ), .comm (dW h 0) (dW h 1)] ++ handleTailW h)
/-- The semantic selected `Mpc` word attached directly to an arbitrary field unit. -/
noncomputable def mpcWUnit (alpha r p : ℕ) (eta : ℤ_[2]ˣ) (h : ℕ) :
  PWord (Generator (2 + 2 * h)) :=
  mpcWAt alpha r p h (.profPow (.gen .sigma) (etaHatZ (eta : ℤ_[2])))
end Words.Mpc
end GQ2.Dyadic

/-! ### from `GQ2.Dyadic.TameShadowWord` -/
namespace GQ2.Dyadic
noncomputable section
open GQ2
/-- The tame-averaging shadow kills tau and replaces a wild letter by its
relative two-primary projection against tau. -/
def tameShadowSubst {n : ℕ} : Generator n → PWord (Generator n)
  | .sigma => .gen .sigma
  | .tau => .one
  | .wild i => .mul (.profPow (.mul (.gen (.wild i)) (.gen .tau)) omega2)
      (.inv (.profPow (.gen .tau) omega2))
/-- Apply the tame-averaging shadow to a word. -/
def tameShadow {n : ℕ} (w : PWord (Generator n)) : PWord (Generator n) :=
  PWord.subst tameShadowSubst w
/-- Retain R's pro-two presentation and splice in H's ramified analytic part. -/
def tameSplice {n : ℕ} (R H : PWord (Generator n)) : PWord (Generator n) :=
  .mul (.mul (tameShadow R) H) (.inv (tameShadow H))
end
end GQ2.Dyadic

/-! ### The residue cardinality and the word families -/
namespace GQ2.Dyadic
open GQ2 GQ2.Dyadic.Words
local notation "ℚ̄₂" => AlgebraicClosure ℚ_[2]
/-- The cardinality of the residue field of `K`: the classes of `{x ∈ K | ‖x‖ ≤ 1}` modulo
`‖x - y‖ < 1`. -/
noncomputable def residueCard (K : IntermediateField ℚ_[2] ℚ̄₂) : ℕ :=
  Nat.card (Quot fun x y : {x : K // ‖(x : ℚ̄₂)‖ ≤ 1} => ‖((x : K) : ℚ̄₂) - ((y : K) : ℚ̄₂)‖ < 1)
/-- Shear every wild letter by a `2`-adic power of `σ`: `x_i ↦ x_i · σ^{k_i}`. -/
noncomputable def wildShear {n : ℕ} (k : Fin (n + 1) → ℤ_[2]) : Generator n → PWord (Generator n)
  | .sigma => .gen .sigma
  | .tau => .gen .tau
  | .wild i => .mul (.gen (.wild i)) (.profPow (.gen .sigma) (padicOmega2 (k i)))
/-- Exchange `σ` with the first letter, and `x₂` with the second letter, of the `j`-th handle. -/
def handlePairSwap {h : ℕ} (j : Fin h) (g : Generator (2 + 2 * h)) : Generator (2 + 2 * h) :=
  Equiv.swap .sigma (handleU j) (Equiv.swap (coreLetter h 2) (handleV j) g)
/-- `R · τ^{-c}`, spliced with `H`. -/
noncomputable def spliceW {n : ℕ} (R H : PWord (Generator n)) (c : Zhat) : PWord (Generator n) :=
  tameSplice (.mul R (.inv (.profPow (.gen .tau) c))) H
/-- The word families presenting the dyadic Galois groups. -/
inductive IsBranchWord : (n : ℕ) → PWord (Generator n) → Prop
  /-- Odd degree. -/
  | L (h : ℕ) : IsBranchWord (2 * h + 1) (LSq.lSqW h)
  /-- Compact `N`. -/
  | N0 (α h : ℕ) : IsBranchWord (2 + 2 * h) (nCompactW α h)
  /-- Procyclic `N`. -/
  | Npc (α r h : ℕ) (e : EtaData) : IsBranchWord (2 + 2 * h) (Npc.npcW α r h e)
  /-- Compact `M`. -/
  | M0 (α h : ℕ) : IsBranchWord (2 + 2 * h) (MCompact.mCompactW α h)
  /-- Compact `M`, with a handle pair promoted to the head and the tame part spliced. -/
  | M0splice (α h : ℕ) (j : Fin h) (k : Fin (2 + 2 * h + 1) → ℤ_[2]) (c : Zhat) :
      IsBranchWord (2 + 2 * h)
        (spliceW (PWord.subst (wildShear k)
          (PWord.subst (fun g => .gen (handlePairSwap j g)) (MCompact.mCompactW α h)))
          (MCompact.mCompactW α h) c)
  /-- Procyclic `M`, with the tame part spliced. -/
  | Mpc (α r : ℕ) (ε : Bool) (η : ℤ_[2]ˣ) (h : ℕ) (k : Fin (2 + 2 * h + 1) → ℤ_[2]) (c : Zhat) :
      IsBranchWord (2 + 2 * h)
        (spliceW (PWord.subst (wildShear k) (Mpc.mpcWUnit α r (p ε r) η h))
          (MCompact.mCompactW α h) c)
end GQ2.Dyadic
