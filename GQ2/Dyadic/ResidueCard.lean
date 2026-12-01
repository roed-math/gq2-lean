/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe
-/
module

public import GQ2.UnitFiltration
public import GQ2.Vocabulary.Dyadic

@[expose] public section

/-!
# The residue cardinality of a finite dyadic field

`residueCard K` (`GQ2/Vocabulary/Dyadic.lean`) counts the classes of the closed unit ball of `K`
modulo the open unit ball, with no reference to a uniformizer.  `residueCard_eq_two_pow` identifies
it with `2 ^ f` for any unit
filtration of `K`: the nonzero classes are the cosets of `U⁽⁰⁾/U⁽¹⁾`, of which there are `2 ^ f - 1`.
-/

namespace GQ2.Dyadic

local notation "ℚ̄₂" => AlgebraicClosure ℚ_[2]

variable (K : IntermediateField ℚ_[2] ℚ̄₂)

/-- An element of `K` of norm one, as a norm-one unit. -/
noncomputable def normUnitOf (x : K) (hx : ‖(x : ℚ̄₂)‖ = 1) : normUnits K :=
  ⟨Units.mk0 x (by rintro rfl; simp at hx), hx⟩

theorem coe_normUnitOf (x : K) (hx : ‖(x : ℚ̄₂)‖ = 1) :
    (((normUnitOf K x hx : normUnits K) : (↥K)ˣ) : ↥K) = x := rfl

/-- Two norm-one elements give the same coset of `U⁽¹⁾` exactly when they are congruent modulo
the open unit ball. -/
theorem mk_normUnitOf_eq_iff (FF : DyadicUnitFiltration K) (x y : K)
    (hx : ‖(x : ℚ̄₂)‖ = 1) (hy : ‖(y : ℚ̄₂)‖ = 1) :
    (QuotientGroup.mk (normUnitOf K x hx) :
        normUnits K ⧸ (depthUnits K FF.π 1).subgroupOf (normUnits K)) =
      QuotientGroup.mk (normUnitOf K y hy) ↔ ‖(x : ℚ̄₂) - (y : ℚ̄₂)‖ < 1 := by
  have hx0 : (x : ℚ̄₂) ≠ 0 := by rintro h; rw [h, norm_zero] at hx; exact zero_ne_one hx
  have hval : ((((normUnitOf K x hx)⁻¹ * normUnitOf K y hy : normUnits K) : (↥K)ˣ) : ↥K) =
      (x : K)⁻¹ * y := by
    simp [normUnitOf]
  have hnorm : ‖(((x : K)⁻¹ * y : K) : ℚ̄₂) - 1‖ = ‖(x : ℚ̄₂) - (y : ℚ̄₂)‖ := by
    have : (((x : K)⁻¹ * y : K) : ℚ̄₂) - 1 = (x : ℚ̄₂)⁻¹ * ((y : ℚ̄₂) - (x : ℚ̄₂)) := by
      push_cast
      field_simp
    rw [this, norm_mul, norm_inv, hx, inv_one, one_mul, norm_sub_rev]
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_depthUnits, hval, hnorm, pow_one]
  constructor
  · rintro ⟨-, h⟩
    exact lt_of_le_of_lt h FF.hπ_lt
  · intro h
    refine ⟨?_, ?_⟩
    · push_cast
      rw [norm_mul, norm_inv, hx, hy, inv_one, one_mul]
    · exact FF.hπ_max _ (sub_mem x.2 y.2) h

/-- Congruence modulo the open unit ball preserves having norm one. -/
theorem norm_eq_one_of_norm_sub_lt {x y : ℚ̄₂} (hx : ‖x‖ = 1) (hxy : ‖x - y‖ < 1) : ‖y‖ = 1 := by
  have hy : ‖y‖ ≤ 1 := by
    have : y = x + -(x - y) := by ring
    rw [this]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hx.le ?_)
    rw [norm_neg]
    exact hxy.le
  refine le_antisymm hy ?_
  by_contra hlt
  have hlt' : ‖y‖ < 1 := lt_of_not_ge hlt
  have : ‖x‖ < 1 := by
    have hx' : x = y + (x - y) := by ring
    rw [hx']
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hlt' hxy)
  exact absurd hx this.ne

open Classical in
/-- The residue cardinality is `2 ^ f`, for the residue degree `f` of any unit filtration. -/
theorem residueCard_eq_two_pow (FF : DyadicUnitFiltration K) : residueCard K = 2 ^ FF.f := by
  let Q := normUnits K ⧸ (depthUnits K FF.π 1).subgroupOf (normUnits K)
  let g₀ : {x : K // ‖(x : ℚ̄₂)‖ ≤ 1} → Option Q := fun x =>
    if h : ‖((x : K) : ℚ̄₂)‖ = 1 then some (QuotientGroup.mk (normUnitOf K x h)) else none
  have hg₀ : ∀ x y : {x : K // ‖(x : ℚ̄₂)‖ ≤ 1},
      ‖((x : K) : ℚ̄₂) - ((y : K) : ℚ̄₂)‖ < 1 → g₀ x = g₀ y := by
    intro x y hxy
    by_cases hx : ‖((x : K) : ℚ̄₂)‖ = 1
    · have hy : ‖((y : K) : ℚ̄₂)‖ = 1 := norm_eq_one_of_norm_sub_lt hx hxy
      simp only [g₀, hx, hy, dite_true]
      exact congrArg some ((mk_normUnitOf_eq_iff K FF x y hx hy).mpr hxy)
    · have hy : ¬ ‖((y : K) : ℚ̄₂)‖ = 1 := fun hy =>
        hx (norm_eq_one_of_norm_sub_lt hy (by rwa [norm_sub_rev]))
      simp only [g₀, hx, hy, dite_false]
  have hbij : Function.Bijective (Quot.lift g₀ hg₀) := by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ hxy
      apply Quot.sound
      change g₀ x = g₀ y at hxy
      by_cases hx : ‖((x : K) : ℚ̄₂)‖ = 1
      · by_cases hy : ‖((y : K) : ℚ̄₂)‖ = 1
        · simp only [g₀, hx, hy, dite_true, Option.some.injEq] at hxy
          exact (mk_normUnitOf_eq_iff K FF x y hx hy).mp hxy
        · simp [g₀, hx, hy] at hxy
      · by_cases hy : ‖((y : K) : ℚ̄₂)‖ = 1
        · simp [g₀, hx, hy] at hxy
        · have hx' : ‖((x : K) : ℚ̄₂)‖ < 1 := lt_of_le_of_ne x.2 hx
          have hy' : ‖((y : K) : ℚ̄₂)‖ < 1 := lt_of_le_of_ne y.2 hy
          rw [sub_eq_add_neg]
          refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx' ?_)
          rwa [norm_neg]
    · rintro (_ | q)
      · refine ⟨Quot.mk _ ⟨0, by simp⟩, ?_⟩
        change g₀ _ = none
        simp [g₀]
      · obtain ⟨⟨u, hu⟩, rfl⟩ := QuotientGroup.mk_surjective q
        have hu' : ‖(((u : (↥K)ˣ) : ↥K) : ℚ̄₂)‖ = 1 := hu
        refine ⟨Quot.mk _ ⟨(u : ↥K), hu'.le⟩, ?_⟩
        change g₀ _ = _
        simp only [g₀, hu', dite_true]
        refine congrArg some (congrArg QuotientGroup.mk ?_)
        exact Subtype.ext (Units.ext rfl)
  have hcard : Nat.card Q = 2 ^ FF.f - 1 := FF.card_gr_zero
  have hpos : 0 < 2 ^ FF.f - 1 := by
    have : 2 ^ 1 ≤ 2 ^ FF.f := Nat.pow_le_pow_right (by norm_num) FF.hf_pos
    omega
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hpos.ne')
  rw [residueCard, Nat.card_congr (Equiv.ofBijective _ hbij), Finite.card_option, hcard]
  omega

end GQ2.Dyadic
