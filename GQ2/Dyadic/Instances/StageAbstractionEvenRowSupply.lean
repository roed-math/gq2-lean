/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using Claude Opus-5
-/
module

public import GQ2.Dyadic.Instances.StageAbstraction
public import GQ2.Dyadic.Instances.EvenNLabWitness

@[expose] public section

/-!
# The image-relative sharp filtration and the even-degree row supply  (W51-EV4A)

Ticket EV-4a of `docs/dyadic/ev4b-stage-abstraction.md` (board section 4; architectural
context in sections 2.1(b) and 3).  The committed odd-degree endpoints
`oddDegreeGalKSq_sharpCharacterFiltrationExact` and
`oddDegreeGalKSq_sharpExactLevelFibreLiftSupply` consume surjectivity of `chiCycKTwo`,
which fails in even degree.  This file replaces the surjectivity input by an
*image-relative* filtration identity, produces the row supply from it, recovers the odd
degree case, and then settles the even-degree question the board left open.

## The identity

For any continuous `chi : G → ℤ₂ˣ` the ambient statement of the sharp seam is

`chi(λ_m(G)) = im chi ⊓ (1 + 2^(m+1) ℤ₂)`   (`ImageRelSharpFiltrationExact`),

whose `≤` half is unconditional (`imageRel_map_le`) and whose `≥` half is the whole
content.  At surjective `chi` it *is* the committed `SharpCharacterFiltrationExact`
(`imageRel_iff_sharpCharacterFiltrationExact_of_surjective`), and it implies the
row-relative supply `RowExactLevelFibreLiftSupply v G chi` for every table whose values lie
in `im chi` (`evenRow_rowSupply_of_imageRel`).  Conversely — and this is what makes the
identity the right seam rather than one sufficient condition among many — the supply at a
single row value in `im chi` *forces* the `≥` half at every level
(`evenRow_imageRel_le_of_rowSupply`, `evenRow_rowSupply_iff`).

## The even-degree finding (headline)

**The `≥` half is false at the committed even-degree images, and with it
`RowExactLevelFibreLiftSupply` itself, for every row table, as soon as `α ≥ 3`.**  The reason
is structural: the lower two-central series does not restrict to subgroups.  Writing
`U = im chi`, the supply needs `U ⊓ (1 + 2^(m+1)ℤ₂) ≤ chi(λ_m(G))`, whereas `chi(λ_m(G))`
is confined to `λ_m(U)`, and for both committed even images

* `imChiN α = ⟨-(1+2^α)⁻¹⟩`  and  `imChiM α = ⟨-1, (1-2^α)⁻¹⟩`

every character value is `≡ ±1 mod 2^α` (`evenSharp_pmOne_of_mem_imChiN/M`), whence
`chi(λ_(m+2)(G)) ≤ 1 + 2^(α+m+1)ℤ₂` (`evenSharp_map_twoCentralSeries_le`): each tower step
gains exactly one digit, so the seam is short by `α - 1`.  At `α = 2` the bound is exactly
the sharp modulus and nothing is lost; from `α = 3` the supply fails at the first level that
uses it, and the failing element is a row unit of the branch itself —

* `M`, every level `m ≥ 2`: `mUnit α ^ 2^(m-2)` (`evenSharp_not_imageRelLe_imChiM`);
* `N`, every level `m ≥ 3`: `((nUnit α)^2) ^ 2^(m-3)` (`evenSharp_not_imageRelLe_imChiN`);

both of exact depth `m + α - 2`, one digit short of the `m + α - 1` the bound imposes.  The
failure is therefore *level-uniform*: EV-3f cannot escape by asking for the supply only at
the levels its climb visits.  `evenRow_not_rowSupply_imChiM/N` are the resulting refutations
of the supply, and `evenSharp_not_imageRel_imChiM/N` refute the filtration identity itself.  The refutations
need no compactness, no surjectivity and no campaign axiom: given the pinned image they are a
2-adic valuation count against the depth bound.  `evenRow_not_rowSupply_of_witness` is the
general criterion, so a different even branch is refuted by exhibiting one witness.

## The corrected seam (what EV-3f should consume)

§6 supplies the repaired interface, parametrised by the missing digits `s` (`s = α - 1`):

* `evenSharpDeepChiLevel chi m s H` — the depth-`s` character shadow
  `Q_m →* (ZMod 2^(m+s))ˣ`, well defined exactly when `chi(λ_m(G)) ≤ 1 + 2^(m+s)ℤ₂`, which
  `evenSharp_map_le_deep` supplies at `s = α - 1` for both even images;
* `ImageRelDeepFiltrationExact s` and `EvenRowDeepFibreLiftSupply s`, with
  `evenRow_deepSupply_of_imageRelDeep` the depth-`s` analogue of §2,
  `evenRow_deepSupply_lift_quot` its coset form (the shape
  `SharpAdmissibleCorrection.toAdmissible` consumes), and
  `evenRow_rowSupply_of_deepSupply_one` the bridge back to the committed
  `RowExactLevelFibreLiftSupply` at `s = 1`.

So the even stage climb keeps the whole architecture; the one interface change it inherits is
that its fresh-digit station must deliver `α - 1` digits rather than one, its sharp
corrections must be correct modulo `2^(k+1+s)`, and its lifting seam must be
`EvenRowDeepFibreLiftSupply (α - 1)`.  What is **owed**, and is not proved here, is that
`s = α - 1` is also *sufficient*: `ImageRelDeepFiltrationExact (α - 1)` for the even images.
`evenRow_deepSupply_of_powRoots` reduces it to one 2-adic statement — every unit that is `1`
modulo `2^(m+s)` is a `2^(m-1)`-th power of a character value — which is
`DyadicSquares.exists_deep_unit_sq` iterated together with `1 + 2^αℤ₂ ≤ im chi`.  The latter
is an image identification, which the board deliberately keeps off the forward route.

## Numbering

1. the image-relative filtration and its unconditional half;
2. the row supply, and the converse that makes it an iff;
3. odd-degree recovery and the pins;
4. the four row-value memberships, with the branch conditions stated where they bite;
5. the even-degree obstruction;
6. the depth-shifted corrected seam.
-/

namespace GQ2.Dyadic.EvenRowSupply

noncomputable section

open GQ2
open GQ2.Roe.Labute
open GQ2.Dyadic.StageGeneric
open scoped commutatorElement
open GQ2.Dyadic.LSquare.SqCyclotomicStageTuple (sharpChiLevel sharpChiLevel_levelMk
  SharpUnitsFiltrationExact sharpUnitsFiltrationExact SharpCharacterFiltrationExact
  SharpExactLevelFibreLiftSupply)

local notation "ℚ̄₂" => AlgebraicClosure ℚ_[2]

/-! ## §1 The image-relative sharp filtration

`SharpCharacterFiltrationExact` reads `chi(λ_m(G)) = 1 + 2^(m+1)ℤ₂`, which forces
`chi` to be surjective onto `1 + 2^(m+1)ℤ₂` at every level and is therefore unavailable in
even degree.  Intersecting the right-hand side with the image is the minimal repair. -/

section ImageRelative

variable {n : ℕ} (v : Fin n → ℤ_[2]ˣ)
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (chi : ContinuousMonoidHom G ℤ_[2]ˣ)

/-- **The image-relative sharp filtration identity.**  The even-degree replacement for
`SharpCharacterFiltrationExact`: the character carries the lower two-central series onto the
part of the sharp principal-unit filtration that the character can reach at all.  For
surjective `chi` the intersection is vacuous and this is the committed statement
(`imageRel_iff_sharpCharacterFiltrationExact_of_surjective`). -/
structure ImageRelSharpFiltrationExact : Prop where
  /-- `chi(λ_m) = im chi ⊓ (1 + 2^(m+1)ℤ₂)` for every `m ≥ 2`. -/
  map_twoCentralSeries_eq_range_inf_succKernel : ∀ m, 2 ≤ m →
    (twoCentralSeries G m).map chi.toMonoidHom =
      MonoidHom.range chi.toMonoidHom ⊓
        (Units.map (PadicInt.toZModPow (m + 1)).toMonoidHom).ker

variable {G chi}

/-- The unconditional half of the identity: the character image of a layer lands in the image
and, one digit sharper than the index, in the principal-unit filtration.  This is
`map_twoCentralSeries_le` followed by the modulus lemma `twoCentralSeries_units_le`. -/
theorem imageRel_map_le (m : ℕ) (hm : 2 ≤ m) :
    (twoCentralSeries G m).map chi.toMonoidHom ≤
      MonoidHom.range chi.toMonoidHom ⊓
        (Units.map (PadicInt.toZModPow (m + 1)).toMonoidHom).ker := by
  rintro _ ⟨g, hg, rfl⟩
  refine Subgroup.mem_inf.mpr ⟨⟨g, rfl⟩, ?_⟩
  exact twoCentralSeries_units_le m hm
    (map_twoCentralSeries_le chi.toMonoidHom chi.continuous_toFun m ⟨g, hg, rfl⟩)

/-- Only the nontrivial half has to be supplied. -/
theorem imageRel_of_le
    (H : ∀ m, 2 ≤ m →
      MonoidHom.range chi.toMonoidHom ⊓
          (Units.map (PadicInt.toZModPow (m + 1)).toMonoidHom).ker ≤
        (twoCentralSeries G m).map chi.toMonoidHom) :
    ImageRelSharpFiltrationExact G chi :=
  ⟨fun m hm ↦ le_antisymm (imageRel_map_le m hm) (H m hm)⟩

/-- At a surjective character the image-relative identity is literally the committed
`SharpCharacterFiltrationExact`: the intersection with `im chi = ⊤` does nothing.  This is
the specialisation demanded by the ticket's odd-degree regression. -/
theorem imageRel_iff_sharpCharacterFiltrationExact_of_surjective
    (hchi : Function.Surjective chi) :
    ImageRelSharpFiltrationExact G chi ↔ SharpCharacterFiltrationExact G chi := by
  have hrange : MonoidHom.range chi.toMonoidHom = ⊤ :=
    MonoidHom.range_eq_top.mpr hchi
  constructor
  · exact fun H ↦ ⟨fun m hm ↦ by
      rw [H.map_twoCentralSeries_eq_range_inf_succKernel m hm, hrange, top_inf_eq]⟩
  · exact fun H ↦ ⟨fun m hm ↦ by
      rw [H.map_twoCentralSeries_eq_succKernel m hm, hrange, top_inf_eq]⟩

end ImageRelative

/-! ## §2 The row supply, image-relatively

The stage machinery lifts only at the row values (board section 2.1(b)), so the supply it
needs is `RowExactLevelFibreLiftSupply`.  Its exact arithmetic content is the `≥` half of
§1 restricted to the rows, and §2 proves that in both directions. -/

section RowSupply

variable {n : ℕ} {v : Fin n → ℤ_[2]ˣ}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {chi : ContinuousMonoidHom G ℤ_[2]ˣ}

/-- **The even-degree row supply.**  Image-relative sharp exactness supplies exact
representatives in every sharp level coset whose fresh digit matches a row value lying in
the image.  The proof is the committed `toSharpExactLevelFibreLiftSupply` with the extra
observation that the correcting unit `(chi g)⁻¹ * v i` is automatically in the image once
`v i` is: this is precisely why intersecting with `im chi` costs nothing at the rows. -/
theorem evenRow_rowSupply_of_imageRel (H : ImageRelSharpFiltrationExact G chi)
    (hv : ∀ i, v i ∈ Set.range chi) :
    RowExactLevelFibreLiftSupply v G chi := by
  constructor
  intro m hm i q hq
  obtain ⟨g, rfl⟩ := levelMk_surjective G m q
  have hmod : Units.map (PadicInt.toZModPow (m + 1)).toMonoidHom (chi g) =
      Units.map (PadicInt.toZModPow (m + 1)).toMonoidHom (v i) := by
    simpa only [sharpChiLevel_levelMk] using hq
  obtain ⟨y, hy⟩ := hv i
  have hdker : (chi g)⁻¹ * v i ∈
      (Units.map (PadicInt.toZModPow (m + 1)).toMonoidHom).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hmod, inv_mul_cancel]
  have hdrange : (chi g)⁻¹ * v i ∈ MonoidHom.range chi.toMonoidHom := by
    refine ⟨g⁻¹ * y, ?_⟩
    show chi (g⁻¹ * y) = (chi g)⁻¹ * v i
    rw [map_mul, map_inv, hy]
  have hmem : (chi g)⁻¹ * v i ∈ (twoCentralSeries G m).map chi.toMonoidHom := by
    rw [H.map_twoCentralSeries_eq_range_inf_succKernel m hm]
    exact Subgroup.mem_inf.mpr ⟨hdrange, hdker⟩
  obtain ⟨r, hr, hrd⟩ := hmem
  have hrone : levelMk G m r = 1 := (QuotientGroup.eq_one_iff r).mpr hr
  refine ⟨g * r, ?_, ?_⟩
  · change chi r = (chi g)⁻¹ * v i at hrd
    rw [map_mul, hrd]
    group
  · rw [map_mul, hrone, mul_one]

/-- **The converse.**  A single row value in the image already forces the nontrivial half of
the image-relative identity at every level: given `d` in `im chi ⊓ (1 + 2^(m+1)ℤ₂)`, apply
the supply to the coset of a preimage of `v i * d⁻¹`.  Hence the supply is not merely
implied by the filtration identity, it is equivalent to it — there is no weaker sufficient
arithmetic input hiding behind the row restriction. -/
theorem evenRow_imageRel_le_of_rowSupply (H : RowExactLevelFibreLiftSupply v G chi)
    (i : Fin n) (hvi : v i ∈ Set.range chi) (m : ℕ) (hm : 2 ≤ m) :
    MonoidHom.range chi.toMonoidHom ⊓
        (Units.map (PadicInt.toZModPow (m + 1)).toMonoidHom).ker ≤
      (twoCentralSeries G m).map chi.toMonoidHom := by
  intro d hd
  obtain ⟨hdrange, hdker⟩ := Subgroup.mem_inf.mp hd
  obtain ⟨y, hy⟩ := hvi
  obtain ⟨c, hc⟩ := hdrange
  -- The test element `y * c⁻¹` has character value `v i * d⁻¹`, hence the sharp shadow of
  -- the row `v i`; the supply returns an exact representative differing from it by `d`.
  have hcd : chi c = d := hc
  have hchig : chi (y * c⁻¹) = v i * d⁻¹ := by
    rw [map_mul, map_inv, hy, hcd]
  obtain ⟨x, hxchi, hx⟩ := H.lift m hm i (levelMk G m (y * c⁻¹)) (by
    rw [sharpChiLevel_levelMk, hchig, map_mul, map_inv,
      MonoidHom.mem_ker.mp hdker, inv_one, mul_one])
  have hone : levelMk G m ((y * c⁻¹)⁻¹ * x) = 1 := by
    rw [map_mul, map_inv, ← hx, inv_mul_cancel]
  refine ⟨(y * c⁻¹)⁻¹ * x, (QuotientGroup.eq_one_iff _).mp hone, ?_⟩
  show chi ((y * c⁻¹)⁻¹ * x) = d
  rw [map_mul, map_inv, hchig, hxchi]
  group

/-- **The seam, exactly.**  For a row table with values in the image, the row supply is
equivalent to the nontrivial half of the image-relative filtration identity.  This is the
statement the even lane has to decide, and §5 decides it negatively. -/
theorem evenRow_rowSupply_iff (hv : ∀ i, v i ∈ Set.range chi) (i₀ : Fin n) :
    RowExactLevelFibreLiftSupply v G chi ↔
      ∀ m, 2 ≤ m →
        MonoidHom.range chi.toMonoidHom ⊓
            (Units.map (PadicInt.toZModPow (m + 1)).toMonoidHom).ker ≤
          (twoCentralSeries G m).map chi.toMonoidHom :=
  ⟨fun H m hm ↦ evenRow_imageRel_le_of_rowSupply H i₀ (hv i₀) m hm,
    fun H ↦ evenRow_rowSupply_of_imageRel (imageRel_of_le H) hv⟩

end RowSupply

/-! ## §3 Odd-degree recovery

The ticket's regression: the image-relative machinery, specialised to a surjective
character, re-derives the committed odd-degree endpoints, with statements identical to the
committed ones and (see the axiom pins) equal prints. -/

section OddRecovery

variable {n : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {chi : ContinuousMonoidHom G ℤ_[2]ˣ}

/-- For a continuous epimorphism from a compact group the image-relative identity reduces,
exactly as the committed `SharpCharacterFiltrationExact.of_surjective` does, to the
target-side unit-filtration equality. -/
theorem imageRel_of_surjective (hchi : Function.Surjective chi)
    (Hunits : SharpUnitsFiltrationExact) :
    ImageRelSharpFiltrationExact G chi :=
  (imageRel_iff_sharpCharacterFiltrationExact_of_surjective hchi).mpr
    (SharpCharacterFiltrationExact.of_surjective hchi Hunits)

/-- At a surjective character every row value is in the image, so the row supply holds for
*every* table.  This is `rowSupply_of_sharpSupply` re-proved through §1–§2. -/
theorem evenRow_rowSupply_of_surjective (v : Fin n → ℤ_[2]ˣ)
    (hchi : Function.Surjective chi) :
    RowExactLevelFibreLiftSupply v G chi :=
  evenRow_rowSupply_of_imageRel
    (imageRel_of_surjective hchi sharpUnitsFiltrationExact) fun i ↦ hchi (v i)

end OddRecovery

section OddField

open GQ2.Dyadic.LSquare (chiCycKTwo_surjective_of_odd_finrank)
open GQ2.Dyadic.LSquare.SqCyclotomicStageTuple (oddDegreeGalKSq_sharpCharacterFiltrationExact
  oddDegreeGalKSq_sharpExactLevelFibreLiftSupply)

variable {K : IntermediateField ℚ_[2] ℚ̄₂} [FiniteDimensional ℚ_[2] K]
  [CompactSpace (GalK K)] [T2Space (GalK K)] [TotallyDisconnectedSpace (GalK K)]

/-- The odd-degree field endpoint in image-relative form.  Its content is the committed
`oddDegreeGalKSq_sharpCharacterFiltrationExact`; the point of the pin is that the even lane's
weaker interface is genuinely weaker, and that nothing is lost by moving to it. -/
theorem imageRel_oddDegreeGalKSq {R : LocalReciprocity} (B : MarkedRecip R K)
    (hodd : Odd (Module.finrank ℚ_[2] K)) :
    ImageRelSharpFiltrationExact (maxProPQuotient 2 (GalK K)) (chiCycKTwo (K := K)) :=
  (imageRel_iff_sharpCharacterFiltrationExact_of_surjective
      (chiCycKTwo_surjective_of_odd_finrank K B hodd)).mpr
    (oddDegreeGalKSq_sharpCharacterFiltrationExact B hodd)

/-- **The odd-degree recovery.**  Every row table, at odd degree, through the image-relative
route. -/
theorem evenRow_oddDegreeGalKSq_rowSupply {n : ℕ} (v : Fin n → ℤ_[2]ˣ)
    {R : LocalReciprocity} (B : MarkedRecip R K)
    (hodd : Odd (Module.finrank ℚ_[2] K)) :
    RowExactLevelFibreLiftSupply v (maxProPQuotient 2 (GalK K)) (chiCycKTwo (K := K)) :=
  evenRow_rowSupply_of_imageRel (imageRel_oddDegreeGalKSq B hodd)
    fun i ↦ chiCycKTwo_surjective_of_odd_finrank K B hodd (v i)

/-- Statement pin (LSq house pattern): the image-relative odd-degree row supply and the
committed route through
`rowSupply_of_sharpSupply ∘ oddDegreeGalKSq_sharpExactLevelFibreLiftSupply` inhabit the
*same* proposition — the `rfl` typechecks only if the two statements agree on the nose,
instances included. -/
theorem evenRow_pin_oddDegreeGalKSq_rowSupply {n : ℕ} (v : Fin n → ℤ_[2]ˣ)
    {R : LocalReciprocity} (B : MarkedRecip R K)
    (hodd : Odd (Module.finrank ℚ_[2] K)) :
    evenRow_oddDegreeGalKSq_rowSupply v B hodd =
      rowSupply_of_sharpSupply v (maxProPQuotient 2 (GalK K)) (chiCycKTwo (K := K))
        (oddDegreeGalKSq_sharpExactLevelFibreLiftSupply B hodd) :=
  rfl

end OddField

/-! ## §4 The row values and the image

The ticket asks for the four memberships `1, -1, nUnit α, mUnit α ∈ Set.range chi` at even
degree.  Only the first is unconditional.  The other three are **branch conditions**: the
committed tree proves no even-degree membership at all (the odd-degree mechanism
`chiCycKAb_recip_neg_one_of_odd_finrank` uses `N_{K/ℚ₂}(-1) = (-1)^[K:ℚ₂]`, false in even
degree), and the campaign's own spelling of the branch is the hypothesis
`MonoidHom.range chiCycKTwo = imChiN α` / `= imChiM α` carried by `abstractEquiv_KTwoN` /
`abstractEquiv_KTwoM` (`GQ2/Dyadic/LabuteInterface.lean:203`, `:223`).  Under that
hypothesis all four are immediate, and they are *incompatible across the branches*:
`evenRow_neg_one_notMem_range_of_imChiN` shows the `M` row `-1` is not a character value on
the `N` branch, which is the precise sense in which "the `-1` row is the `-1 ∈ im χ` branch
condition". -/

section Membership

open GQ2.Dyadic.MarkedCore (mUnit nUnit imChiM imChiN neg_one_mem_imChiM mUnit_mem_imChiM)

variable {G : Type} [Group G] [TopologicalSpace G]
variable {chi : ContinuousMonoidHom G ℤ_[2]ˣ}

/-- Transfer along a pinned image. -/
theorem evenRow_mem_range_of_mem_of_range_eq {U : Subgroup ℤ_[2]ˣ}
    (hrange : MonoidHom.range chi.toMonoidHom = U) {u : ℤ_[2]ˣ} (hu : u ∈ U) :
    u ∈ Set.range chi := by
  obtain ⟨y, hy⟩ := hrange ▸ hu
  exact ⟨y, hy⟩

/-- Row value `1`, the value of every kernel (handle) row and of three of the four core rows:
unconditional, on both branches, at every degree. -/
theorem evenRow_one_mem_range : (1 : ℤ_[2]ˣ) ∈ Set.range chi :=
  ⟨1, map_one chi⟩

/-- Row value `-1` (the `M` core's `B` row) on the `M` branch. -/
theorem evenRow_neg_one_mem_range_of_imChiM {α : ℕ}
    (hrange : MonoidHom.range chi.toMonoidHom = imChiM α) :
    (-1 : ℤ_[2]ˣ) ∈ Set.range chi :=
  evenRow_mem_range_of_mem_of_range_eq hrange (neg_one_mem_imChiM α)

/-- Row value `mUnit α` (the `M` core's `D` row) on the `M` branch. -/
theorem evenRow_mUnit_mem_range_of_imChiM {α : ℕ}
    (hrange : MonoidHom.range chi.toMonoidHom = imChiM α) :
    mUnit α ∈ Set.range chi :=
  evenRow_mem_range_of_mem_of_range_eq hrange (mUnit_mem_imChiM α)

/-- `nUnit α` generates `imChiN α`, so it is in it. -/
theorem evenRow_nUnit_mem_imChiN (α : ℕ) : nUnit α ∈ imChiN α :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl)

/-- Row value `nUnit α` (the `N` core's `x₁` row) on the `N` branch. -/
theorem evenRow_nUnit_mem_range_of_imChiN {α : ℕ}
    (hrange : MonoidHom.range chi.toMonoidHom = imChiN α) :
    nUnit α ∈ Set.range chi :=
  evenRow_mem_range_of_mem_of_range_eq hrange (evenRow_nUnit_mem_imChiN α)

/-- **The branch condition, where it bites.**  On the `N` branch the value `-1` is *not*
attained (`neg_one_notMem_imChiN`, `α ≥ 2`), so an `M`-shaped row table can never be
supplied on the `N` branch: the `-1` row is exactly the branch discriminator, and no
statement in this file may quantify over both branches at once. -/
theorem evenRow_neg_one_notMem_range_of_imChiN {α : ℕ} (hα2 : 2 ≤ α)
    (hrange : MonoidHom.range chi.toMonoidHom = imChiN α) :
    (-1 : ℤ_[2]ˣ) ∉ Set.range chi := by
  intro hmem
  obtain ⟨y, hy⟩ := hmem
  exact GQ2.Dyadic.EvenNLab.neg_one_notMem_imChiN hα2 (hrange ▸ ⟨y, hy⟩)

end Membership

/-! ## §5 The even-degree obstruction

This is the refutation the ticket asked to look for.  The mechanism is the failure of the
lower two-central series to restrict to subgroups: `λ_m` of a subgroup `U ≤ ℤ₂ˣ` is in
general strictly smaller than `U ⊓ λ_m(ℤ₂ˣ)`, and for the committed even images the defect
is exactly `α - 1` digits.  All that is needed to see it is the easy inclusion
`chi(λ_m(G)) ≤ λ_m(im chi)`, which §5.1 proves in the sharp form
`chi(λ_(m+2)(G)) ≤ 1 + 2^(α+m+1)ℤ₂` under the hypothesis that every character value is
`≡ ±1 mod 2^α` — the finite-level shadow of both `imChiM α` and `imChiN α`.  §5.3 then
exhibits the failing element, which on each branch is a row unit of that branch. -/

section Obstruction

open GQ2.Dyadic.MarkedCore (mUnit nUnit imChiM imChiN mUnit_sub_one nUnit_mul nUnit_sq_sub_one)

/-! ### §5.1 The `±1 mod 2^α` shadow and the depth bound -/

/-- Reduction mod `2^j` detects differences up to `2^j`.  W52-BATCH: rewired onto the canonical
`GQ2.toZModPow_eq_iff_two_pow_dvd` (`GQ2/ZtwoPowering.lean`); kept as a local abbreviation
because the proofs below use it unqualified. -/
private theorem toZModPow_eq_iff_dvd {j : ℕ} {x y : ℤ_[2]} :
    PadicInt.toZModPow j x = PadicInt.toZModPow j y ↔ (2 : ℤ_[2]) ^ j ∣ x - y :=
  GQ2.toZModPow_eq_iff_two_pow_dvd

private theorem toZModPow_eq_one_iff_dvd {j : ℕ} {x : ℤ_[2]} :
    PadicInt.toZModPow j x = 1 ↔ (2 : ℤ_[2]) ^ j ∣ x - 1 := by
  rw [← map_one (PadicInt.toZModPow (p := 2) j), toZModPow_eq_iff_dvd]

private theorem toZModPow_eq_neg_one_iff_dvd {j : ℕ} {x : ℤ_[2]} :
    PadicInt.toZModPow j x = -1 ↔ (2 : ℤ_[2]) ^ j ∣ x + 1 := by
  rw [show (-1 : ZMod (2 ^ j)) = PadicInt.toZModPow j (-1) by rw [map_neg, map_one],
    toZModPow_eq_iff_dvd, sub_neg_eq_add]

/-- **The finite-level shadow of the even images.**  `u ≡ ±1 (mod 2^α)`; both committed even
images satisfy it (`evenSharp_pmOne_of_mem_imChiM`, `evenSharp_pmOne_of_mem_imChiN`), and it
is all the depth bound consumes. -/
def EvenSharpPmOne (α : ℕ) (u : ℤ_[2]ˣ) : Prop :=
  (2 : ℤ_[2]) ^ α ∣ (u : ℤ_[2]) - 1 ∨ (2 : ℤ_[2]) ^ α ∣ (u : ℤ_[2]) + 1

/-- Membership in the sharp kernel, as a divisibility. -/
theorem evenSharp_mem_ker_iff {j : ℕ} {u : ℤ_[2]ˣ} :
    u ∈ (Units.map (PadicInt.toZModPow j).toMonoidHom).ker ↔
      (2 : ℤ_[2]) ^ j ∣ (u : ℤ_[2]) - 1 := by
  rw [mem_ker_units_toZModPow_iff]
  norm_num

/-- The units `≡ ±1 mod 2^α` are the committed `modPairSubgroup` at the involution `-1`,
hence a closed subgroup — which is what lets the topological closures in the tower pass. -/
def evenSharpPmOneSubgroup (α : ℕ) : Subgroup ℤ_[2]ˣ :=
  GQ2.Dyadic.EvenNLab.modPairSubgroup α (-1) (by ring)

theorem evenSharp_mem_pmOneSubgroup_iff {α : ℕ} {u : ℤ_[2]ˣ} :
    u ∈ evenSharpPmOneSubgroup α ↔ EvenSharpPmOne α u := by
  rw [evenSharpPmOneSubgroup, GQ2.Dyadic.EvenNLab.mem_modPairSubgroup, EvenSharpPmOne,
    toZModPow_eq_one_iff_dvd, toZModPow_eq_neg_one_iff_dvd]

theorem evenSharp_isClosed_pmOneSubgroup (α : ℕ) :
    IsClosed ((evenSharpPmOneSubgroup α : Subgroup ℤ_[2]ˣ) : Set ℤ_[2]ˣ) :=
  GQ2.Dyadic.EvenNLab.isClosed_modPairSubgroup _ _ _

/-- The `M` image is `≡ ±1 mod 2^α`: its two generators are `-1` and `mUnit α`, and
`mUnit α - 1 = 2^α · mUnit α`. -/
theorem evenSharp_pmOne_of_mem_imChiM {α : ℕ} (hα : 1 ≤ α) {u : ℤ_[2]ˣ}
    (hu : u ∈ imChiM α) : EvenSharpPmOne α u := by
  refine evenSharp_mem_pmOneSubgroup_iff.mp ?_
  refine Subgroup.topologicalClosure_minimal _ ?_ (evenSharp_isClosed_pmOneSubgroup α) hu
  rw [Subgroup.closure_le]
  rintro w (rfl | rfl)
  · exact evenSharp_mem_pmOneSubgroup_iff.mpr (Or.inr (by simp))
  · exact evenSharp_mem_pmOneSubgroup_iff.mpr (Or.inl ⟨(mUnit α : ℤ_[2]), mUnit_sub_one hα⟩)

/-- The `N` image is `≡ ±1 mod 2^α`: its generator satisfies `nUnit α · (1 + 2^α) = -1`,
so `nUnit α + 1 = -2^α · nUnit α`. -/
theorem evenSharp_pmOne_of_mem_imChiN {α : ℕ} (hα : 1 ≤ α) {u : ℤ_[2]ˣ}
    (hu : u ∈ imChiN α) : EvenSharpPmOne α u := by
  refine evenSharp_mem_pmOneSubgroup_iff.mp ?_
  refine Subgroup.topologicalClosure_minimal _ ?_ (evenSharp_isClosed_pmOneSubgroup α) hu
  rw [Subgroup.closure_le]
  rintro w rfl
  refine evenSharp_mem_pmOneSubgroup_iff.mpr (Or.inr ⟨-((nUnit α : ℤ_[2]ˣ) : ℤ_[2]), ?_⟩)
  have h := nUnit_mul (α := α) hα
  linear_combination h

/-- Squaring gains exactly one digit off a `±1` congruence: `(±1 + 2^j a)^2 = 1 + 2^(j+1)(…)`.
This single step is what makes the tower lose ground against the sharp filtration. -/
private theorem evenSharp_dvd_sq_sub_one {j : ℕ} (hj : 1 ≤ j) {u : ℤ_[2]ˣ}
    (hu : EvenSharpPmOne j u) :
    (2 : ℤ_[2]) ^ (j + 1) ∣ ((u ^ 2 : ℤ_[2]ˣ) : ℤ_[2]) - 1 := by
  have hfac : ((u ^ 2 : ℤ_[2]ˣ) : ℤ_[2]) - 1 = ((u : ℤ_[2]) - 1) * ((u : ℤ_[2]) + 1) := by
    push_cast
    ring
  have hstep : ∀ w : ℤ_[2], (2 : ℤ_[2]) ^ j ∣ w → (2 : ℤ_[2]) ∣ w := fun w hw ↦
    (dvd_pow_self (2 : ℤ_[2]) (by omega : j ≠ 0)).trans hw
  rcases hu with h | h
  · obtain ⟨c, hc⟩ := hstep _ h
    rw [hfac, pow_succ]
    exact mul_dvd_mul h ⟨c + 1, by linear_combination hc⟩
  · obtain ⟨c, hc⟩ := hstep _ h
    rw [hfac, show (2 : ℤ_[2]) ^ (j + 1) = 2 * 2 ^ j by ring]
    exact mul_dvd_mul ⟨c - 1, by linear_combination hc⟩ h

section DepthBound

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {chi : ContinuousMonoidHom G ℤ_[2]ˣ}

/-- Images of topological closures stay inside closed targets. -/
private theorem evenSharp_map_topologicalClosure_le {S : Subgroup G} {T : Subgroup ℤ_[2]ˣ}
    (hT : IsClosed (T : Set ℤ_[2]ˣ)) (hS : S.map chi.toMonoidHom ≤ T) :
    S.topologicalClosure.map chi.toMonoidHom ≤ T := by
  rintro _ ⟨x, hx, rfl⟩
  refine closure_minimal ?_ hT
    (image_closure_subset_closure_image chi.continuous_toFun ⟨x, hx, rfl⟩)
  rintro _ ⟨w, hw, rfl⟩
  exact hS ⟨w, hw, rfl⟩

/-- One step of the tower gains one digit. -/
private theorem evenSharp_map_twoCentralSucc_le {A : Subgroup G} {j : ℕ} (hj : 1 ≤ j)
    (hA : ∀ g ∈ A, EvenSharpPmOne j (chi g)) :
    (twoCentralSucc A).map chi.toMonoidHom ≤
      (Units.map (PadicInt.toZModPow (j + 1)).toMonoidHom).ker := by
  refine evenSharp_map_topologicalClosure_le (isClosed_ker_units_toZModPow (j + 1)) ?_
  rw [Subgroup.map_le_iff_le_comap]
  refine sup_le ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ ⟨w, hw, rfl⟩
    show chi (w ^ 2) ∈ (Units.map (PadicInt.toZModPow (j + 1)).toMonoidHom).ker
    rw [map_pow, evenSharp_mem_ker_iff]
    exact evenSharp_dvd_sq_sub_one hj (hA w hw)
  · rw [Subgroup.commutator_le]
    intro a _ b _
    show chi ⁅a, b⁆ ∈ (Units.map (PadicInt.toZModPow (j + 1)).toMonoidHom).ker
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
    exact one_mem _

/-- **The depth bound.**  If every character value is `≡ ±1 (mod 2^α)` then the character
image of the level-`(m+2)` layer is `≡ 1 (mod 2^(α+m+1))`.  Against the sharp filtration,
which asks for the modulus `2^(m+3)` at that level, this is *deeper* by `α - 1` digits — and
the gap is what the row supply cannot bridge. -/
theorem evenSharp_map_twoCentralSeries_le {α : ℕ} (hα : 1 ≤ α)
    (hbound : ∀ g : G, EvenSharpPmOne α (chi g)) (m : ℕ) :
    (twoCentralSeries G (m + 2)).map chi.toMonoidHom ≤
      (Units.map (PadicInt.toZModPow (α + m + 1)).toMonoidHom).ker := by
  induction m with
  | zero =>
    rw [twoCentralSeries_succ G (le_refl 1)]
    exact evenSharp_map_twoCentralSucc_le hα fun g _ ↦ hbound g
  | succ m ih =>
    rw [twoCentralSeries_succ G (by omega : 1 ≤ m + 2)]
    exact evenSharp_map_twoCentralSucc_le (by omega)
      fun g hg ↦ Or.inl (evenSharp_mem_ker_iff.mp (ih ⟨g, hg, rfl⟩))

end DepthBound

/-! ### §5.2 The refutation criterion -/

section Criterion

variable {n : ℕ} {v : Fin n → ℤ_[2]ˣ}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {chi : ContinuousMonoidHom G ℤ_[2]ˣ}

/-- **The criterion.**  A character value `u` which is `1` modulo `2^(m+1)` but is not in
`chi(λ_m(G))` refutes the row supply outright, at any table having one row value in the
image.  This is the §2 converse read contrapositively; nothing about `G` is used beyond the
character. -/
theorem evenRow_not_rowSupply_of_witness (i : Fin n) (hvi : v i ∈ Set.range chi)
    {m : ℕ} (hm : 2 ≤ m) {u : ℤ_[2]ˣ} (hu : u ∈ Set.range chi)
    (huker : u ∈ (Units.map (PadicInt.toZModPow (m + 1)).toMonoidHom).ker)
    (hnot : u ∉ (twoCentralSeries G m).map chi.toMonoidHom) :
    ¬ RowExactLevelFibreLiftSupply v G chi := fun H ↦
  hnot (evenRow_imageRel_le_of_rowSupply H i hvi m hm
    (Subgroup.mem_inf.mpr ⟨(by obtain ⟨y, hy⟩ := hu; exact ⟨y, hy⟩), huker⟩))

/-- The exact-depth witness: `2^(j+1)` never divides `2^j` times a unit. -/
private theorem evenSharp_not_dvd_pow_succ_mul_unit {j : ℕ} (b : ℤ_[2]ˣ) :
    ¬ (2 : ℤ_[2]) ^ (j + 1) ∣ (2 : ℤ_[2]) ^ j * (b : ℤ_[2]) := by
  rintro ⟨c, hc⟩
  have hb : (b : ℤ_[2]) = 2 * c := by
    refine mul_left_cancel₀ (pow_ne_zero j (two_ne_zero (α := ℤ_[2]))) ?_
    rw [hc]
    ring
  exact not_isUnit_two (isUnit_of_mul_isUnit_left (hb ▸ b.isUnit))

/-! ### §5.3 The two branch refutations

On each branch the failing element is a power of a row unit of that branch, and it exists at
*every* level the seam is used at: for `M` it is `mUnit α ^ 2^(m-2)` (exact depth `m+α-2`),
for `N` it is `(nUnit α)^2 ^ 2^(m-3)` (exact depth `m+α-2` again).  Both need only `α ≥ 3`.
The level-uniformity matters downstream: EV-3f cannot escape by asking for the supply only at
the levels its climb visits, because the §2 characterisation fails at each of them
separately.  The tables are arbitrary, subject only to one of their values being a character
value at all — which the constant row `1` always is. -/

/-- **The `M`-branch failure, level by level.**  For `α ≥ 3` and a character with the `M`
image, the §2 criterion fails at *every* level `m ≥ 2`: the witness `mUnit α ^ 2^(m-2)` is a
character value, is `≡ 1 mod 2^(m+1)`, and yet has depth exactly `m+α-2`, one digit short of
the `m+α-1` the depth bound imposes on `chi(λ_m(G))`. -/
theorem evenSharp_not_imageRelLe_imChiM {α : ℕ} (hα3 : 3 ≤ α)
    (hrange : MonoidHom.range chi.toMonoidHom = imChiM α) (m : ℕ) (hm : 2 ≤ m) :
    ¬ (MonoidHom.range chi.toMonoidHom ⊓
        (Units.map (PadicInt.toZModPow (m + 1)).toMonoidHom).ker ≤
      (twoCentralSeries G m).map chi.toMonoidHom) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hbound : ∀ g : G, EvenSharpPmOne α (chi g) := by
    intro g
    have hg : chi g ∈ MonoidHom.range chi.toMonoidHom := ⟨g, rfl⟩
    rw [hrange] at hg
    exact evenSharp_pmOne_of_mem_imChiM (by omega) hg
  obtain ⟨b, hb⟩ := GQ2.Dyadic.MarkedCore.mExists_unit_pow_two_pow_sub_one
    (mUnit α) (mUnit α) α (by omega) (mUnit_sub_one (by omega)) k
  intro hle
  have hmem : mUnit α ^ 2 ^ k ∈ (twoCentralSeries G (k + 2)).map chi.toMonoidHom := by
    refine hle (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
    · obtain ⟨y, hy⟩ := evenRow_mUnit_mem_range_of_imChiM hrange
      exact ⟨y ^ 2 ^ k, by show chi (y ^ 2 ^ k) = _; rw [map_pow, hy]⟩
    · rw [evenSharp_mem_ker_iff, hb]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have hker := evenSharp_map_twoCentralSeries_le (by omega : 1 ≤ α) hbound k hmem
  rw [evenSharp_mem_ker_iff, hb, show α + k + 1 = k + α + 1 by omega] at hker
  exact evenSharp_not_dvd_pow_succ_mul_unit (j := k + α) b hker

/-- **The `N`-branch failure, level by level**, for `m ≥ 3`.  (At `m = 2` the procyclic `N`
image happens to be saturated, so `3` is sharp here; the supply is a statement about all
levels, so this still refutes it.) -/
theorem evenSharp_not_imageRelLe_imChiN {α : ℕ} (hα3 : 3 ≤ α)
    (hrange : MonoidHom.range chi.toMonoidHom = imChiN α) (m : ℕ) (hm : 3 ≤ m) :
    ¬ (MonoidHom.range chi.toMonoidHom ⊓
        (Units.map (PadicInt.toZModPow (m + 1)).toMonoidHom).ker ≤
      (twoCentralSeries G m).map chi.toMonoidHom) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hbound : ∀ g : G, EvenSharpPmOne α (chi g) := by
    intro g
    have hg : chi g ∈ MonoidHom.range chi.toMonoidHom := ⟨g, rfl⟩
    rw [hrange] at hg
    exact evenSharp_pmOne_of_mem_imChiN (by omega) hg
  obtain ⟨b0, hb0⟩ := nUnit_sq_sub_one (α := α) (by omega)
  obtain ⟨b, hb⟩ := GQ2.Dyadic.MarkedCore.mExists_unit_pow_two_pow_sub_one
    (nUnit α ^ 2) b0 (α + 1) (by omega) hb0 k
  intro hle
  have hmem : (nUnit α ^ 2) ^ 2 ^ k ∈ (twoCentralSeries G (k + 3)).map chi.toMonoidHom := by
    refine hle (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
    · obtain ⟨y, hy⟩ := evenRow_nUnit_mem_range_of_imChiN hrange
      exact ⟨(y ^ 2) ^ 2 ^ k, by show chi ((y ^ 2) ^ 2 ^ k) = _; rw [map_pow, map_pow, hy]⟩
    · rw [evenSharp_mem_ker_iff, hb]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have hker := evenSharp_map_twoCentralSeries_le (by omega : 1 ≤ α) hbound (k + 1) hmem
  rw [evenSharp_mem_ker_iff, hb, show α + (k + 1) + 1 = k + (α + 1) + 1 by omega] at hker
  exact evenSharp_not_dvd_pow_succ_mul_unit (j := k + (α + 1)) b hker

/-- **The `M`-branch refutation.**  For `α ≥ 3` and a character with the `M` image, the row
supply is false at every table — in particular at the even `M` row table, whose first value
is `1`. -/
theorem evenRow_not_rowSupply_imChiM {α : ℕ} (hα3 : 3 ≤ α)
    (hrange : MonoidHom.range chi.toMonoidHom = imChiM α)
    (i : Fin n) (hvi : v i ∈ Set.range chi) :
    ¬ RowExactLevelFibreLiftSupply v G chi := fun H ↦
  evenSharp_not_imageRelLe_imChiM hα3 hrange 2 (le_refl 2)
    (evenRow_imageRel_le_of_rowSupply H i hvi 2 (le_refl 2))

/-- **The `N`-branch refutation.**  The same, one level up. -/
theorem evenRow_not_rowSupply_imChiN {α : ℕ} (hα3 : 3 ≤ α)
    (hrange : MonoidHom.range chi.toMonoidHom = imChiN α)
    (i : Fin n) (hvi : v i ∈ Set.range chi) :
    ¬ RowExactLevelFibreLiftSupply v G chi := fun H ↦
  evenSharp_not_imageRelLe_imChiN hα3 hrange 3 (le_refl 3)
    (evenRow_imageRel_le_of_rowSupply H i hvi 3 (by omega))

/-- The filtration identity itself fails on the `M` branch: by §2 it would supply the row
table `fun _ ↦ 1`, which §5.3 refutes.  This is the machine-checked obstruction to the
board's deliverable 1 as literally stated. -/
theorem evenSharp_not_imageRel_imChiM {α : ℕ} (hα3 : 3 ≤ α)
    (hrange : MonoidHom.range chi.toMonoidHom = imChiM α) :
    ¬ ImageRelSharpFiltrationExact G chi := fun H ↦
  evenRow_not_rowSupply_imChiM (v := fun _ : Fin 1 ↦ (1 : ℤ_[2]ˣ)) hα3 hrange 0
    evenRow_one_mem_range
    (evenRow_rowSupply_of_imageRel H fun _ ↦ evenRow_one_mem_range)

/-- The same on the `N` branch. -/
theorem evenSharp_not_imageRel_imChiN {α : ℕ} (hα3 : 3 ≤ α)
    (hrange : MonoidHom.range chi.toMonoidHom = imChiN α) :
    ¬ ImageRelSharpFiltrationExact G chi := fun H ↦
  evenRow_not_rowSupply_imChiN (v := fun _ : Fin 1 ↦ (1 : ℤ_[2]ˣ)) hα3 hrange 0
    evenRow_one_mem_range
    (evenRow_rowSupply_of_imageRel H fun _ ↦ evenRow_one_mem_range)

end Criterion

end Obstruction

/-! ## §6 The corrected seam: depth-shifted exact lifting

§5 says the even lane cannot have `RowExactLevelFibreLiftSupply`.  What it can have is the
same statement with the fresh digit replaced by `s` fresh digits, `s = α - 1`.  Everything
downstream of the seam is unchanged: `SharpAdmissibleCorrection.toAdmissible` and
`TruncatedDefectReachable.toDefectReachable` consume the supply and nothing else, so EV-3f
inherits exactly one change — its fresh-digit station must deliver `α - 1` digits instead of
one, and its `SharpAdmissibleCorrection` rows must be correct modulo `2^(k+1+s)`.

The depth is not an arbitrary safety margin: `evenSharp_map_le_deep` proves `s = α - 1` is
*attainable* (the shadow below is well defined there), and §5 proves no smaller `s` works.
The remaining half — that `s = α - 1` is enough, i.e. `ImageRelDeepFiltrationExact (α - 1)`
for the even images — is reduced here to one purely 2-adic statement
(`evenRow_deepSupply_of_powRoots`): every unit that is `1` modulo `2^(m+s)` must be a
`2^(m-1)`-th power *of a character value*.  That is `exists_deep_unit_sq` iterated `m - 1`
times, together with `1 + 2^αℤ₂ ≤ im chi`; both are owed, and neither is on the board's
critical path for the forward route (the image identification is explicitly excluded there).
-/

section Deep

variable {n : ℕ} {v : Fin n → ℤ_[2]ˣ}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {chi : ContinuousMonoidHom G ℤ_[2]ˣ}

/-- **The depth-`s` character shadow** `Q_m →* (ZMod 2^(m+s))ˣ`, the `sharpChiLevel` clone
carrying `s` fresh digits instead of one.  Its side condition is exactly the easy half of the
depth-`s` filtration identity, which `evenSharp_map_le_deep` supplies at `s = α - 1`. -/
def evenSharpDeepChiLevel (chi : ContinuousMonoidHom G ℤ_[2]ˣ) (m s : ℕ)
    (H : (twoCentralSeries G m).map chi.toMonoidHom ≤
      (Units.map (PadicInt.toZModPow (m + s)).toMonoidHom).ker) :
    levelQuot G m →* (ZMod (2 ^ (m + s)))ˣ :=
  QuotientGroup.lift (twoCentralSeries G m)
    ((Units.map (PadicInt.toZModPow (m + s)).toMonoidHom).comp chi.toMonoidHom)
    fun g hg ↦ MonoidHom.mem_ker.mp (H ⟨g, hg, rfl⟩)

@[simp] theorem evenSharpDeepChiLevel_levelMk (chi : ContinuousMonoidHom G ℤ_[2]ˣ) (m s : ℕ)
    (H : (twoCentralSeries G m).map chi.toMonoidHom ≤
      (Units.map (PadicInt.toZModPow (m + s)).toMonoidHom).ker) (g : G) :
    evenSharpDeepChiLevel chi m s H (levelMk G m g) =
      Units.map (PadicInt.toZModPow (m + s)).toMonoidHom (chi g) :=
  rfl

/-- **The depth-`s` filtration identity**, the `ImageRelSharpFiltrationExact` clone.  At
`s = 1` it is §1. -/
structure ImageRelDeepFiltrationExact (s : ℕ)
    (chi : ContinuousMonoidHom G ℤ_[2]ˣ) : Prop where
  /-- `chi(λ_m) = im chi ⊓ (1 + 2^(m+s)ℤ₂)` for every `m ≥ 2`. -/
  map_twoCentralSeries_eq_range_inf_deepKernel : ∀ m, 2 ≤ m →
    (twoCentralSeries G m).map chi.toMonoidHom =
      MonoidHom.range chi.toMonoidHom ⊓
        (Units.map (PadicInt.toZModPow (m + s)).toMonoidHom).ker

/-- **The depth-`s` row supply**, stated on coset representatives so that it carries no side
condition; `evenRow_deepSupply_lift_quot` restates it on cosets through
`evenSharpDeepChiLevel`, which is the form the stage machinery consumes. -/
structure EvenRowDeepFibreLiftSupply (s : ℕ) (v : Fin n → ℤ_[2]ˣ) (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (chi : ContinuousMonoidHom G ℤ_[2]ˣ) :
    Prop where
  /-- Exact lifting at each row target, from a representative correct to `s` extra digits. -/
  lift : ∀ (m : ℕ), 2 ≤ m → ∀ (i : Fin n) (g : G),
    Units.map (PadicInt.toZModPow (m + s)).toMonoidHom (chi g) =
        Units.map (PadicInt.toZModPow (m + s)).toMonoidHom (v i) →
      ∃ x : G, chi x = v i ∧ levelMk G m g = levelMk G m x

/-- The depth-`s` analogue of `evenRow_rowSupply_of_imageRel`, with the same proof. -/
theorem evenRow_deepSupply_of_imageRelDeep {s : ℕ}
    (H : ImageRelDeepFiltrationExact s chi) (hv : ∀ i, v i ∈ Set.range chi) :
    EvenRowDeepFibreLiftSupply s v G chi := by
  constructor
  intro m hm i g hg
  obtain ⟨y, hy⟩ := hv i
  have hdker : (chi g)⁻¹ * v i ∈
      (Units.map (PadicInt.toZModPow (m + s)).toMonoidHom).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg, inv_mul_cancel]
  have hdrange : (chi g)⁻¹ * v i ∈ MonoidHom.range chi.toMonoidHom := by
    refine ⟨g⁻¹ * y, ?_⟩
    show chi (g⁻¹ * y) = (chi g)⁻¹ * v i
    rw [map_mul, map_inv, hy]
  have hmem : (chi g)⁻¹ * v i ∈ (twoCentralSeries G m).map chi.toMonoidHom := by
    rw [H.map_twoCentralSeries_eq_range_inf_deepKernel m hm]
    exact Subgroup.mem_inf.mpr ⟨hdrange, hdker⟩
  obtain ⟨r, hr, hrd⟩ := hmem
  have hrone : levelMk G m r = 1 := (QuotientGroup.eq_one_iff r).mpr hr
  refine ⟨g * r, ?_, ?_⟩
  · change chi r = (chi g)⁻¹ * v i at hrd
    rw [map_mul, hrd]
    group
  · rw [map_mul, hrone, mul_one]

/-- The coset form: this is what `SharpAdmissibleCorrection.toAdmissible` needs, with
`evenSharpDeepChiLevel` in place of `sharpChiLevel`. -/
theorem evenRow_deepSupply_lift_quot {s : ℕ} (H : EvenRowDeepFibreLiftSupply s v G chi)
    (m : ℕ) (hm : 2 ≤ m)
    (Hdef : (twoCentralSeries G m).map chi.toMonoidHom ≤
      (Units.map (PadicInt.toZModPow (m + s)).toMonoidHom).ker)
    (i : Fin n) (q : levelQuot G m)
    (hq : evenSharpDeepChiLevel chi m s Hdef q =
      Units.map (PadicInt.toZModPow (m + s)).toMonoidHom (v i)) :
    ∃ x : G, chi x = v i ∧ q = levelMk G m x := by
  obtain ⟨g, rfl⟩ := levelMk_surjective G m q
  rw [evenSharpDeepChiLevel_levelMk] at hq
  exact H.lift m hm i g hq

/-- At `s = 1` the depth-`s` supply is the committed `RowExactLevelFibreLiftSupply`: the
bridge back, so a future `s = 1` even instance (if some branch has `α = 2`) plugs straight
into the committed machinery. -/
theorem evenRow_rowSupply_of_deepSupply_one (H : EvenRowDeepFibreLiftSupply 1 v G chi) :
    RowExactLevelFibreLiftSupply v G chi := by
  constructor
  intro m hm i q hq
  obtain ⟨g, rfl⟩ := levelMk_surjective G m q
  rw [sharpChiLevel_levelMk] at hq
  exact H.lift m hm i g hq

/-- Powers of the tower: `g^(2^(m-1)) ∈ λ_m(G)`, the mechanism by which a `2^(m-1)`-th root
of a target produces a layer element realizing it.  W52-BATCH: the canonical form is
`GQ2.Roe.Labute.pow_two_pow_mem_twoCentralSeries_succ` (`GQ2/Roe/Labute/TwoCentralTower.lean`,
beside `sq_mem_twoCentralSeries_succ`, which is the only input); this declaration is
proof-rewired onto it, statement unchanged. -/
theorem evenSharp_pow_mem_twoCentralSeries (g : G) (m : ℕ) :
    g ^ (2 ^ m) ∈ twoCentralSeries G (m + 1) :=
  pow_two_pow_mem_twoCentralSeries_succ G g m

/-- **The reduction of the owed half.**  The nontrivial direction of the depth-`s` identity
follows from one purely 2-adic statement: every unit that is `1` modulo `2^(m+s)` is a
`2^(m-1)`-th power of a character value.  For the even images this is `exists_deep_unit_sq`
iterated `m - 1` times together with `1 + 2^αℤ₂ ≤ im chi`; both are owed, and this lemma is
the interface at which they attach. -/
theorem evenRow_deepSupply_of_powRoots {s : ℕ}
    (hroot : ∀ m, 2 ≤ m → ∀ y : ℤ_[2]ˣ,
      y ∈ (Units.map (PadicInt.toZModPow (m + s)).toMonoidHom).ker →
        ∃ w : G, chi w ^ (2 ^ (m - 1)) = y)
    (hv : ∀ i, v i ∈ Set.range chi) :
    EvenRowDeepFibreLiftSupply s v G chi := by
  constructor
  intro m hm i g hg
  obtain ⟨y, hy⟩ := hv i
  have hdker : (chi g)⁻¹ * v i ∈
      (Units.map (PadicInt.toZModPow (m + s)).toMonoidHom).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg, inv_mul_cancel]
  obtain ⟨w, hw⟩ := hroot m hm _ hdker
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨g * w ^ (2 ^ k), ?_, ?_⟩
  · rw [map_mul, map_pow, (by simpa using hw : chi w ^ 2 ^ k = (chi g)⁻¹ * v i)]
    group
  · have hone : levelMk G (k + 1) (w ^ 2 ^ k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (evenSharp_pow_mem_twoCentralSeries w k)
    rw [map_mul, hone, mul_one]

/-- The depth bound of §5.1, restated at the seam's indexing: for a character with values
`≡ ±1 mod 2^α`, the depth-`(α-1)` shadow `evenSharpDeepChiLevel chi m (α-1)` is well
defined at every level `m ≥ 2`. -/
theorem evenSharp_map_le_deep {α : ℕ} (hα : 1 ≤ α)
    (hbound : ∀ g : G, EvenSharpPmOne α (chi g)) (m : ℕ) (hm : 2 ≤ m) :
    (twoCentralSeries G m).map chi.toMonoidHom ≤
      (Units.map (PadicInt.toZModPow (m + (α - 1))).toMonoidHom).ker := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show k + 2 + (α - 1) = α + k + 1 by omega]
  exact evenSharp_map_twoCentralSeries_le hα hbound k

end Deep

end

end GQ2.Dyadic.EvenRowSupply

/-! ## Axiom pins -/

#print axioms GQ2.Dyadic.EvenRowSupply.ImageRelSharpFiltrationExact
#print axioms GQ2.Dyadic.EvenRowSupply.imageRel_map_le
#print axioms GQ2.Dyadic.EvenRowSupply.imageRel_of_le
#print axioms GQ2.Dyadic.EvenRowSupply.imageRel_iff_sharpCharacterFiltrationExact_of_surjective
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_rowSupply_of_imageRel
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_imageRel_le_of_rowSupply
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_rowSupply_iff
#print axioms GQ2.Dyadic.EvenRowSupply.imageRel_of_surjective
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_rowSupply_of_surjective
#print axioms GQ2.Dyadic.EvenRowSupply.imageRel_oddDegreeGalKSq
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_oddDegreeGalKSq_rowSupply
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_pin_oddDegreeGalKSq_rowSupply
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_mem_range_of_mem_of_range_eq
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_one_mem_range
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_neg_one_mem_range_of_imChiM
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_mUnit_mem_range_of_imChiM
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_nUnit_mem_imChiN
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_nUnit_mem_range_of_imChiN
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_neg_one_notMem_range_of_imChiN
#print axioms GQ2.Dyadic.EvenRowSupply.EvenSharpPmOne
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharp_mem_ker_iff
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharpPmOneSubgroup
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharp_mem_pmOneSubgroup_iff
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharp_isClosed_pmOneSubgroup
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharp_pmOne_of_mem_imChiM
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharp_pmOne_of_mem_imChiN
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharp_map_twoCentralSeries_le
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_not_rowSupply_of_witness
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharp_not_imageRelLe_imChiM
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharp_not_imageRelLe_imChiN
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_not_rowSupply_imChiM
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_not_rowSupply_imChiN
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharp_not_imageRel_imChiM
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharp_not_imageRel_imChiN
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharpDeepChiLevel
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharpDeepChiLevel_levelMk
#print axioms GQ2.Dyadic.EvenRowSupply.ImageRelDeepFiltrationExact
#print axioms GQ2.Dyadic.EvenRowSupply.EvenRowDeepFibreLiftSupply
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_deepSupply_of_imageRelDeep
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_deepSupply_lift_quot
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_rowSupply_of_deepSupply_one
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharp_pow_mem_twoCentralSeries
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_deepSupply_of_powRoots
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharp_map_le_deep
