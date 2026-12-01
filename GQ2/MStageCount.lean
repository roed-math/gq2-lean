/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using Claude Opus-4.8 and Fable-5
-/
module

public import GQ2.RadicalEdge.Bridge
public import GQ2.Block.FrameBounds
public import GQ2.FinitelyGenerated

@[expose] public section

/-!
# The `M`-stage lane of the §9 master induction

`thm_4_2`'s `R = ⊥` lane applies `mStage_partition` (the §9 induction) to the block frame at both sources
and solves the two partition identities against the induction hypothesis.  This file provides
the lane's inputs (design note `docs/section9-extraction.md` §the §9 induction; handoff
`docs/orchestration/p17i-handoff.md` §5.2):

* **target transports** — `exactImageCount_congr` (count invariance along an iso of marked
  targets), the `⊤`-stratum evaluation `SectionEight.exactImageCountOn_top`, and the `R = ⊥`
  collapse `SectionEight.RecursionFrame.exactImageCount_TB_of_R_bot` (`π_B` is then an iso, so
  `e(𝒴_B) = e(𝒴)` — the design note's "`R = ⊥ ⟹ piB` iso" transport);
* **the degenerate-head case** — `exactImageCount_eq_zero_of_not_headSurj`: a boundary lift
  composes to a surjection `Γ ↠ H` through the frame head, so an uncovered head kills both
  counts (this discharges `mStage_partition`'s `hhead` via a case split at the top of the
  lane, since `b_{Γ_A}`/`b_{G_ℚ₂}` are onto `∂bd`);
* **the stratum bound** — `card_stratum_mStage_lt`: a proper `C`-onto stratum of `𝒴_B`
  *itself* (no central cover) has marked kernel `< |L_Y|`, valid for **every** `R` (the
  cover version `card_stratum_LB_lt` needs `R ≠ ⊥`, so the `R = ⊥` lane cannot use it);
* **the per-source multiplicity counts** (`mStage_partition`'s `hmult`, `mult = |M_B|²`) —
  the unrestricted-`B`-lift count `#LiftsOver(ρ) = |M_B|²` over every lower map, the
  `Enrichment`-free analogue of `Half139Local.hMcountM_local` (the `R = ⊥` lane has no
  radical edge and `blockEnrichment` is gated, so the count is stated on
  `RecursionFrame.LiftsOver` directly).
-/

namespace GQ2

open SectionEight SectionSeven

variable {H E : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
  [CommGroup E] [TopologicalSpace E] [DiscreteTopology E] [Finite E]
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]

/-! ## Count transport along an iso of marked targets -/

/-- **The boundary-lift bijection along an isomorphism of marked targets** (the equiv
underlying `exactImageCount_congr`, exposed so decorated counts can subtype over it — the
the §9 induction `nPhase`/`liftableCount` bridge below). -/
noncomputable def boundaryLiftsCongr {Y₁ Y₂ : Type}
    [Group Y₁] [TopologicalSpace Y₁] [DiscreteTopology Y₁] [Finite Y₁]
    [Group Y₂] [TopologicalSpace Y₂] [DiscreteTopology Y₂] [Finite Y₂]
    (b : ContinuousMonoidHom Γ ↥boundarySubgroup) (F : BoundaryFrame H E)
    (T₁ : MarkedTarget H E Y₁) (T₂ : MarkedTarget H E Y₂) (e : Y₁ ≃* Y₂)
    (hhead : ∀ y : Y₁, T₂.piY (e y) = T₁.piY y)
    (htheta : ∀ y : Y₁, T₂.thetaY (e y) = T₁.thetaY y) :
    BoundaryLifts b F T₁ ≃ BoundaryLifts b F T₂ where
  toFun f :=
    ⟨⟨⟨e.toMonoidHom.comp f.1.1.toMonoidHom,
        (continuous_of_discreteTopology (f := ⇑e)).comp f.1.1.continuous_toFun⟩,
      e.surjective.comp f.1.2⟩,
    fun γ => by
      show (T₂.piY (e (f.1.1 γ)), T₂.thetaY (e (f.1.1 γ))) = F.frameMap (b γ)
      rw [hhead, htheta]
      exact f.2 γ⟩
  invFun g :=
    ⟨⟨⟨e.symm.toMonoidHom.comp g.1.1.toMonoidHom,
        (continuous_of_discreteTopology (f := ⇑e.symm)).comp g.1.1.continuous_toFun⟩,
      e.symm.surjective.comp g.1.2⟩,
    fun γ => by
      show (T₁.piY (e.symm (g.1.1 γ)), T₁.thetaY (e.symm (g.1.1 γ))) = F.frameMap (b γ)
      rw [← hhead (e.symm (g.1.1 γ)), ← htheta (e.symm (g.1.1 γ)), e.apply_symm_apply]
      exact g.2 γ⟩
  left_inv f := Subtype.ext (Subtype.ext (ContinuousMonoidHom.ext fun γ =>
    e.symm_apply_apply _))
  right_inv g := Subtype.ext (Subtype.ext (ContinuousMonoidHom.ext fun γ =>
    e.apply_symm_apply _))

/-- **Exact-image counts transport along an isomorphism of marked targets**: a `MulEquiv`
`e : Y₁ ≃* Y₂` intertwining heads and decorations induces a bijection of the boundary-lift
sets (continuity is free — the targets are discrete). -/
theorem exactImageCount_congr {Y₁ Y₂ : Type}
    [Group Y₁] [TopologicalSpace Y₁] [DiscreteTopology Y₁] [Finite Y₁]
    [Group Y₂] [TopologicalSpace Y₂] [DiscreteTopology Y₂] [Finite Y₂]
    (b : ContinuousMonoidHom Γ ↥boundarySubgroup) (F : BoundaryFrame H E)
    (T₁ : MarkedTarget H E Y₁) (T₂ : MarkedTarget H E Y₂) (e : Y₁ ≃* Y₂)
    (hhead : ∀ y : Y₁, T₂.piY (e y) = T₁.piY y)
    (htheta : ∀ y : Y₁, T₂.thetaY (e y) = T₁.thetaY y) :
    exactImageCount b F T₁ = exactImageCount b F T₂ :=
  Nat.card_congr (boundaryLiftsCongr b F T₁ T₂ e hhead htheta)

omit [TopologicalSpace H] [DiscreteTopology H] [Finite H] [TopologicalSpace E]
  [DiscreteTopology E] [Finite E] in
/-- The `⊤`-stratum always carries the full head. -/
theorem MarkedTarget.top_head_surjective {Y : Type} [Group Y] [Finite Y]
    (T : MarkedTarget H E Y) :
    Function.Surjective (T.piY.comp (⊤ : Subgroup Y).subtype) := fun h => by
  obtain ⟨y, hy⟩ := T.piY_surjective h
  exact ⟨⟨y, Subgroup.mem_top y⟩, hy⟩

/-- **Evaluation of the totalized stratum count at `⊤`**: the `⊤`-stratum is the ambient
target (transport along `↥⊤ ≃* Y`). -/
theorem SectionEight.exactImageCountOn_top {Y : Type} [Group Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [Finite Y] (b : ContinuousMonoidHom Γ ↥boundarySubgroup)
    (F : BoundaryFrame H E) (T : MarkedTarget H E Y) :
    exactImageCountOn b F T ⊤ = exactImageCount b F T := by
  simp only [exactImageCountOn]
  rw [dif_pos T.top_head_surjective]
  exact exactImageCount_congr b F _ T Subgroup.topEquiv (fun y => rfl) (fun y => rfl)

/-- **`R = ⊥` collapses the `B`-stage**: `π_B` is then an isomorphism (`ker π_B = R = ⊥`), so
the `B`-stage target has the ambient exact-image count.  The `M`-stage lane's `⊤`-stratum
feed (design note: "`R = ⊥ ⟹ piB` iso ⟹ `e(b, TB) = e(b, T)`"). -/
theorem SectionEight.RecursionFrame.exactImageCount_TB_of_R_bot {Y : Type} [Group Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y] {T : MarkedTarget H E Y}
    {Blk : MinimalBlock T.LY} (RF : RecursionFrame T Blk)
    (b : ContinuousMonoidHom Γ ↥boundarySubgroup) (F : BoundaryFrame H E)
    (hR : Blk.frattiniK = ⊥) :
    exactImageCount b F RF.TB = exactImageCount b F T := by
  have hinj : Function.Injective RF.piB := by
    rw [← MonoidHom.ker_eq_bot_iff, RF.ker_piB]
    exact hR
  exact (exactImageCount_congr b F T RF.TB (MulEquiv.ofBijective RF.piB ⟨hinj, RF.piB_surj⟩)
    (fun y => DFunLike.congr_fun RF.TB_head y) (fun y => DFunLike.congr_fun RF.TB_theta y)).symm

/-- **The phase count is the `⊤`-stratum liftable count** (the §9 induction `hphase` feed):
`n_{Γ,0}(ζ) = u^β_Γ(p_ζ, ⊤)`, so `lemma_8_3` at the `⊤` stratum expands `8·nPhase` into the
pulled-stratum counts of the phase cover.  The `⊤`-stratum transport is `boundaryLiftsCongr`
at `↥⊤ ≃* Y_C`, and the cover-lift decorations agree definitionally (the coercion `↥⊤ → Y_C`
*is* the equiv). -/
theorem SectionEight.RecursionFrame.nPhase_eq_liftableCount_top {Y : Type} [Group Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y] {T : MarkedTarget H E Y}
    {Blk : MinimalBlock T.LY} (RF : RecursionFrame T Blk)
    (b : ContinuousMonoidHom Γ ↥boundarySubgroup) (F : BoundaryFrame H E)
    (Cζ : CentralCover RF.YC) :
    RF.nPhase b F Cζ = liftableCount b F RF.TC Cζ ⊤ RF.TC.top_head_surjective :=
  (Nat.card_congr (Equiv.subtypeEquiv
    (boundaryLiftsCongr b F (RF.TC.stratum ⊤ RF.TC.top_head_surjective) RF.TC
      Subgroup.topEquiv (fun _ => rfl) (fun _ => rfl))
    (fun _ => Iff.rfl))).symm

/-! ## The degenerate-head case -/

/-- **Degenerate head ⟹ zero count** (any source): a boundary lift `f` has
`π_Y ∘ f = (frameMap ∘ b).1` with `π_Y ∘ f` onto `H`, so an uncovered frame head admits no
lift at all.  Both sources are killed simultaneously, which is how the `M`-stage lane
discharges `mStage_partition`'s `hhead` hypothesis (a case split on the head's
surjectivity). -/
theorem exactImageCount_eq_zero_of_not_headSurj {Y : Type} [Group Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [Finite Y] (b : ContinuousMonoidHom Γ ↥boundarySubgroup)
    (F : BoundaryFrame H E) (T : MarkedTarget H E Y)
    (hns : ¬ Function.Surjective (fun x : ↥boundarySubgroup => (F.frameMap x).1)) :
    exactImageCount b F T = 0 := by
  haveI : IsEmpty (BoundaryLifts b F T) := by
    refine ⟨fun f => hns ?_⟩
    have hsurj : Function.Surjective (fun γ : Γ => T.piY (f.1.1 γ)) :=
      T.piY_surjective.comp f.1.2
    have heq : (fun γ : Γ => T.piY (f.1.1 γ))
        = (fun x : ↥boundarySubgroup => (F.frameMap x).1) ∘ ⇑b := by
      funext γ
      exact congrArg Prod.fst (f.2 γ)
    exact (heq ▸ hsurj).of_comp
  rw [exactImageCount]
  exact Nat.card_of_isEmpty

/-! ## The `M`-stage stratum bound

The `R = ⊥` lane feeds the IH at the proper `C`-onto strata of `𝒴_B` itself; the (148) bound
`card_stratum_LB_lt` is the *cover* version and requires `R ≠ ⊥`, so the lane needs its own
bound — which in exchange holds for every `R`. -/
omit [TopologicalSpace H] [DiscreteTopology H] [Finite H] [TopologicalSpace E]
  [DiscreteTopology E] [Finite E] in
/-- **`M`-stage stratum bound**: a proper (`J ≠ ⊤`) `C`-onto (`J.map π_{BC} = ⊤`) stratum of
the `B`-stage target has marked kernel `< |L_Y|`.  Properness against `C`-ontoness forces
`L_B ⊓ J` to have index `≥ 2` in `L_B` (if `L_B ≤ J` then `M_B ≤ J`, and `C`-ontoness pulls
all of `B` into `J`), and `|L_B| ≤ |L_Y|` by (145a). -/
lemma card_stratum_mStage_lt {Y : Type} [Group Y] [TopologicalSpace Y] [DiscreteTopology Y]
    [Finite Y] (T : MarkedTarget H E Y) (Blk : MinimalBlock T.LY) (hE2 : ∀ e : E, e ^ 2 = 1)
    (J : Subgroup (blockFrameImpl T Blk hE2).YB) (hJtop : J ≠ ⊤)
    (hJC : J.map (blockFrameImpl T Blk hE2).piBC = ⊤)
    (hJ : Function.Surjective ((blockFrameImpl T Blk hE2).TB.piY.comp J.subtype)) :
    Nat.card ↥(((blockFrameImpl T Blk hE2).TB.stratum J hJ).LY) < Nat.card ↥T.LY := by
  set LB := (blockFrameImpl T Blk hE2).TB.LY with hLB
  -- the stratum kernel is `L_B ⊓ J`
  have key : Nat.card ↥(((blockFrameImpl T Blk hE2).TB.stratum J hJ).LY)
      = Nat.card ↥(LB ⊓ J) := by
    rw [show ((blockFrameImpl T Blk hE2).TB.stratum J hJ).LY = LB.subgroupOf J from rfl,
      card_subgroupOf_eq_inf]
  -- `L_B ≰ J`: else `M_B ≤ J`, and `C`-ontoness pulls all of `B` into `J`
  have hproper : ¬ LB ≤ J := by
    intro hle
    refine hJtop (top_unique fun y _ => ?_)
    have hy : (blockFrameImpl T Blk hE2).piBC y ∈ J.map (blockFrameImpl T Blk hE2).piBC := by
      rw [hJC]
      exact Subgroup.mem_top _
    obtain ⟨j, hjJ, hj⟩ := Subgroup.mem_map.mp hy
    have hk : j⁻¹ * y ∈ (blockFrameImpl T Blk hE2).MB := by
      rw [← (blockFrameImpl T Blk hE2).ker_piBC]
      exact MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hj, inv_mul_cancel])
    have hyJ : y = j * (j⁻¹ * y) := by group
    rw [hyJ]
    exact mul_mem hjJ (hle (blockFrameImpl_MB_le_TB_LY T Blk hE2 hk))
  -- Lagrange inside `L_B`: `2·|L_B ⊓ J| ≤ |L_B|`
  have hlag : Nat.card ↥(LB ⊓ J) * (J.subgroupOf LB).index = Nat.card ↥LB := by
    have hc : Nat.card ↥(LB ⊓ J) = Nat.card ↥(J.subgroupOf LB) := by
      rw [card_subgroupOf_eq_inf, inf_comm]
    rw [hc]
    exact Subgroup.card_mul_index _
  have hidx2 : 2 ≤ (J.subgroupOf LB).index := by
    have hne1 : (J.subgroupOf LB).index ≠ 1 := fun h1 =>
      hproper (Subgroup.subgroupOf_eq_top.mp (Subgroup.index_eq_one.mp h1))
    have hne0 : (J.subgroupOf LB).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    omega
  have h2c : 2 * Nat.card ↥(LB ⊓ J) ≤ Nat.card ↥LB := by
    rw [← hlag, mul_comm 2]; gcongr
  -- `|L_B| ≤ |L_Y|` by (145a) (`|R| ≥ 1`)
  have hLBle : Nat.card ↥LB ≤ Nat.card ↥T.LY := by
    rw [hLB]
    calc Nat.card ↥(blockFrameImpl T Blk hE2).TB.LY
        ≤ Nat.card ↥(blockFrameImpl T Blk hE2).TB.LY * Nat.card ↥Blk.frattiniK :=
          Nat.le_mul_of_pos_right _ Nat.card_pos
      _ = Nat.card ↥T.LY := card_LB_mul T Blk hE2
  have hpos : 0 < Nat.card ↥(LB ⊓ J) := Nat.card_pos
  rw [key]
  omega

/-! ## The per-source multiplicity count, local side

`mStage_partition`'s `hmult` at `mult = |M_B|²` for `Γ = G_ℚ₂`: over every lower boundary
lift `ρ`, the unrestricted `B`-lift set `LiftsOver ρ` has exactly `|M_B|²` elements.  This is
the `Enrichment`-free analogue of `Half139Local.hMcountM_local` — same five-step route
(additive `M`-module with the `ρ`-conjugation action; `Z¹`-torsor bridge with nonemptiness
from `#H² = 1`; `card_Z1_eq` [B7]; `#fixedPts = 1` from `lemma_7_1_dual`) with the quotient
`Y_B ⧸ M` replaced by `Y_C` itself (`π_{BC}` has kernel `M_B`, `RecursionFrame.ker_piBC`) and
the coset section `Quotient.out` replaced by `Function.surjInv π_{BC}`.  Stated on
`RecursionFrame.LiftsOver` directly because the `R = ⊥` lane has no radical datum (and
`blockEnrichment` is gated on the §9 induction).

Axioms: `std-3 + B6 + B7` (B6 via `card_H2_eq_fixedPts`, B7 via `card_Z1_eq`) — as for
`hMcountM_local`. -/

section LocalCount

open ContCoh LocalLiftingDuality FoxH

namespace SectionEight

/-! ### The shared `M_B` module pack

Both halves of `liftsOver_card_local` (nonemptiness and the `Z¹`-torsor count) run the same
`M_B`-module setup: `M_B ⊴ Y_B` is elementary abelian (2-torsion by `MB_elem`), carries the
`Y_C`-conjugation action through a set-section of `π_{BC}`, and has no nonzero `Y_C`-invariant
`𝔽₂`-functional (`lemma_7_1_dual`).  These private helpers mirror the wave-25b factoring in the
`Γ_A` twin `GQ2/MStageCountGammaA.lean` (kept file-private, statements identical). -/

section MBModulePack

variable {Y : Type} [Group Y] [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y]
variable {T : MarkedTarget H E Y} {Blk : SectionSeven.MinimalBlock T.LY}

omit [TopologicalSpace H] [DiscreteTopology H] [Finite H] [TopologicalSpace E]
  [DiscreteTopology E] [Finite E] [TopologicalSpace Y] [DiscreteTopology Y] in
/-- Elements of `M_B` commute: 2-torsion (`MB_elem`) makes every element self-inverse, so
`xy = (xy)⁻¹ = y⁻¹x⁻¹ = yx`. -/
private theorem RecursionFrame.MB_mul_comm (RF : RecursionFrame T Blk) :
    ∀ x ∈ RF.MB, ∀ y ∈ RF.MB, x * y = y * x := by
  intro x hx y hy
  rw [← inv_eq_of_mul_eq_one_right (RF.MB_elem _ (mul_mem hx hy)), mul_inv_rev,
    inv_eq_of_mul_eq_one_right (RF.MB_elem _ hy), inv_eq_of_mul_eq_one_right (RF.MB_elem _ hx)]

omit [TopologicalSpace H] [DiscreteTopology H] [Finite H] [TopologicalSpace E]
  [DiscreteTopology E] [Finite E] [TopologicalSpace Y] [DiscreteTopology Y] in
/-- Conjugation on `M_B` depends only on the `π_{BC}`-image of the conjugator: two preimages
differ by a kernel element, which is central in `M_B`. -/
private theorem RecursionFrame.MB_conj_eq (RF : RecursionFrame T Blk) {u v : RF.YB}
    (huv : RF.piBC u = RF.piBC v) (m : ↥RF.MB) : u * m.1 * u⁻¹ = v * m.1 * v⁻¹ := by
  have hm : u⁻¹ * v ∈ RF.MB := by
    rw [← RF.ker_piBC]
    exact MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, huv, inv_mul_cancel])
  calc u * m.1 * u⁻¹
      = u * (m.1 * (u⁻¹ * v) * (u⁻¹ * v)⁻¹) * u⁻¹ := by group
    _ = u * ((u⁻¹ * v) * m.1 * (u⁻¹ * v)⁻¹) * u⁻¹ := by rw [← RF.MB_mul_comm _ hm _ m.2]
    _ = v * m.1 * v⁻¹ := by group

omit [TopologicalSpace H] [DiscreteTopology H] [Finite H] [TopologicalSpace E]
  [DiscreteTopology E] [Finite E] [TopologicalSpace Y] [DiscreteTopology Y] in
/-- `M_B` is 2-torsion additively: `a + a = 0` in `Additive ↥M_B`. -/
private theorem RecursionFrame.MB_add_self (RF : RecursionFrame T Blk)
    (a : Additive ↥RF.MB) : a + a = 0 :=
  Additive.toMul.injective (Subtype.ext (RF.MB_elem _ (Additive.toMul a).2))

/-- The commutative-group structure on `M_B` (2-torsion ⟹ abelian, `MB_mul_comm`). -/
@[reducible] private def RecursionFrame.mbCommGroup (RF : RecursionFrame T Blk) :
    CommGroup ↥RF.MB :=
  { (inferInstance : Group ↥RF.MB) with
    mul_comm := fun a b => Subtype.ext (RF.MB_mul_comm _ a.2 _ b.2) }

/-- A set-section of `π_{BC}` (choice-picked; `MB_conj_eq` makes the induced conjugation on
`M_B` independent of the choice). -/
private noncomputable def RecursionFrame.mbSec (RF : RecursionFrame T Blk) : RF.YC → RF.YB :=
  Function.surjInv RF.piBC_surj

omit [TopologicalSpace H] [DiscreteTopology H] [Finite H] [TopologicalSpace E]
  [DiscreteTopology E] [Finite E] [TopologicalSpace Y] [DiscreteTopology Y] in
/-- The set-section `mbSec` splits `π_{BC}`. -/
private theorem RecursionFrame.mbSec_spec (RF : RecursionFrame T Blk) (c : RF.YC) :
    RF.piBC (RF.mbSec c) = c :=
  Function.surjInv_eq RF.piBC_surj c

/-- The `Y_C`-conjugation action on the additivized `M_B`, through the set-section `mbSec`
(well-defined by `MB_conj_eq`). -/
@[reducible] private noncomputable def RecursionFrame.mbConjActC (RF : RecursionFrame T Blk) :
    letI := RF.mbCommGroup
    DistribMulAction RF.YC (Additive ↥RF.MB) :=
  letI := RF.mbCommGroup
  { smul := fun c m => Additive.ofMul
      ⟨RF.mbSec c * (Additive.toMul m).1 * (RF.mbSec c)⁻¹,
        RF.MB_normal.conj_mem _ (Additive.toMul m).2 _⟩
    one_smul := fun m => by
      apply Additive.toMul.injective; apply Subtype.ext
      show RF.mbSec 1 * (Additive.toMul m).1 * (RF.mbSec 1)⁻¹ = (Additive.toMul m).1
      have h1 : RF.mbSec 1 ∈ RF.MB := by
        rw [← RF.ker_piBC]
        exact MonoidHom.mem_ker.mpr (RF.mbSec_spec 1)
      rw [RF.MB_mul_comm _ h1 _ (Additive.toMul m).2]; group
    mul_smul := fun c c' m => by
      apply Additive.toMul.injective; apply Subtype.ext
      show RF.mbSec (c * c') * (Additive.toMul m).1 * (RF.mbSec (c * c'))⁻¹
        = RF.mbSec c * (RF.mbSec c' * (Additive.toMul m).1 * (RF.mbSec c')⁻¹) * (RF.mbSec c)⁻¹
      rw [show RF.mbSec c * (RF.mbSec c' * (Additive.toMul m).1 * (RF.mbSec c')⁻¹)
            * (RF.mbSec c)⁻¹
          = (RF.mbSec c * RF.mbSec c') * (Additive.toMul m).1 * (RF.mbSec c * RF.mbSec c')⁻¹
          from by group]
      exact RF.MB_conj_eq (by rw [RF.mbSec_spec, map_mul, RF.mbSec_spec, RF.mbSec_spec])
        (Additive.toMul m)
    smul_zero := fun c => by
      apply Additive.toMul.injective; apply Subtype.ext
      show RF.mbSec c * (1 : RF.YB) * (RF.mbSec c)⁻¹ = 1
      group
    smul_add := fun c m m' => by
      apply Additive.toMul.injective; apply Subtype.ext
      show RF.mbSec c * ((Additive.toMul m).1 * (Additive.toMul m').1) * (RF.mbSec c)⁻¹
        = (RF.mbSec c * (Additive.toMul m).1 * (RF.mbSec c)⁻¹)
            * (RF.mbSec c * (Additive.toMul m').1 * (RF.mbSec c)⁻¹)
      group }

omit [TopologicalSpace H] [DiscreteTopology H] [Finite H] [TopologicalSpace E]
  [DiscreteTopology E] [Finite E] [TopologicalSpace Y] [DiscreteTopology Y] in
/-- **`#(M_B^∨)^{Y_C} = 1`** — the `lemma_7_1_dual` bridge: a nonzero `Y_C`-invariant functional
`λ : M_B^∨` would push `ker λ` to an index-2 `Y`-normal subgroup between `Φ(K)` and `K`, which
`lemma_7_1_dual` forbids. -/
private theorem RecursionFrame.card_fixedPts_MB_dual (RF : RecursionFrame T Blk) :
    letI := RF.mbCommGroup
    letI := RF.mbConjActC
    Nat.card (fixedPts RF.YC (ElemDual (Additive ↥RF.MB))) = 1 := by
  classical
  letI := RF.mbCommGroup
  letI := RF.mbConjActC
  show Nat.card (fixedPts RF.YC (ElemDual (Additive ↥RF.MB))) = 1
  have hzero : ∀ lam : ElemDual (Additive ↥RF.MB),
      (∀ g : RF.YC, g • lam = lam) → lam = 0 := by
    intro lam hlam
    by_contra hlamne
    have hinv : ∀ (c : RF.YC) (a : Additive ↥RF.MB), lam (c • a) = lam a := by
      intro c a
      have h2 : (c⁻¹ • lam) a = lam a := by rw [hlam c⁻¹]
      rwa [ElemDual.smul_apply, inv_inv] at h2
    have hmem : ∀ k : ↥Blk.K, RF.piB k.1 ∈ RF.MB := by
      intro k
      rw [RF.MB_eq]; exact Subgroup.mem_map.mpr ⟨k.1, k.2, rfl⟩
    let s : ↥Blk.K →* ↥RF.MB :=
      (RF.piB.comp Blk.K.subtype).codRestrict RF.MB (fun k => hmem k)
    have hs : ∀ k : ↥Blk.K, (s k).1 = RF.piB k.1 := fun _ => rfl
    have hs_surj : Function.Surjective s := by
      intro m
      obtain ⟨k, hk, hkeq⟩ := (RF.MB_eq ▸ m.2 : m.1 ∈ Blk.K.map RF.piB)
      exact ⟨⟨k, hk⟩, Subtype.ext hkeq⟩
    let φ : ↥Blk.K →* Multiplicative (ZMod 2) :=
      { toFun := fun k => Multiplicative.ofAdd (lam (Additive.ofMul (s k)))
        map_one' := by simp
        map_mul' := fun a b => by simp [map_mul] }
    have hφ_apply : ∀ k, φ k = Multiplicative.ofAdd (lam (Additive.ofMul (s k))) := fun _ => rfl
    have hφne : φ ≠ 1 := by
      intro hφ1
      apply hlamne
      ext a
      show lam a = 0
      obtain ⟨k, hk⟩ := hs_surj (Additive.toMul a)
      have h0 : lam (Additive.ofMul (s k)) = 0 := by
        simpa [hφ_apply] using congrArg Multiplicative.toAdd (show φ k = 1 by rw [hφ1]; rfl)
      rw [hk] at h0
      exact h0
    have hφsurj : Function.Surjective φ := by
      intro y
      rcases eq_or_ne y 1 with rfl | hy
      · exact ⟨1, map_one φ⟩
      · obtain ⟨k, hk⟩ := not_forall.mp (fun hh => hφne (MonoidHom.ext hh))
        refine ⟨k, ?_⟩
        have hpin : ∀ z : Multiplicative (ZMod 2), z ≠ 1 → z = Multiplicative.ofAdd 1 := by
          decide
        rw [hpin _ hk, hpin _ hy]
    set X : Subgroup Y := φ.ker.map Blk.K.subtype with hXdef
    have hXK : X ≤ Blk.K := by rw [hXdef]; exact Subgroup.map_subtype_le _
    have hRX : Blk.frattiniK ≤ X := by
      intro r hr
      have hrK : r ∈ Blk.K := frattiniLike_le Blk.K hr
      refine Subgroup.mem_map.mpr ⟨⟨r, hrK⟩, ?_, rfl⟩
      rw [MonoidHom.mem_ker, hφ_apply]
      have hs1 : s ⟨r, hrK⟩ = 1 := Subtype.ext (by
        rw [hs]
        show RF.piB r = 1
        exact (RF.ker_piB.symm ▸ hr : r ∈ RF.piB.ker))
      rw [hs1]; simp
    have hXnormal : X.Normal := by
      rw [hXdef]
      refine ⟨fun x hx y => ?_⟩
      obtain ⟨k, hkker, hkeq⟩ := Subgroup.mem_map.mp hx
      have hxK : x ∈ Blk.K := hkeq ▸ k.2
      have hyk : y * x * y⁻¹ ∈ Blk.K := Blk.hK.conj_mem x hxK y
      refine Subgroup.mem_map.mpr ⟨⟨y * x * y⁻¹, hyk⟩, ?_, rfl⟩
      rw [MonoidHom.mem_ker] at hkker ⊢
      rw [hφ_apply] at hkker ⊢
      have hconj : Additive.ofMul (s ⟨y * x * y⁻¹, hyk⟩)
          = (RF.piBC (RF.piB y)) • Additive.ofMul (s ⟨x, hxK⟩) := by
        have hact : (RF.piBC (RF.piB y)) • Additive.ofMul (s ⟨x, hxK⟩)
            = Additive.ofMul (⟨RF.mbSec (RF.piBC (RF.piB y)) * (s ⟨x, hxK⟩).1
                * (RF.mbSec (RF.piBC (RF.piB y)))⁻¹,
                RF.MB_normal.conj_mem _ (s ⟨x, hxK⟩).2 _⟩ : ↥RF.MB) := rfl
        rw [hact]
        congr 1
        apply Subtype.ext
        rw [hs]
        show RF.piB (y * x * y⁻¹)
          = RF.mbSec (RF.piBC (RF.piB y)) * (s ⟨x, hxK⟩).1
              * (RF.mbSec (RF.piBC (RF.piB y)))⁻¹
        rw [hs, map_mul, map_mul, map_inv]
        exact (RF.MB_conj_eq (RF.mbSec_spec (RF.piBC (RF.piB y)))
          ⟨RF.piB x, hmem ⟨x, hxK⟩⟩).symm
      rw [hconj, hinv]
      have hkx : s ⟨x, hxK⟩ = s k := congrArg s (Subtype.ext hkeq.symm)
      rw [hkx]; exact hkker
    have hidx : (X.subgroupOf Blk.K).index = 2 := by
      have hcm : X.subgroupOf Blk.K = φ.ker := by
        rw [hXdef, Subgroup.subgroupOf,
          Subgroup.comap_map_eq_self_of_injective Blk.K.subtype_injective]
      show Nat.card (↥Blk.K ⧸ (X.subgroupOf Blk.K)) = 2
      rw [hcm, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφsurj).toEquiv]
      simp
    exact absurd ⟨X, hXnormal, hRX, hXK, hidx⟩ (lemma_7_1_dual Blk)
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Subtype.ext ((hzero x.val x.2).trans (hzero y.val y.2).symm)⟩,
    ⟨⟨0, smul_zero⟩⟩⟩

omit [TopologicalSpace Y] [DiscreteTopology Y] in
/-- **Nonemptiness of the `G_ℚ₂` `B`-lift fibre**: every lower boundary lift `ρ : G_ℚ₂ ↠ C`
lifts to a continuous homomorphism through `π_{BC}`.  The extension obstruction lives in
`#H²(G_ℚ₂, M_B) = 1` (B6 Euler characteristic + `card_fixedPts_MB_dual`), so the factor set of a
continuous set-section is a coboundary and the correction is a genuine lift. -/
private theorem RecursionFrame.liftsOver_nonempty_local [LiteratureInputs]
    [CompactSpace AbsGalQ2] [TotallyDisconnectedSpace AbsGalQ2] [IsTopologicalGroup AbsGalQ2]
    (RF : RecursionFrame T Blk) (b : ContinuousMonoidHom AbsGalQ2 ↥boundarySubgroup)
    (F : BoundaryFrame H E) (ρ : BoundaryLifts b F RF.TC) :
    Nonempty (RF.LiftsOver b F ρ) := by
  classical
  haveI hMBn : RF.MB.Normal := RF.MB_normal
  set ρc := ρ.1.1 with hρcdef
  letI : CommGroup ↥RF.MB := RF.mbCommGroup
  letI : TopologicalSpace (Additive ↥RF.MB) := (inferInstance : TopologicalSpace ↥RF.MB)
  haveI : DiscreteTopology (Additive ↥RF.MB) :=
    ⟨(inferInstance : DiscreteTopology ↥RF.MB).eq_bot⟩
  haveI : Finite (Additive ↥RF.MB) := (inferInstance : Finite ↥RF.MB)
  letI actC : DistribMulAction RF.YC (Additive ↥RF.MB) := RF.mbConjActC
  letI actG : DistribMulAction AbsGalQ2 (Additive ↥RF.MB) :=
    DistribMulAction.compHom (Additive ↥RF.MB) ρc.toMonoidHom
  have hcomp : ∀ (γ : AbsGalQ2) (a : Additive ↥RF.MB), γ • a = ρc γ • a := fun _ _ => rfl
  haveI : ContinuousSMul AbsGalQ2 (Additive ↥RF.MB) := by
    constructor
    have hfac : (fun p : AbsGalQ2 × Additive ↥RF.MB => p.1 • p.2)
        = (fun cq : RF.YC × ↥RF.MB =>
            Additive.ofMul (⟨RF.mbSec cq.1 * cq.2.1 * (RF.mbSec cq.1)⁻¹,
              hMBn.conj_mem _ cq.2.2 _⟩ : ↥RF.MB))
          ∘ (fun p : AbsGalQ2 × Additive ↥RF.MB => (ρc p.1, Additive.toMul p.2)) := by
      funext p; rfl
    rw [hfac]
    exact continuous_of_discreteTopology.comp
      ((ρc.continuous_toFun.comp continuous_fst).prodMk continuous_snd)
  have hA₂ : ∀ a : Additive ↥RF.MB, a + a = 0 := RF.MB_add_self
  have hfix : Nat.card (fixedPts RF.YC (ElemDual (Additive ↥RF.MB))) = 1 :=
    RF.card_fixedPts_MB_dual
  -- **Nonemptiness**: `#H²(G_ℚ₂, M_B) = 1` kills the lift obstruction (extension splitting).
  haveI : IsTopologicalAddGroup (Additive ↥RF.MB) :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  -- a continuous set-section of `Y_B ↠ Y_C` under the lower map
  set sρ : AbsGalQ2 → RF.YB := fun γ => RF.mbSec (ρc γ) with hsρdef
  have hsρ_cont : Continuous sρ :=
    (continuous_of_discreteTopology (f := RF.mbSec)).comp ρc.continuous_toFun
  have hsρ_mk : ∀ γ, RF.piBC (sρ γ) = ρc γ := fun γ => RF.mbSec_spec _
  -- the action = conjugation by the section value
  have hsmul_s : ∀ (γ : AbsGalQ2) (a : Additive ↥RF.MB),
      γ • a = Additive.ofMul (⟨sρ γ * (Additive.toMul a).1 * (sρ γ)⁻¹,
          hMBn.conj_mem _ (Additive.toMul a).2 _⟩ : ↥RF.MB) := fun γ a => rfl
  -- the factor set `c(γ,δ) = sρ γ · sρ δ · sρ(γδ)⁻¹ ∈ M_B`
  have hc_mem : ∀ p : AbsGalQ2 × AbsGalQ2,
      sρ p.1 * sρ p.2 * (sρ (p.1 * p.2))⁻¹ ∈ RF.MB := by
    intro p
    rw [← RF.ker_piBC]
    exact MonoidHom.mem_ker.mpr (by
      rw [map_mul, map_mul, map_inv, hsρ_mk, hsρ_mk, hsρ_mk, ← map_mul, mul_inv_cancel])
  set c : AbsGalQ2 × AbsGalQ2 → Additive ↥RF.MB :=
    fun p => Additive.ofMul ⟨sρ p.1 * sρ p.2 * (sρ (p.1 * p.2))⁻¹, hc_mem p⟩ with hcdef
  have hc_Z2 : c ∈ Z2 AbsGalQ2 (Additive ↥RF.MB) := by
    rw [mem_Z2_iff]
    refine ⟨?_, ?_⟩
    · have hg : Continuous (fun p : AbsGalQ2 × AbsGalQ2 =>
          sρ p.1 * sρ p.2 * (sρ (p.1 * p.2))⁻¹) :=
        (continuous_of_discreteTopology (f := fun t : RF.YB × RF.YB × RF.YB =>
            t.1 * t.2.1 * t.2.2⁻¹)).comp
          ((hsρ_cont.comp continuous_fst).prodMk ((hsρ_cont.comp continuous_snd).prodMk
            (hsρ_cont.comp (continuous_fst.mul continuous_snd))))
      exact hg.subtype_mk _
    · intro x y z
      rw [hsmul_s x (c (y, z))]
      apply Additive.toMul.injective
      show (⟨sρ x * (sρ y * sρ z * (sρ (y * z))⁻¹) * (sρ x)⁻¹, _⟩ : ↥RF.MB)
          * ⟨sρ x * sρ (y * z) * (sρ (x * (y * z)))⁻¹, _⟩
        = ⟨sρ (x * y) * sρ z * (sρ ((x * y) * z))⁻¹, _⟩
          * ⟨sρ x * sρ y * (sρ (x * y))⁻¹, _⟩
      rw [mul_comm (⟨sρ (x * y) * sρ z * (sρ ((x * y) * z))⁻¹, _⟩ : ↥RF.MB) _]
      apply Subtype.ext
      show sρ x * (sρ y * sρ z * (sρ (y * z))⁻¹) * (sρ x)⁻¹
          * (sρ x * sρ (y * z) * (sρ (x * (y * z)))⁻¹)
        = sρ x * sρ y * (sρ (x * y))⁻¹ * (sρ (x * y) * sρ z * (sρ ((x * y) * z))⁻¹)
      rw [mul_assoc x y z]; group
  -- `#H² = 1` ⟹ `c` is a coboundary
  have hH2 : Nat.card (H2 AbsGalQ2 (Additive ↥RF.MB)) = 1 :=
    (card_H2_eq_fixedPts ρ.1.2 hcomp hA₂).trans hfix
  haveI : Subsingleton (H2 AbsGalQ2 (Additive ↥RF.MB)) :=
    (Nat.card_eq_one_iff_unique.mp hH2).1
  have hcB2 : c ∈ B2 AbsGalQ2 (Additive ↥RF.MB) := by
    have h0 : H2mk AbsGalQ2 (Additive ↥RF.MB) ⟨c, hc_Z2⟩ = 0 := Subsingleton.elim _ _
    exact AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.eq_zero_iff _).mp h0)
  obtain ⟨ψ, hψc, hψ⟩ := hcB2
  -- the lift `f γ = (toMul (ψ γ))⁻¹ · sρ γ`
  set ψ' : AbsGalQ2 → RF.YB := fun γ => (Additive.toMul (ψ γ)).1 with hψ'def
  have hψ'mem : ∀ γ, ψ' γ ∈ RF.MB := fun γ => (Additive.toMul (ψ γ)).2
  -- read off the coboundary identity in `Y_B` (the `toMul`/`.1` reductions are defeq)
  have hrel : ∀ x y : AbsGalQ2,
      sρ x * ψ' y * (sρ x)⁻¹ * (ψ' (x * y))⁻¹ * ψ' x = sρ x * sρ y * (sρ (x * y))⁻¹ := by
    intro x y
    have hxy_eq : x • ψ y - ψ (x * y) + ψ x = c (x, y) := congrFun hψ (x, y)
    rw [hsmul_s x (ψ y)] at hxy_eq
    have hxy := congrArg (fun a : Additive ↥RF.MB => (Additive.toMul a).1) hxy_eq
    simpa [hcdef, hψ'def, div_eq_mul_inv, mul_assoc] using hxy
  refine ⟨⟨MonoidHom.mk' (fun γ => (ψ' γ)⁻¹ * sρ γ) (fun x y => ?_), ?_⟩, ?_⟩
  · -- homomorphism: from `hrel` + `ψ'x, ψ'(xy) ∈ M_B` commuting
    have hcm : Commute (ψ' (x * y)) (ψ' x) := RF.MB_mul_comm _ (hψ'mem (x * y)) _ (hψ'mem x)
    show (ψ' (x * y))⁻¹ * sρ (x * y) = (ψ' x)⁻¹ * sρ x * ((ψ' y)⁻¹ * sρ y)
    have hs_xy : sρ (x * y) = (ψ' x)⁻¹ * ψ' (x * y) * sρ x * (ψ' y)⁻¹ * sρ y := by
      have e : sρ (x * y)
          = (sρ x * ψ' y * (sρ x)⁻¹ * (ψ' (x * y))⁻¹ * ψ' x)⁻¹ * (sρ x * sρ y) := by
        rw [hrel x y]; group
      rw [e]; group
    rw [hs_xy]
    rw [show (ψ' (x * y))⁻¹ * ((ψ' x)⁻¹ * ψ' (x * y) * sρ x * (ψ' y)⁻¹ * sρ y)
        = ((ψ' (x * y))⁻¹ * (ψ' x)⁻¹ * ψ' (x * y)) * (sρ x * (ψ' y)⁻¹ * sρ y) from by
          group,
      show (ψ' (x * y))⁻¹ * (ψ' x)⁻¹ * ψ' (x * y) = (ψ' x)⁻¹ from by
        rw [mul_assoc, (hcm.symm.inv_left).eq, ← mul_assoc, inv_mul_cancel, one_mul]]
    group
  · -- continuity
    have hψ'cont : Continuous ψ' :=
      (continuous_of_discreteTopology
        (f := fun a : Additive ↥RF.MB => (Additive.toMul a).1)).comp hψc
    exact (continuous_of_discreteTopology (f := fun p : RF.YB × RF.YB => p.1⁻¹ * p.2)).comp
      (hψ'cont.prodMk hsρ_cont)
  · -- over `ρ`
    intro γ
    show RF.piBC ((ψ' γ)⁻¹ * sρ γ) = ρc γ
    rw [map_mul, map_inv, MonoidHom.mem_ker.mp (RF.ker_piBC ▸ hψ'mem γ), inv_one, one_mul,
      hsρ_mk]

omit [TopologicalSpace Y] [DiscreteTopology Y] in
/-- **The `Z¹`-torsor count** given a base lift: `#LiftsOver(ρ) = |M_B|²`.  Translating by a fixed
lift `f₀` identifies the fibre with `Z¹_cont(G_ℚ₂, M_B)`, whose cardinality is `|M_B|² · #fixedPts`
(`card_Z1_eq`, B7) with `#fixedPts = 1` (`card_fixedPts_MB_dual`). -/
private theorem RecursionFrame.liftsOver_card_local_of_nonempty [LiteratureInputs]
    [CompactSpace AbsGalQ2] [TotallyDisconnectedSpace AbsGalQ2] [IsTopologicalGroup AbsGalQ2]
    (RF : RecursionFrame T Blk) (b : ContinuousMonoidHom AbsGalQ2 ↥boundarySubgroup)
    (F : BoundaryFrame H E) (ρ : BoundaryLifts b F RF.TC)
    (hne : Nonempty (RF.LiftsOver b F ρ)) :
    Nat.card (RF.LiftsOver b F ρ) = (Nat.card ↥RF.MB) ^ 2 := by
  classical
  haveI hMBn : RF.MB.Normal := RF.MB_normal
  set ρc := ρ.1.1 with hρcdef
  letI : CommGroup ↥RF.MB := RF.mbCommGroup
  letI : TopologicalSpace (Additive ↥RF.MB) := (inferInstance : TopologicalSpace ↥RF.MB)
  haveI : DiscreteTopology (Additive ↥RF.MB) :=
    ⟨(inferInstance : DiscreteTopology ↥RF.MB).eq_bot⟩
  haveI : Finite (Additive ↥RF.MB) := (inferInstance : Finite ↥RF.MB)
  letI actC : DistribMulAction RF.YC (Additive ↥RF.MB) := RF.mbConjActC
  letI actG : DistribMulAction AbsGalQ2 (Additive ↥RF.MB) :=
    DistribMulAction.compHom (Additive ↥RF.MB) ρc.toMonoidHom
  have hcomp : ∀ (γ : AbsGalQ2) (a : Additive ↥RF.MB), γ • a = ρc γ • a := fun _ _ => rfl
  haveI : ContinuousSMul AbsGalQ2 (Additive ↥RF.MB) := by
    constructor
    have hfac : (fun p : AbsGalQ2 × Additive ↥RF.MB => p.1 • p.2)
        = (fun cq : RF.YC × ↥RF.MB =>
            Additive.ofMul (⟨RF.mbSec cq.1 * cq.2.1 * (RF.mbSec cq.1)⁻¹,
              hMBn.conj_mem _ cq.2.2 _⟩ : ↥RF.MB))
          ∘ (fun p : AbsGalQ2 × Additive ↥RF.MB => (ρc p.1, Additive.toMul p.2)) := by
      funext p; rfl
    rw [hfac]
    exact continuous_of_discreteTopology.comp
      ((ρc.continuous_toFun.comp continuous_fst).prodMk continuous_snd)
  have hA₂ : ∀ a : Additive ↥RF.MB, a + a = 0 := RF.MB_add_self
  -- Step 3: `#Z¹ = |M_B|² · #fixedPts` (`card_Z1_eq`, B7 Euler char)
  have key := card_Z1_eq ρ.1.2 hcomp hA₂
  -- Step 4: `#fixedPts = 1` ⟵ `lemma_7_1_dual` (the `(M^∨)^C = 0` group theory, std-3)
  have hfix : Nat.card (fixedPts RF.YC (ElemDual (Additive ↥RF.MB))) = 1 :=
    RF.card_fixedPts_MB_dual
  -- Step 2: the `Z¹`-torsor bridge (source-generic once a base lift `f₀` exists)
  have htorsor : Nat.card (RF.LiftsOver b F ρ)
      = Nat.card (Z1 AbsGalQ2 (Additive ↥RF.MB)) := by
    obtain ⟨f₀⟩ := hne
    -- the `G_ℚ₂`-action on `M_B` is conjugation by the lift `f₀ γ` of `ρ γ`
    have hsmul : ∀ (γ : AbsGalQ2) (a : Additive ↥RF.MB),
        γ • a = Additive.ofMul (⟨f₀.1 γ * (Additive.toMul a).1 * (f₀.1 γ)⁻¹,
              hMBn.conj_mem _ (Additive.toMul a).2 _⟩ : ↥RF.MB) := by
      intro γ a
      rw [hcomp]
      apply Additive.toMul.injective; apply Subtype.ext
      show RF.mbSec (ρc γ) * (Additive.toMul a).1 * (RF.mbSec (ρc γ))⁻¹
        = f₀.1 γ * (Additive.toMul a).1 * (f₀.1 γ)⁻¹
      exact RF.MB_conj_eq (by rw [RF.mbSec_spec, f₀.2 γ]) (Additive.toMul a)
    have hmemf : ∀ (f : RF.LiftsOver b F ρ) (γ : AbsGalQ2),
        f.1 γ * (f₀.1 γ)⁻¹ ∈ RF.MB := by
      intro f γ
      rw [← RF.ker_piBC]
      exact MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, f.2 γ, f₀.2 γ, mul_inv_cancel])
    refine Nat.card_congr
      { toFun := fun f => ⟨fun γ => Additive.ofMul ⟨f.1 γ * (f₀.1 γ)⁻¹, hmemf f γ⟩, ?_⟩
        invFun := fun c => ⟨⟨MonoidHom.mk'
            (fun γ => (Additive.toMul (c.1 γ)).1 * f₀.1 γ) ?_, ?_⟩, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · -- forward lands in `Z¹`
      rw [mem_Z1_iff]
      refine ⟨?_, ?_⟩
      · have hg : Continuous (fun γ : AbsGalQ2 => f.1 γ * (f₀.1 γ)⁻¹) :=
          (continuous_of_discreteTopology (f := fun p : RF.YB × RF.YB => p.1 * p.2⁻¹)).comp
            (f.1.continuous_toFun.prodMk f₀.1.continuous_toFun)
        exact hg.subtype_mk (hmemf f)
      · intro g s
        rw [hsmul g (Additive.ofMul ⟨f.1 s * (f₀.1 s)⁻¹, hmemf f s⟩)]
        apply Additive.toMul.injective; apply Subtype.ext
        show f.1 (g * s) * (f₀.1 (g * s))⁻¹
          = f.1 g * (f₀.1 g)⁻¹ * (f₀.1 g * (f.1 s * (f₀.1 s)⁻¹) * (f₀.1 g)⁻¹)
        rw [map_mul, map_mul]; group
    · -- inverse is a hom
      intro g h
      show (Additive.toMul (c.1 (g * h))).1 * f₀.1 (g * h)
        = (Additive.toMul (c.1 g)).1 * f₀.1 g * ((Additive.toMul (c.1 h)).1 * f₀.1 h)
      rw [(mem_Z1_iff.mp c.2).2 g h, map_mul, hsmul g (c.1 h)]
      show (Additive.toMul (c.1 g)).1 * (f₀.1 g * (Additive.toMul (c.1 h)).1 * (f₀.1 g)⁻¹)
          * (f₀.1 g * f₀.1 h) = _
      group
    · -- inverse is continuous
      exact (continuous_of_discreteTopology
          (f := fun p : Additive ↥RF.MB × RF.YB => (Additive.toMul p.1).1 * p.2)).comp
        ((mem_Z1_iff.mp c.2).1.prodMk f₀.1.continuous_toFun)
    · -- inverse lands over `ρ`
      intro γ
      show RF.piBC ((Additive.toMul (c.1 γ)).1 * f₀.1 γ) = ρc γ
      have hcker : RF.piBC ((Additive.toMul (c.1 γ)).1) = 1 := by
        have hmem : ((Additive.toMul (c.1 γ)).1 : RF.YB) ∈ RF.piBC.ker := by
          rw [RF.ker_piBC]
          exact (Additive.toMul (c.1 γ)).2
        exact MonoidHom.mem_ker.mp hmem
      rw [map_mul, hcker, one_mul, f₀.2 γ]
    · -- left inverse
      intro f
      apply Subtype.ext; apply ContinuousMonoidHom.ext; intro γ
      show f.1 γ * (f₀.1 γ)⁻¹ * f₀.1 γ = f.1 γ
      group
    · -- right inverse
      intro c
      apply Subtype.ext; funext γ
      show Additive.ofMul (⟨(Additive.toMul (c.1 γ)).1 * f₀.1 γ * (f₀.1 γ)⁻¹, _⟩
          : ↥RF.MB) = c.1 γ
      exact congrArg Additive.ofMul
        (show (⟨(Additive.toMul (c.1 γ)).1 * f₀.1 γ * (f₀.1 γ)⁻¹, _⟩ : ↥RF.MB)
          = Additive.toMul (c.1 γ) from Subtype.ext (by group))
  rw [htorsor, key, hfix, mul_one]
  rfl

end MBModulePack

end SectionEight

/-- **`hmult` for `G_ℚ₂`** (the `M`-stage multiplicity): `#LiftsOver(ρ) = |M_B|²` over every
lower boundary lift `ρ` of the `C`-stage target. -/
theorem SectionEight.RecursionFrame.liftsOver_card_local [LiteratureInputs]
    [CompactSpace AbsGalQ2] [TotallyDisconnectedSpace AbsGalQ2] [IsTopologicalGroup AbsGalQ2]
    {Y : Type} [Group Y] [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y]
    {T : MarkedTarget H E Y} {Blk : MinimalBlock T.LY} (RF : RecursionFrame T Blk)
    (b : ContinuousMonoidHom AbsGalQ2 ↥boundarySubgroup) (F : BoundaryFrame H E)
    (ρ : BoundaryLifts b F RF.TC) :
    Nat.card (RF.LiftsOver b F ρ) = (Nat.card ↥RF.MB) ^ 2 :=
  RF.liftsOver_card_local_of_nonempty b F ρ (RF.liftsOver_nonempty_local b F ρ)

end LocalCount

end GQ2
