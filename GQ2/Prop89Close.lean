/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using Claude Opus-4.8 and Fable-5
-/
module

public import GQ2.KeystoneDelta
public import GQ2.RStage.Local
public import GQ2.Half139Local
public import GQ2.HalfTorsorGammaA
public import GQ2.FinitelyGenerated
public import GQ2.Phase140.LIndep
public import GQ2.GaussZ.Reduction
public import GQ2.Phase140.Assembly
public import GQ2.RStage.GammaA
public import GQ2.Phase140.Local
public import GQ2.CardH2GammaA
public import GQ2.Phase140.GammaA
public import GQ2.MStageCountGammaA

@[expose] public section

/-!
# Proposition 8.9 at the concrete block frame

**Proposition 8.9 (closed exact-image recursion)**, relocated here from `SectionEight.lean`
(which cannot name `blockFrameImpl` — it sits above `BlockFrameImpl.lean` in the import
order).  Two interface choices are important:

* **Per-`λ` phase family** — the paper's (134) classes `Δ_{χ,κ}` carry the scalar-pushout
  class `κ = κ_λ` of the `λ`-cover, so the family is
  `phase : (l : DR) → l ≠ zeroDR → DT → CentralCover YC` (the shared-family draft form was
  a transcription deviation; it would force an unproven `zBC`-l-independence).
* **Concrete block frame + hypothesis ledger** — the statement is at
  `RF := blockFrameImpl T Blk hE2` (the only intended consumer: SectionNine's inductive
  branch at `blockFrame`/`blockEnrichment`; general-`RF` (136) is not provable
  — no axioms tie a bare frame's `DR`/`zR`/`mB` to obstruction theory).  The hypotheses are
  explicit: `hE2`, `hfgF` (**B1**), `hheadA`/`hheadF` (§9 boundary data),
  `hsimple`/`hVne`/`hnt` (the block's chief-factor structure; `hnt` = `SectionNine.blockHnt`;
  faithfulness is NOT block-derivable, and only `hnt` was consumed), `hG0indep` (c3-G0's
  `gaussSum_qbar_l_indep_*` at the block's tame package).
* The conclusion includes `0 < Nat.card DT`, witnessed by `0 ∈ (T^∨)^C`.

## Assembly

The witness assembly: the `hex`-split (`¬hex`: `DT := PUnit`, vacuous (137)–(140), only the
two (136) stages live), the shared `DT := (T^∨)^C` at a reference `λ₀` (definitionally
`λ`-independent — `radData`'s `T`/`hT` are the literal frame fields), the `dite`-phase
family with its `dif_pos`-reduction (`phaseFamily_pos`), the shared `μ = #V·μ₀` value
(`muZero`, read at `λ₀` and transported per-`λ` by `tcocycle_card_l_indep`), and the two
`prop_8_9_aux` splices.  `hRK`/`hR2` are discharged internally (`lemma_7_2` at
`π := T.piY`, `cH := F.alpha` — the plan-doc ledger), `hfgA`/`hscalar` internally
(`gammaA_topologicallyFinitelyGenerated`, `lemma_8_2_*`); `hnt` is a hypothesis (the
block's `nontrivial_action`, via `SectionNine.blockHnt`).

Input bundles: **local** = `RStageLocal.stageR136_local` + `half139_local` +
`phase140_local`; **`Γ_A`** = `CardH2GammaA.stageR136_gammaA` +
`half139_gammaA` (below: `lemma_8_6_gammaA` + `liftsOver_card_gammaA`
through `half139_via_radData`) + the four residues (`hsep_gammaA` /
`hpartial_gammaA` / `hZcard_gammaA` / `tcocycle_card_gammaA`) through the source-generic
`phase140_from_residues`.

The explicit literature-input dependencies of `prop_8_9` are B6
`LiteratureInputs.tateDualityAt` and B7 `absGalQ2_localEulerCharacteristic`; its `#print axioms`
output is std-3, and the field footprint is leaner than the App. D budget because B9 never enters
this proof.  One elaboration detail is worth preserving: `simpa … using` fails the cross-`λ`
`TCharC` definitional-equality close, while `simp only […]` followed by a bare `exact` works.
-/

namespace GQ2

namespace SectionEight

open SectionSeven AffineTLift CentralObstruction ContCoh LocalLiftingDuality FoxH
open scoped Classical

variable {H E : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
  [CommGroup E] [TopologicalSpace E] [DiscreteTopology E] [Finite E]

/-! ## The shared witness data: descent unpacking, phase family, `μ₀` -/

section PhaseWitness

variable {Y : Type} [Group Y] [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y]
  {T : MarkedTarget H E Y} {Blk : SectionSeven.MinimalBlock T.LY} {RF : RecursionFrame T Blk}

/-- **The (140) zero-edge unpacking**: the `RecursionInputs.phase140` hypothesis *is* the
descent condition of the assembled per-`λ` datum (`Enrichment.radData_noDescent_iff` is
`Iff.rfl`), so it unpacks verbatim to an `AffineTLift.Descent`. -/
noncomputable def descentOf (En : RF.Enrichment) (l : RF.DR) (h : l ≠ RF.zeroDR)
    (hN : ∃ N : Subgroup (RF.scalarCover l h).cover, N.Normal ∧
      N.map (RF.scalarCover l h).p = RF.TBsub ∧ (RF.scalarCover l h).z ∉ N) :
    Descent (En.radData l h) :=
  ⟨hN.choose, hN.choose_spec.1, hN.choose_spec.2.1, hN.choose_spec.2.2⟩

/-- The zero-cocycle (split) double cover `𝔽₂ × C₀`: the junk value of the phase family off
the zero-edge locus.  (140)'s hypothesis restricts attention to the locus, so this value is
never inspected. -/
noncomputable def trivialPhaseCover (C0 : Type) [Group C0] [Finite C0] : CentralCover C0 :=
  centralCoverOfCocycle (fun _ => (0 : ZMod 2)) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

/-- **The shared per-`λ` phase family** (the paper's `Δ_{ζ,κ_λ}`-covers, (134)): on the
zero-edge locus, the `phaseChi`-cover through the unpacked descent; off it, the trivial
cover.  The phase index `ζ` is typed at a reference `(l₀, h₀)`: `TCharC (En.radData l h)`
is **definitionally** `(l,h)`-independent (`radData`'s `T`/`hT` are the literal frame
fields `RF.TBsub`/`RF.TBsub_normal` — plan §1A), so the same `ζ` is accepted at every `λ`. -/
noncomputable def phaseFamily (En : RF.Enrichment) (l₀ : RF.DR) (h₀ : l₀ ≠ RF.zeroDR)
    (l : RF.DR) (h : l ≠ RF.zeroDR) (ζ : ↥(TCharC (En.radData l₀ h₀))) :
    CentralCover RF.YC :=
  if hN : ∃ N : Subgroup (RF.scalarCover l h).cover, N.Normal ∧
      N.map (RF.scalarCover l h).p = RF.TBsub ∧ (RF.scalarCover l h).z ∉ N then
    phaseChi En l h (descentOf En l h hN) ζ
  else
    trivialPhaseCover RF.YC

omit [TopologicalSpace H] [DiscreteTopology H] [Finite H] [TopologicalSpace E]
  [DiscreteTopology E] [Finite E] [TopologicalSpace Y] [DiscreteTopology Y] in
/-- The `dif_pos`-reduction of the phase family on the zero-edge locus (the pre-analyzed
elaboration risk (b) of the row: the rewrite is proof-irrelevant in the stored descent
witness, since `descentOf` consumes whichever proof the caller holds). -/
theorem phaseFamily_pos (En : RF.Enrichment) (l₀ : RF.DR) (h₀ : l₀ ≠ RF.zeroDR)
    (l : RF.DR) (h : l ≠ RF.zeroDR)
    (hN : ∃ N : Subgroup (RF.scalarCover l h).cover, N.Normal ∧
      N.map (RF.scalarCover l h).p = RF.TBsub ∧ (RF.scalarCover l h).z ∉ N)
    (ζ : ↥(TCharC (En.radData l₀ h₀))) :
    phaseFamily En l₀ h₀ l h ζ = phaseChi En l h (descentOf En l h hN) ζ :=
  dif_pos hN

/-- **The shared `T`-cocycle count `μ₀`** (the paper's `#Z¹(T_B)`, (132)), read at the
reference `(l₀, h₀)`.  Frame-level (`radData`'s `T`/`M` are the literal `RF.TBsub`/`RF.MB`),
hence `(l,h)`-independent by `tcocycle_card_l_indep`; its per-`ρ` constancy and value are
the sources' `tcocycle_card_*` theorems (local ✓ e3; `Γ_A` = e6). -/
noncomputable def muZero (En : RF.Enrichment) (l₀ : RF.DR) (h₀ : l₀ ≠ RF.zeroDR) : ℕ :=
  Nat.card (Additive ↥(En.radData l₀ h₀).T) ^ 2
    * Nat.card (fixedPts (RF.YB ⧸ (En.radData l₀ h₀).M)
        (ElemDual (Additive ↥(En.radData l₀ h₀).T)))

end PhaseWitness

/-! ## The `Γ_A` (139) half count

The `half139_local` twin: both deep inputs are already banked — `lemma_8_6_gammaA`
(the Γ_A half-torsor proof, the word-side half-torsor count) and the §9 induction `M`-lift count
`liftsOver_card_gammaA` (`MStageCountGammaA`), the latter transported through the
`LiftsOver ↔ MLifts` bridge (`RadicalEdgeBridge.liftsOver_equiv`).  Wired through the
source-generic `half139_via_radData`. -/

section Half139GammaA

variable {Y : Type} [Group Y] [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y]
  {T : MarkedTarget H E Y} {Blk : SectionSeven.MinimalBlock T.LY}

omit [TopologicalSpace Y] [DiscreteTopology Y] in
/-- **`hlem86M` for `Γ_A`** — the source's Lemma 8.6 half-torsor count over every boundary
lift, for the radical datum `En.radData l h`, threading the `NoDescent` field hypothesis
(the `hlem86M_local` mirror; no `hfg` needed — `lemma_8_6_gammaA` is word-side). -/
theorem hlem86M_gammaA
    (RF : RecursionFrame T Blk) (b : ContinuousMonoidHom GammaA ↥boundarySubgroup)
    (F : BoundaryFrame H E) (En : RF.Enrichment)
    (l : RF.DR) (h : l ≠ RF.zeroDR)
    (hedge : ¬∃ N : Subgroup (RF.scalarCover l h).cover, N.Normal ∧
      N.map (RF.scalarCover l h).p = RF.TBsub ∧ (RF.scalarCover l h).z ∉ N)
    (ρ : BoundaryLifts b F RF.TC) :
    2 * Nat.card {f : MLifts (En.radData l h) (RF.rhoPrime b F (En.radData l h) rfl ρ) //
        f.Central}
      = Nat.card (MLifts (En.radData l h) (RF.rhoPrime b F (En.radData l h) rfl ρ)) :=
  lemma_8_6_gammaA (En.radData l h) hedge (RF.rhoPrime b F (En.radData l h) rfl ρ)
    (rhoPrime_surjective RF b F (En.radData l h) rfl ρ)

omit [TopologicalSpace Y] [DiscreteTopology Y] in
/-- **`hMcountM` for `Γ_A`** — the unrestricted `M`-lift count `#(M-lifts) = |M_B|²`: the
the §9 induction `LiftsOver` count transported through the `LiftsOver ↔ MLifts` bridge. -/
theorem hMcountM_gammaA
    (RF : RecursionFrame T Blk) (b : ContinuousMonoidHom GammaA ↥boundarySubgroup)
    (F : BoundaryFrame H E) (En : RF.Enrichment)
    (l : RF.DR) (h : l ≠ RF.zeroDR) (ρ : BoundaryLifts b F RF.TC) :
    Nat.card (MLifts (En.radData l h) (RF.rhoPrime b F (En.radData l h) rfl ρ))
      = (Nat.card ↥RF.MB) ^ 2 :=
  (Nat.card_congr (RF.liftsOver_equiv b F (En.radData l h) rfl ρ)).symm.trans
    (RF.liftsOver_card_gammaA b F ρ)

/-- **the Prop. 8.9 assembly result**: the (139) half count for `Γ_A`, in the exact shape of the
`RecursionInputs.half139` field (the `half139_local` twin). -/
theorem half139_gammaA
    (RF : RecursionFrame T Blk) (b : ContinuousMonoidHom GammaA ↥boundarySubgroup)
    (F : BoundaryFrame H E) (En : RF.Enrichment)
    (hfg : ∃ s : Finset GammaA, (Subgroup.closure (s : Set GammaA)).topologicalClosure = ⊤)
    (l : RF.DR) (h : l ≠ RF.zeroDR)
    (hedge : ¬∃ N : Subgroup (RF.scalarCover l h).cover, N.Normal ∧
      N.map (RF.scalarCover l h).p = RF.TBsub ∧ (RF.scalarCover l h).z ∉ N) :
    2 * RF.zBC b F l h = (Nat.card ↥RF.MB) ^ 2 * exactImageCount b F RF.TC :=
  half139_via_radData RF b F En l h hfg
    (hlem86M_gammaA RF b F En l h hedge) (hMcountM_gammaA RF b F En l h)

end Half139GammaA

/-! ## The source-generic layer (the SourceData seam, R30)

`prop_8_9` with the candidate slot abstracted: the source enters only through its boundary
map `b` and the supply obligations (the `GQ2.SourceData` field list — t.f.g.,
`#Hom(Γ,𝔽₂) = 8`, `#H²(Γ,𝔽₂) = 2`, the (136) stage, the Lemma 8.6 / `M`-lift leaves, the
four (140) residues, and the Gauss-`Z` residues at the shared `G0`).  The `G_ℚ₂` slot stays
pinned to `B` (`lemma_8_2_local`/`stageR136_local`/`half139_local`/`phase140_local`).  The
`Γ_A` capstone `prop_8_9` below is re-derived from this statement at the untouched `_gammaA`
supply lemmas; R32 instantiates the same statement at `sourceR` (`GQ2/SourceData.lean`
bundles the obligations). -/

section SourceGeneric

variable {Y : Type} [Group Y] [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y]
  {T : MarkedTarget H E Y} {Blk : SectionSeven.MinimalBlock T.LY}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [TotallyDisconnectedSpace Γ]

/-- **The (139) half count from the source leaves** (the SourceData seam): the exact
`RecursionInputs.half139` shape for an abstract source, from the source's Lemma 8.6
half-torsor obligation (`hlem86`, ⟦lem-radicaledge⟧ — `lemma_8_6_gammaA`'s ∀-shape) and its
`M`-lift count obligation (`hMcount`, props 5.15/5.16 — `liftsOver_card_gammaA`'s shape),
assembled through the source-generic `half139_via_radData` exactly as in the `Γ_A` trio
above. -/
theorem half139_of_leaves
    (RF : RecursionFrame T Blk) (b : ContinuousMonoidHom Γ ↥boundarySubgroup)
    (F : BoundaryFrame H E) (En : RF.Enrichment)
    (hfg : ∃ s : Finset Γ, (Subgroup.closure (s : Set Γ)).topologicalClosure = ⊤)
    (hlem86 : ∀ {Bg : Type} [Group Bg] [TopologicalSpace Bg] [DiscreteTopology Bg] [Finite Bg]
      (D : RadicalCoverData Bg), D.NoDescent →
      ∀ (ρ : ContinuousMonoidHom Γ (Bg ⧸ D.M)), Function.Surjective ρ →
        2 * Nat.card {f : MLifts D ρ // f.Central} = Nat.card (MLifts D ρ))
    (hMcount : ∀ ρ : BoundaryLifts b F RF.TC,
      Nat.card (RF.LiftsOver b F ρ) = (Nat.card ↥RF.MB) ^ 2)
    (l : RF.DR) (h : l ≠ RF.zeroDR)
    (hedge : ¬∃ N : Subgroup (RF.scalarCover l h).cover, N.Normal ∧
      N.map (RF.scalarCover l h).p = RF.TBsub ∧ (RF.scalarCover l h).z ∉ N) :
    2 * RF.zBC b F l h = (Nat.card ↥RF.MB) ^ 2 * exactImageCount b F RF.TC :=
  half139_via_radData RF b F En l h hfg
    (fun ρ => hlem86 (En.radData l h) hedge (RF.rhoPrime b F (En.radData l h) rfl ρ)
      (rhoPrime_surjective RF b F (En.radData l h) rfl ρ))
    (fun ρ => (Nat.card_congr (RF.liftsOver_equiv b F (En.radData l h) rfl ρ)).symm.trans
      (hMcount ρ))

end SourceGeneric

/-- **Proposition 8.9 over an abstract source** (the SourceData seam): `prop_8_9` with the
candidate slot abstracted over `(Γ, b)` and the supply obligations taken as hypotheses, in
the exact shapes of the `_gammaA` supply lemmas (see the section docstring above).  Proof =
the Prop. 8.9 assembly verbatim, with each `_gammaA` citation replaced by the corresponding
obligation. -/
theorem prop_8_9_of_source [LiteratureInputs] (B : BoundaryMaps) {Y : Type} [Group Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [Finite Y] (T : MarkedTarget H E Y)
    (Blk : SectionSeven.MinimalBlock T.LY) (hE2 : ∀ e : E, e ^ 2 = 1)
    (En : (blockFrameImpl T Blk hE2).Enrichment) (F : BoundaryFrame H E)
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
    [DistribMulAction Γ (ZMod 2)] [ContinuousSMul Γ (ZMod 2)]
    (b : ContinuousMonoidHom Γ ↥boundarySubgroup)
    [CompactSpace AbsGalQ2] [TotallyDisconnectedSpace AbsGalQ2] [IsTopologicalGroup AbsGalQ2]
    (htriv : ∀ (γ : Γ) (m : ZMod 2), γ • m = m)
    (hfgS : ∃ s : Finset Γ, (Subgroup.closure (s : Set Γ)).topologicalClosure = ⊤)
    (hscalarS : Nat.card (ContinuousMonoidHom Γ (Multiplicative (ZMod 2))) = 8)
    (hH2S : Nat.card (H2 Γ (ZMod 2)) = 2)
    (hstageS : (∀ r ∈ Blk.frattiniK, ∀ k ∈ Blk.K, r * k = k * r) →
      (∀ r ∈ Blk.frattiniK, r * r = 1) →
      (Nat.card (blockFrameImpl T Blk hE2).DR : ℤ) * exactImageCount b F T
        = (blockFrameImpl T Blk hE2).zR * ∑ᶠ l : (blockFrameImpl T Blk hE2).DR,
            (2 * ((blockFrameImpl T Blk hE2).mB b F l : ℤ)
              - exactImageCount b F (blockFrameImpl T Blk hE2).TB))
    (hlem86S : ∀ {Bg : Type} [Group Bg] [TopologicalSpace Bg] [DiscreteTopology Bg] [Finite Bg]
      (D : RadicalCoverData Bg), D.NoDescent →
      ∀ (ρ : ContinuousMonoidHom Γ (Bg ⧸ D.M)), Function.Surjective ρ →
        2 * Nat.card {f : MLifts D ρ // f.Central} = Nat.card (MLifts D ρ))
    (hMcountS : ∀ ρ : BoundaryLifts b F (blockFrameImpl T Blk hE2).TC,
      Nat.card ((blockFrameImpl T Blk hE2).LiftsOver b F ρ)
        = (Nat.card ↥(blockFrameImpl T Blk hE2).MB) ^ 2)
    (htcocS : ∀ (l : (blockFrameImpl T Blk hE2).DR)
      (h : l ≠ (blockFrameImpl T Blk hE2).zeroDR)
      (ρ : BoundaryLifts b F (blockFrameImpl T Blk hE2).TC),
      Nat.card (TCocycle (En.radData l h)
          ((blockFrameImpl T Blk hE2).rhoPrime b F (En.radData l h) rfl ρ))
        = Nat.card (Additive ↥(En.radData l h).T) ^ 2
          * Nat.card (fixedPts ((blockFrameImpl T Blk hE2).YB ⧸ (En.radData l h).M)
              (ElemDual (Additive ↥(En.radData l h).T))))
    (hsepS : ∀ (l : (blockFrameImpl T Blk hE2).DR)
      (h : l ≠ (blockFrameImpl T Blk hE2).zeroDR) (Dsc : Descent (En.radData l h))
      (ρ : BoundaryLifts b F (blockFrameImpl T Blk hE2).TC)
      (c : VCocycle (En.descData l h)
        ((blockFrameImpl T Blk hE2).rhoPrime b F (En.radData l h) rfl ρ)),
      (∀ χ : ↥(TCharC (En.radData l h)),
        betaChi (descSections En l h Dsc) (descSigma_spec En l h Dsc) χ c = 0) →
        TLiftable (descSigma_spec En l h Dsc) c)
    (hpartialS : ∀ (l : (blockFrameImpl T Blk hE2).DR)
      (h : l ≠ (blockFrameImpl T Blk hE2).zeroDR) (Dsc : Descent (En.radData l h))
      (ρ : BoundaryLifts b F (blockFrameImpl T Blk hE2).TC)
      (χ : ↥(TCharC (En.radData l h))), χ ≠ 0 →
      ∃ c : VCocycle (En.descData l h)
        ((blockFrameImpl T Blk hE2).rhoPrime b F (En.radData l h) rfl ρ),
        betaChi (descSections En l h Dsc) (descSigma_spec En l h Dsc) χ c
          ≠ betaChi (descSections En l h Dsc) (descSigma_spec En l h Dsc) χ
              (0 : VCocycle (En.descData l h)
                ((blockFrameImpl T Blk hE2).rhoPrime b F (En.radData l h) rfl ρ)))
    (hZcardS : ∀ (l : (blockFrameImpl T Blk hE2).DR)
      (h : l ≠ (blockFrameImpl T Blk hE2).zeroDR)
      (ρ : BoundaryLifts b F (blockFrameImpl T Blk hE2).TC),
      Nat.card (VCocycle (En.descData l h)
          ((blockFrameImpl T Blk hE2).rhoPrime b F (En.radData l h) rfl ρ))
        = Nat.card En.Vmod * Nat.card En.Vmod)
    (hfgF : ∃ s : Finset AbsGalQ2, (Subgroup.closure (s : Set AbsGalQ2)).topologicalClosure = ⊤)
    (hheadS : Function.Surjective (fun γ : Γ => (F.frameMap (b γ)).1))
    (hheadF : Function.Surjective (fun γ : AbsGalQ2 => (F.frameMap (B.bF γ)).1))
    (hsimple : ∀ W : AddSubgroup En.Vmod,
      (∀ g : (blockFrameImpl T Blk hE2).YC, ∀ w ∈ W, g • w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hVne : ∃ v : En.Vmod, v ≠ 0)
    (hnt : ∃ (g : (blockFrameImpl T Blk hE2).YC) (v : En.Vmod), g • v ≠ v)
    (G0 : ℤ)
    (hGaussZS : ∀ (l : (blockFrameImpl T Blk hE2).DR)
      (h : l ≠ (blockFrameImpl T Blk hE2).zeroDR), GaussZResidue b F En l h G0)
    (hGaussZF : ∀ (l : (blockFrameImpl T Blk hE2).DR)
      (h : l ≠ (blockFrameImpl T Blk hE2).zeroDR), GaussZResidue B.bF F En l h G0) :
    ∃ (μ : ℕ) (G0' : ℤ) (DT : Type) (_ : Fintype DT)
      (phase : (l : (blockFrameImpl T Blk hE2).DR) →
        l ≠ (blockFrameImpl T Blk hE2).zeroDR → DT →
          CentralCover (blockFrameImpl T Blk hE2).YC),
      0 < Nat.card DT ∧
        ClosedRecursion (blockFrameImpl T Blk hE2) b F μ G0' DT phase ∧
          ClosedRecursion (blockFrameImpl T Blk hE2) B.bF F μ G0' DT phase := by
  classical
  -- the block's R-layer facts, discharged internally (source-independent: `lemma_7_2` at
  -- `π := T.piY`, `cH := F.alpha`)
  obtain ⟨hRK, hR2, -⟩ :=
    lemma_7_2 T.piY T.piY_surjective T.ker_piY F.alpha F.alpha_surjective Blk
  by_cases hex : ∃ l : (blockFrameImpl T Blk hE2).DR, l ≠ (blockFrameImpl T Blk hE2).zeroDR
  · -- some `λ ≠ 0` exists: share `DT := (T^∨)^C`, read at a reference `λ₀`
    obtain ⟨l₀, h₀⟩ := hex
    haveI : Fintype ↥(TCharC (En.radData l₀ h₀)) := Fintype.ofFinite _
    refine ⟨Nat.card En.Vmod * muZero En l₀ h₀, G0, ↥(TCharC (En.radData l₀ h₀)),
      inferInstance, phaseFamily En l₀ h₀, card_TCharC_pos En l₀ h₀, ?_, ?_⟩
    · -- the source recursion
      refine prop_8_9_aux _ hfgS b F hscalarS hheadS _ _ _ _ ?_
      refine ⟨hstageS hRK hR2, fun l h hedge => ?_, fun l h hN => ?_⟩
      · exact half139_of_leaves _ b F En hfgS hlem86S hMcountS l h hedge
      · -- (140) for the source: the four residues through the source-generic assembly,
        -- at the unpacked descent + the `dif_pos`-reduction
        have h140 := phase140_from_residues b F En l h (descentOf En l h hN)
          htriv hfgS hH2S (muZero En l₀ h₀) G0
          (fun ρ => (tcocycle_card_l_indep _ b F En l h l₀ h₀ ρ).trans (htcocS l₀ h₀ ρ))
          (fun ρ => hsepS l h (descentOf En l h hN) ρ)
          (fun ρ => hpartialS l h (descentOf En l h hN) ρ)
          (fun ρ => hZcardS l h ρ)
          (hGaussZS l h)
        simp only [phaseFamily_pos En l₀ h₀ l h hN]
        exact h140
    · -- the `G_ℚ₂` recursion
      refine prop_8_9_aux _ hfgF B.bF F (lemma_8_2_local B) hheadF _ _ _ _ ?_
      refine ⟨RStageLocal.stageR136_local hE2 hRK hR2 hfgF B.bF F, fun l h hedge => ?_,
        fun l h hN => ?_⟩
      · exact half139_local _ B.bF F En hfgF l h hedge
      · -- the proved local (140) at the unpacked descent + the `dif_pos`-reduction
        have h140 := phase140_local B.bF F En l h (descentOf En l h hN) hfgF
          (muZero En l₀ h₀) G0 hsimple hVne hnt
          (fun ρ => (tcocycle_card_l_indep _ B.bF F En l h l₀ h₀ ρ).trans
            (tcocycle_card_local B.bF F En l₀ h₀ ρ))
          (hGaussZF l h)
        simp only [phaseFamily_pos En l₀ h₀ l h hN]
        exact h140
  · -- no nonzero `λ`: (137)–(140) are vacuous, and only the two (136) stages are live
    refine ⟨1, G0, PUnit, inferInstance, fun l h _ => absurd ⟨l, h⟩ hex, by simp, ?_, ?_⟩
    · exact prop_8_9_aux _ hfgS b F hscalarS hheadS _ _ _ _
        ⟨hstageS hRK hR2, fun l h => absurd ⟨l, h⟩ hex, fun l h => absurd ⟨l, h⟩ hex⟩
    · exact prop_8_9_aux _ hfgF B.bF F (lemma_8_2_local B) hheadF _ _ _ _
        ⟨RStageLocal.stageR136_local hE2 hRK hR2 hfgF B.bF F,
          fun l h => absurd ⟨l, h⟩ hex, fun l h => absurd ⟨l, h⟩ hex⟩

/-- **Proposition 8.9 (closed exact-image recursion)**: for the concrete block frame of a
boundary-framed target with a §7 simple-head block, there are **shared** data
`(μ, G⁰, D_T)` and a **per-`λ`** phase family such that the boxed system (136)–(142) holds
for **both sources**.  Every count on the right sides concerns a target with strictly
smaller marked 2-kernel, so the system is a closed deterministic recursion (paper, end of
§8).  [the §8 proof layer statement — relocated & amended at the Prop. 8.9 assembly, see the module docstring; proof =
the Prop. 8.9 assembly.  Verified axioms: std-3 + {B6, B7} (within the App. D ≤ {B6, B7, B9}
budget; B9 never enters).] -/
theorem prop_8_9 [LiteratureInputs] (B : BoundaryMaps) {Y : Type} [Group Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [Finite Y] (T : MarkedTarget H E Y)
    (Blk : SectionSeven.MinimalBlock T.LY) (hE2 : ∀ e : E, e ^ 2 = 1)
    (En : (blockFrameImpl T Blk hE2).Enrichment) (F : BoundaryFrame H E)
    [CompactSpace GammaA] [TotallyDisconnectedSpace GammaA] [IsTopologicalGroup GammaA]
    [CompactSpace AbsGalQ2] [TotallyDisconnectedSpace AbsGalQ2] [IsTopologicalGroup AbsGalQ2]
    (hfgF : ∃ s : Finset AbsGalQ2, (Subgroup.closure (s : Set AbsGalQ2)).topologicalClosure = ⊤)
    (hheadA : Function.Surjective (fun γ : GammaA => (F.frameMap (B.bA γ)).1))
    (hheadF : Function.Surjective (fun γ : AbsGalQ2 => (F.frameMap (B.bF γ)).1))
    (hsimple : ∀ W : AddSubgroup En.Vmod,
      (∀ g : (blockFrameImpl T Blk hE2).YC, ∀ w ∈ W, g • w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hVne : ∃ v : En.Vmod, v ≠ 0)
    (hnt : ∃ (g : (blockFrameImpl T Blk hE2).YC) (v : En.Vmod), g • v ≠ v)
    (G0 : ℤ)
    (hGaussZA : ∀ (l : (blockFrameImpl T Blk hE2).DR)
      (h : l ≠ (blockFrameImpl T Blk hE2).zeroDR), GaussZResidue B.bA F En l h G0)
    (hGaussZF : ∀ (l : (blockFrameImpl T Blk hE2).DR)
      (h : l ≠ (blockFrameImpl T Blk hE2).zeroDR), GaussZResidue B.bF F En l h G0) :
    ∃ (μ : ℕ) (G0' : ℤ) (DT : Type) (_ : Fintype DT)
      (phase : (l : (blockFrameImpl T Blk hE2).DR) →
        l ≠ (blockFrameImpl T Blk hE2).zeroDR → DT →
          CentralCover (blockFrameImpl T Blk hE2).YC),
      0 < Nat.card DT ∧
        ClosedRecursion (blockFrameImpl T Blk hE2) B.bA F μ G0' DT phase ∧
          ClosedRecursion (blockFrameImpl T Blk hE2) B.bF F μ G0' DT phase := by
  -- the same-name flip (the SourceData refactor): the assembly now lives in
  -- `prop_8_9_of_source`; this capstone re-derives the byte-identical statement by feeding
  -- the untouched `Γ_A` supply lemmas into the abstract source slot.
  exact prop_8_9_of_source B T Blk hE2 En F B.bA RStageGammaA.htriv_gammaA
    gammaA_topologicallyFinitelyGenerated lemma_8_2_gammaA CardH2GammaA.card_H2_gammaA
    (fun hRK hR2 => CardH2GammaA.stageR136_gammaA hE2 hRK hR2 B.bA F)
    (fun D hedge ρ hρ => lemma_8_6_gammaA D hedge ρ hρ)
    ((blockFrameImpl T Blk hE2).liftsOver_card_gammaA B.bA F)
    (fun l h ρ => Phase140GammaA.tcocycle_card_gammaA B.bA F En l h ρ)
    (fun l h Dsc ρ c hc => Phase140GammaA.hsep_gammaA B.bA F En l h Dsc ρ c hc)
    (fun l h Dsc ρ χ hχ => Phase140GammaA.hpartial_gammaA B.bA F En l h Dsc ρ χ hχ)
    (fun l h ρ => Phase140GammaA.hZcard_gammaA B.bA F En l h hsimple hVne hnt ρ)
    hfgF hheadA hheadF hsimple hVne hnt G0 hGaussZA hGaussZF

end SectionEight

end GQ2

/-! ### Paper-tag ledger (auto-generated by paperforge; do not edit)

  * Lemma 8.6 = ⟦lem-radicaledge⟧
  * Proposition 8.9 = ⟦thm-closedrecursion⟧ (= theorem 8.17 in current tex)
-/
