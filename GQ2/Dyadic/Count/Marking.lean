/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using Claude Opus-5
-/
module

public import GQ2.Dyadic.Count.Separating
public import GQ2.Dyadic.Count.Lifts
public import GQ2.Phase140.GammaA.Foundation

@[expose] public section

/-!
# Dyadic campaign, ticket CB-6: the marking route, degree-generically

CB-5 banked `sepWordN`, the degree-generic `sep_word`, and established that it does **not** close
`IsTwoSeparating` — the fork CB-4 promoted to a binder — because that fork is a statement about
`H²(Γ, A)` at *module* coefficients and the repository has no degree-`2` comparison there.  The
`ℚ₂` candidate-side proof of `hsep` (`Phase140GammaA.hsep_gammaA`) never forms `H²(Γ_A, T)`
either: it runs the **marking route**, and `sepWordN` is that route's engine.

This file ports the marking route off `Fin 4`/`Marking` to an arbitrary alphabet `ι` and an
arbitrary relator family `W : ρ → PWord ι`, and closes `SourceDataN.hsep` on the candidate side
with it.

## Section map

| § | content | status |
|---|---------|--------|
| 1 | the cover-lift kernel: `sum_relatorFib_eq_zero` | closed |
| 2 | the invariant-dual relator sum, over the abstract carrier | closed |
| 3 | **`hsepN_marking`** — the `hsep` clause by the marking route | closed |
| 4 | the verbatim `SourceDataN.hsep` field goal, marking-route form | closed |
| 5 | branch instantiation of `Count/Separating.lean` §5 at `Vmod` | closed (6 displays) |

## ⚠ What this file supplies, and what it does *not*

It supplies the `hsep` **clause**, not CB-4's `IsTwoSeparating` **binder**.  The two are not
interchangeable and the difference is structural, not a missing lemma:

* `IsTwoSeparating Γ A` quantifies over *every* continuous `A`-valued `2`-cocycle of `Γ`;
* the marking route never forms such a class.  It works inside the extension
  `1 → T → B → B ⧸ T → 1`, whose total space `B` is **finite** — which is exactly what lets
  clause (iii) `extend` (a statement about finite discrete targets) fire.

To reach `IsTwoSeparating` from here one would have to turn an arbitrary `φ ∈ Z²(Γ, A)` into a
finite extension: level-factor `φ` through some `Γ ⧸ V` (the repository's `LevelFactor` is
`ZMod 2`- and `Fin 4`-pinned, so this is new), build the twisted product `A ×_φ (Γ ⧸ V)` as a
group (`Group` instance from the cocycle identity, plus normalization), and read `φ ∈ B²` off a
splitting.  That construction is the honest price of the binder and is **not** attempted here.

Consequently `hsep_field_goal_marking` (§4) is a *second* closer of the record field, alongside
`Count/Separation.lean`'s `hsep_field_goal`; the arithmetic side keeps CB-4's `IsTwoSeparating`
route (`isTwoSeparating_of_tateDualityG`), the candidate side takes this one.

## Numeric leaves

**Nothing in §1–§4 reads a count.**  No `Nat.card`, no `SourceNumerics`, no degree `n` occurs in
any statement there; `IsSelfDualN` is never mentioned and `StokesDuality` is consumed through
`sepWordN` only, i.e. through its `h2_inj` clause.  CB-SG's exponent warning therefore has no
purchase on the deliverable: there is no exponent to check against `standardNumerics`.

§5's rows do carry a degree, but only as the `n` of the `IsSelfDualN` binder they take —
CB-5's `isRightSeparating_of_selfDualN` has it in its signature and never reads it.  No exponent
constant is written down anywhere in this file.
-/

namespace GQ2.Dyadic.Count

open GQ2.FoxH GQ2.Dyadic ContCoh
open GQ2.SectionEight GQ2.SectionEight.AffineTLift

/-! ## §1. The cover-lift kernel

`RStageGammaA.redValues_eq_of_coverLift` (`GQ2/RStage/GammaA.lean:740`), at an arbitrary alphabet
and relator family.  The `ℚ₂` statement is *"the two reduced relator values agree"*, which over
`𝔽₂` is *"their sum is zero"*; with `ρ` relators instead of two the honest statement is that the
**traced** sum of the reduced relator values vanishes — and this is exactly the input `sepWordN`
consumes.

The `ℚ₂` proof is a four-field hand computation with `corrMark` and the `L1`
`tameValue_correction`/`wildValue_correction` pair.  Generically none of that is needed: CB-3's
correction law (`Count/Lifts.lean` §2) says the relator values of two markings over a common lower
marking differ by `j (d¹x)`, the lift's own relator values are trivial (`hpres.rel` at the lift),
and CB-VAR's `sum_heisD1_zmod2` kills the traced sum of a `d¹`-image. -/

section CoverLift

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  {C : Type} [Group C] [TopologicalSpace C] [DiscreteTopology C] [Finite C]
  [DistribMulAction C (ZMod 2)]
  {gen : ι → Γ} {W : ρ → PWord ι} {w : ρ → FreeGroup ι} {c : ι → C} {J : Set ι}
  (pi : G →* C) (j : ZMod 2 → G)

omit [Fintype ι] [Fintype ρ] [DecidableEq ι] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [TopologicalSpace G] [DiscreteTopology G] [Finite G] [TopologicalSpace C] [DiscreteTopology C]
  [Finite C] [DistribMulAction C (ZMod 2)] in
/-- **Two markings over a common lower marking differ by kernel offsets.**  The generic form of
the four `hmem` steps of `redValues_eq_of_coverLift`. -/
theorem exists_kernel_offset {Y : Type} [Group Y] (q : G →* Y) (j : ZMod 2 → G)
    (hjsurj : ∀ g : G, q g = 1 → ∃ a : ZMod 2, g = j a)
    (f₀ u : ι → G) (hcov : ∀ i, q (f₀ i) = q (u i)) :
    ∃ x : ι → ZMod 2, ∀ i, f₀ i = j (x i) * u i := by
  classical
  choose x hx using fun i => hjsurj (f₀ i * (u i)⁻¹)
    (by rw [map_mul, map_inv, hcov i, mul_inv_cancel])
  exact ⟨x, fun i => by rw [← hx i]; group⟩

/-- **The cover-lift kernel, degree-generically.**  If the lower map lifts through the `𝔽₂`-cover
(the lift being `gc`), then the traced sum of the fibre coordinates of the relator values of *any*
set-lift marking `i ↦ j (x i) · gc (gen i)` vanishes.

`RStageGammaA.redValues_eq_of_coverLift` at arbitrary `ι`/`ρ`; the hypotheses on `j` say that its
image is a central `2`-torsion copy of `𝔽₂`, which is what a central double cover supplies (§2
instantiates `j` at `a ↦ z ^ a.val` and gets `x` from `exists_kernel_offset`).

Note that `pi` needs **no** kernel property here: it is only the base of the word complex in which
`d¹` is read, and the offsets `x` are supplied by the caller. -/
theorem sum_relatorFib_eq_zero
    (htrivC : ∀ (g : C) (m : ZMod 2), g • m = m)
    (hjmul : ∀ a b : ZMod 2, j (a + b) = j a * j b)
    (hjcomm : ∀ (g : G) (a : ZMod 2), j a * g = g * j a)
    (hjinj : Function.Injective j)
    (hpres : IsAdmissibleMarkedPresentation Γ gen W J)
    (hres : ResolvesAt W w (WordLift (ZMod 2) C))
    (hr : ∀ k, FreeGroup.lift c (w k) = 1) (hend : IsStokesEndpoint w)
    (gc : ContinuousMonoidHom Γ G) (hgc : ∀ i, pi (gc (gen i)) = c i)
    (x : ι → ZMod 2) (ζ : ρ → ZMod 2)
    (hζ : ∀ k, PWord.eval (fun i => j (x i) * gc (gen i)) (W k) = j (ζ k)) :
    ∑ k, ζ k = 0 := by
  classical
  letI : DistribMulAction G (ZMod 2) := DistribMulAction.compHom (ZMod 2) pi
  have hact : ∀ (g : G) (a : ZMod 2), g • a = pi g • a := fun _ _ => rfl
  have hjconj : ∀ (g : G) (a : ZMod 2), j (g • a) = g * j a * g⁻¹ := by
    intro g a
    rw [hact, htrivC, ← hjcomm g a]
    group
  have hkey : ∀ k, j (ζ k) = j (heisD1 (A := ZMod 2) c w x k) := by
    intro k
    rw [← hζ k, eval_corrected_heisD1 pi j hact hjmul hjconj hgc hres x k, hpres.rel gc k,
      mul_one]
  rw [show ζ = heisD1 (A := ZMod 2) c w x from funext fun k => hjinj (hkey k)]
  exact sum_heisD1_zmod2 hr hend x

end CoverLift

/-! ### The `𝔽₂`-fibre of a central double cover

`CentralCover` (`GQ2/RadicalEdge/Data.lean:35`) is exactly the datum §1 wants: `a ↦ z ^ a.val`
realizes `𝔽₂` as a central `2`-torsion subgroup which is the whole kernel. -/

section CoverFibre

variable {Y : Type} [Group Y] [Finite Y] (Q : CentralCover Y)

/-- The `𝔽₂`-parametrization of the kernel of a central double cover. -/
noncomputable def coverJ (a : ZMod 2) : Q.cover := Q.z ^ a.val

@[simp] theorem coverJ_zero : coverJ Q 0 = 1 := by
  rw [coverJ, ZMod.val_zero, pow_zero]

@[simp] theorem coverJ_one : coverJ Q 1 = Q.z := by
  rw [coverJ, ZMod.val_one, pow_one]

theorem coverJ_add (a b : ZMod 2) : coverJ Q (a + b) = coverJ Q a * coverJ Q b :=
  Q.z_pow_val_add a b

theorem coverJ_comm (g : Q.cover) (a : ZMod 2) : coverJ Q a * g = g * coverJ Q a :=
  (Commute.pow_left (Q.central g) _)

theorem coverJ_injective : Function.Injective (coverJ Q) := by
  intro a b hab
  rcases ZMod.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases ZMod.eq_zero_or_eq_one b with rfl | rfl
  · rfl
  · exact absurd (by simpa using hab.symm) Q.z_ne
  · exact absurd (by simpa using hab) Q.z_ne
  · rfl

/-- **The kernel of a central double cover is exactly the `𝔽₂`-fibre.**  `ker p = ⟨z⟩` and
`z² = 1`, so every kernel element is `z⁰` or `z¹`. -/
theorem exists_coverJ_of_mem_ker {g : Q.cover} (hg : Q.p g = 1) : ∃ a : ZMod 2, g = coverJ Q a := by
  have hmem : g ∈ Q.p.ker := MonoidHom.mem_ker.mpr hg
  rw [Q.ker_eq] at hmem
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hz2 : Q.z ^ (2 : ℤ) = 1 := by
    rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two]
    exact Q.z_sq
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' n
  · exact ⟨0, by rw [hm, coverJ_zero, zpow_mul, hz2, one_zpow]⟩
  · exact ⟨1, by rw [hm, coverJ_one, zpow_add_one, zpow_mul, hz2, one_zpow, one_mul]⟩

end CoverFibre

/-! ## §2. The invariant-dual relator sum, over the abstract carrier

`Phase140GammaA.invariant_dual_relatorSum_eq_zero` (`private`, `Fin 4`-pinned through `Marking`
and `redValues_eq_of_coverLift`), at an arbitrary alphabet and relator family and over the
abstract carrier `(D, DD, S, σ, ρ)`.

This is the theorem that turns the `hsep` hypothesis — "every `χ`-obstruction of `c` vanishes" —
into `sepWordN`'s hypothesis: *every `d⁰`-invariant elementary dual kills the traced sum of the
relator values of a set-lift marking*.  The per-character `𝔽₂`-cover layer
(`Phase140GammaA.charKer`/`charCover`/`charCoverMap`/`exists_lift_charCover`) is already
`Γ`-generic and carrier-abstract and is used verbatim; the `Fin 4` content is §1's. -/

section Reduction

variable {Bg : Type} [Group Bg] [TopologicalSpace Bg] [DiscreteTopology Bg] [Finite Bg]
  {D : RadicalCoverData Bg}

/-- The reduction `B/T ↠ B/M` (`T ≤ M`). -/
def piTM (D : RadicalCoverData Bg) : (Bg ⧸ D.T) →* Bg ⧸ D.M :=
  QuotientGroup.map D.T D.M (MonoidHom.id Bg) (by rw [Subgroup.comap_id]; exact D.hTM)

omit [TopologicalSpace Bg] [DiscreteTopology Bg] in
@[simp] theorem piTM_mk (b : Bg) : piTM D (QuotientGroup.mk b) = QuotientGroup.mk b := rfl

variable {DD : DescData D}

omit [TopologicalSpace Bg] [DiscreteTopology Bg] in
/-- **`liftC0` is injective** — the `hkerC0` clause read as injectivity.  Re-derived because the
`ℚ₂` copies (`Phase140GammaA.mk_eq_of_mkT_eq`, `Count/Separation.lean`'s `fLift_mk_MN`) both keep
it inline. -/
theorem liftC0_injective (DD : DescData D) : Function.Injective (liftC0 DD) := by
  intro x y hxy
  induction x using QuotientGroup.induction_on with
  | H bx =>
    induction y using QuotientGroup.induction_on with
    | H by' =>
      rw [liftC0_mk, liftC0_mk] at hxy
      refine (QuotientGroup.eq (s := D.M)).mpr ?_
      rw [← DD.hkerC0, MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {rho : ContinuousMonoidHom Γ (Bg ⧸ D.M)}

omit [DiscreteTopology Bg] in
/-- **A `π_T`-lift lies over `ρ` for `π_M` too** — `Phase140GammaA.mk_eq_of_mkT_eq` in the form the
marking route wants: the whole hom, not one value at a time. -/
theorem piTM_qLiftsOver (gQ : QLiftsOver DD rho) (γ : Γ) : piTM D (gQ.1 γ) = rho γ := by
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (s := D.T) (gQ.1 γ)
  rw [← hy, piTM_mk]
  refine liftC0_injective DD ?_
  rw [liftC0_mk, ← piQbar_mk DD y,
    show (piT (D := D) y) = (QuotientGroup.mk y : Bg ⧸ D.T) from rfl, hy]
  exact gQ.2 γ

end Reduction

section InvariantDual

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]
  {Bg : Type} [Group Bg] [TopologicalSpace Bg] [DiscreteTopology Bg] [Finite Bg]
  {D : RadicalCoverData Bg} {DD : DescData D} {σ : DD.C0 →* Bg ⧸ D.T}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [DistribMulAction Γ (ZMod 2)]
  [DistribMulAction (Bg ⧸ D.M) (ZMod 2)]
  {rho : ContinuousMonoidHom Γ (Bg ⧸ D.M)}
  {gen : ι → Γ} {W : ρ → PWord ι} {w : ρ → FreeGroup ι} {cM : ι → Bg ⧸ D.M} {J : Set ι}

open Phase140GammaA RadicalEdgeGammaA

omit [Fintype ι] [Fintype ρ] [DecidableEq ι] [TopologicalSpace Bg] [DiscreteTopology Bg]
  [IsTopologicalGroup Γ] [DistribMulAction Γ (ZMod 2)]
  [DistribMulAction (Bg ⧸ D.M) (ZMod 2)] in
/-- **A `C`-fixed elementary dual of `Additive T` is conjugation-invariant** — the induced
character is a `TCharC`.  `Phase140GammaA.fixed_elemDual_conj_apply`, over the abstract carrier. -/
theorem fixed_elemDual_conj_applyN (lam : ElemDual (Additive ↥D.T))
    (hfix : lam ∈ fixedPts (Bg ⧸ D.M) (ElemDual (Additive ↥D.T))) (bb : Bg) (t : ↥D.T) :
    lam (Additive.ofMul (⟨bb * (t : Bg) * bb⁻¹, D.hT.conj_mem (t : Bg) t.2 bb⟩ : ↥D.T))
      = lam (Additive.ofMul t) := by
  conv_lhs => rw [← hfix (QuotientGroup.mk bb)]
  rw [ElemDual.smul_apply]
  congr 1
  refine Additive.toMul.injective (Subtype.ext ?_)
  rw [cActT_toMul, cactFun_eq D _ (b := bb⁻¹) (by rw [QuotientGroup.mk_inv])]
  show bb⁻¹ * (bb * (t : Bg) * bb⁻¹) * bb⁻¹⁻¹ = (t : Bg)
  group

/-- **The invariant-dual relator sum vanishes** — the candidate-side input of `sepWordN`.

`Phase140GammaA.invariant_dual_relatorSum_eq_zero` at arbitrary `ι`/`ρ`.  A `d⁰`-invariant
elementary dual `λ` induces a `C`-invariant character `χ_λ`; if `χ_λ = 0` every relator value is
killed outright, and otherwise `β_{χ_λ}(c) = 0` produces a lift of `g_c` through the `χ_λ`-cover
(`exists_lift_charCover`), which by §1 forces the traced sum of the reduced relator values — i.e.
`∑ₖ χ_λ(vₖ)` — to vanish. -/
theorem invariant_dual_relatorSum_eq_zeroN
    (S : CountSections DD σ) (hσ : ∀ cc : DD.C0, piQbar DD (σ cc) = cc)
    (htriv : ∀ (γ : Γ) (m : ZMod 2), γ • m = m)
    (htrivC : ∀ (g : Bg ⧸ D.M) (m : ZMod 2), g • m = m)
    (hpres : IsAdmissibleMarkedPresentation Γ gen W J)
    (hres2 : ResolvesAt W w (WordLift (ZMod 2) (Bg ⧸ D.M)))
    (hcc : ∀ i, rho (gen i) = cM i) (hend : IsStokesEndpoint w)
    (u : VCocycle DD rho) (hvan : ∀ χ : ↥(TCharC D), betaChi S hσ χ u = 0)
    (f₀ : ι → Bg)
    (hproj : ∀ i, (QuotientGroup.mk (f₀ i) : Bg ⧸ D.T) = (qOfCocycle DD rho σ hσ u).1 (gen i))
    (hvmem : ∀ k, PWord.eval f₀ (W k) ∈ D.T)
    (lam : ElemDual (Additive ↥D.T))
    (hlam : lam ∈ fixedPts (Bg ⧸ D.M) (ElemDual (Additive ↥D.T))) :
    lam (∑ k, Additive.ofMul (⟨PWord.eval f₀ (W k), hvmem k⟩ : ↥D.T)) = 0 := by
  classical
  set chi : ↥(TCharC D) := ⟨fun t => lam (Additive.ofMul t),
    ⟨fun t t' => map_add lam (Additive.ofMul t) (Additive.ofMul t'),
     fun bb t => fixed_elemDual_conj_applyN lam hlam bb t⟩⟩ with hchi
  rw [map_sum]
  by_cases hz : chi = 0
  · refine Finset.sum_eq_zero fun k _ => ?_
    have h0 := congrArg (fun ξ : ↥(TCharC D) => ξ.1 ⟨PWord.eval f₀ (W k), hvmem k⟩) hz
    simpa using h0
  · -- the lift of `g_c` through the `χ`-cover
    obtain ⟨gc, hgclift⟩ := exists_lift_charCover htriv S hσ chi hz u
      (iotaB_eq_zero_iff.mp (hvan chi))
    -- §1's data: the word-complex base, and the `𝔽₂`-fibre of the cover
    have hgc : ∀ i, ((piTM D).comp (charCover chi hz).p) (gc (gen i)) = cM i := by
      intro i
      show piTM D ((charCover chi hz).p (gc (gen i))) = cM i
      rw [hgclift (gen i), piTM_qLiftsOver, hcc i]
    have hcov : ∀ i, (charCover chi hz).p (charCoverMap chi hz (f₀ i))
        = (charCover chi hz).p (gc (gen i)) := by
      intro i
      rw [hgclift (gen i),
        show (charCover chi hz).p (charCoverMap chi hz (f₀ i))
          = ((charCover chi hz).p.comp (charCoverMap chi hz)) (f₀ i) from rfl,
        charCover_p_comp chi hz]
      exact hproj i
    obtain ⟨x, hx⟩ := exists_kernel_offset (ι := ι) (charCover chi hz).p
      (coverJ (charCover chi hz)) (fun g hg => exists_coverJ_of_mem_ker _ hg)
      (fun i => charCoverMap chi hz (f₀ i)) (fun i => gc (gen i)) hcov
    refine sum_relatorFib_eq_zero ((piTM D).comp (charCover chi hz).p)
      (coverJ (charCover chi hz)) htrivC (coverJ_add _) (coverJ_comm _) (coverJ_injective _)
      hpres hres2 (fun k => lower_rel (A := ZMod 2) rho hcc hpres hres2 k) hend gc hgc x _ ?_
    intro k
    rw [show (fun i => coverJ (charCover chi hz) (x i) * gc (gen i))
        = fun i => charCoverMap chi hz (f₀ i) from (funext hx).symm,
      show (fun i => charCoverMap chi hz (f₀ i))
        = fun i => discreteCMH (charCoverMap chi hz) (f₀ i) from rfl,
      ← PWord.map_eval (discreteCMH (charCoverMap chi hz)) f₀ (W k)]
    show charCoverMap chi hz ((⟨PWord.eval f₀ (W k), hvmem k⟩ : ↥D.T) : Bg) = _
    exact charCoverMap_coe_eq_zpow chi hz ⟨PWord.eval f₀ (W k), hvmem k⟩

end InvariantDual

/-! ## §3. `SourceDataN.hsep` by the marking route

`Phase140GammaA.hsep_gammaA` (`GQ2/Phase140/GammaA/Hsep.lean:469`) over the abstract carrier, at
an arbitrary alphabet and relator family — and therefore serving all five frozen branch families
in one theorem.

⚠ **This is a *second* supplier of the `hsep` clause, not a supplier of CB-4's `IsTwoSeparating`
binder**, and that is what route (i) means.  `IsTwoSeparating Γ A` quantifies over *every*
continuous `A`-valued `2`-cocycle of `Γ`; the marking route never forms such a class — it works
with the extension `1 → T → B → B/T → 1`, whose total space is **finite**, which is exactly what
lets the presentation's `extend` clause fire.  Reaching `IsTwoSeparating` from here would need a
cocycle-to-extension construction at module coefficients (see the file header's report note).

The route, unchanged from `ℚ₂` but with `Marking`/`Fin 4` deleted everywhere:

1. `g_Q := qOfCocycle c` is a continuous hom `Γ → B/T`; set-lift its marking to `f₀ : ι → B`;
2. the relator values `PWord.eval f₀ (W k)` land in `T`, because they die in `B/T`
   (clause (ii) at the hom `g_Q`);
3. §2: every `d⁰`-invariant `λ` kills their traced sum;
4. `sepWordN` (CB-5 §1) converts that into a word-level correction `x` with `d¹x = v`;
5. CB-3's correction law (`eval_corrected_heisD1`) makes the corrected marking kill the whole
   family on the nose — `T` is `2`-torsion, so the two copies of each relator value cancel — and
   `isWildTwo_corrected` keeps it admissible;
6. clause (iii) descends it to `Φ : Γ →ₜ* B`, and rigidity pins `Φ` over both `ρ` and `g_Q`. -/

section HSepMarking

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]
  {Bg : Type} [Group Bg] [TopologicalSpace Bg] [DiscreteTopology Bg] [Finite Bg]
  {D : RadicalCoverData Bg} {DD : DescData D} {σ : DD.C0 →* Bg ⧸ D.T}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [DistribMulAction Γ (ZMod 2)]
  [DistribMulAction (Bg ⧸ D.M) (ZMod 2)]
  {rho : ContinuousMonoidHom Γ (Bg ⧸ D.M)}
  {gen : ι → Γ} {W : ρ → PWord ι} {w : ρ → FreeGroup ι} {cM : ι → Bg ⧸ D.M} {J : Set ι}

open Phase140GammaA RadicalEdgeGammaA

/-- **`SourceDataN.hsep`, by the marking route** — a `V`-coordinate whose `χ`-obstructions all
vanish is `T`-liftable.

The candidate-side twin of `Count/Separation.lean`'s `hsepN`: same conclusion, same abstract
carrier, but the `IsTwoSeparating` binder is replaced by word-side data every branch already
supplies for the other clauses — the presentation interface, two resolutions, a `StokesDuality`
payload at `Additive ↥D.T` and the Stokes endpoint.  Nothing here is a count. -/
theorem hsepN_marking
    (S : CountSections DD σ) (hσ : ∀ cc : DD.C0, piQbar DD (σ cc) = cc)
    (htriv : ∀ (γ : Γ) (m : ZMod 2), γ • m = m)
    (htrivC : ∀ (g : Bg ⧸ D.M) (m : ZMod 2), g • m = m)
    (hpres : IsAdmissibleMarkedPresentation Γ gen W J)
    (hcc : ∀ i, rho (gen i) = cM i) (hwild2 : IsWildTwo J cM)
    (hrhosurj : Function.Surjective rho)
    (hres2 : ResolvesAt W w (WordLift (ZMod 2) (Bg ⧸ D.M)))
    (hresT : ResolvesAt W w (WordLift (Additive ↥D.T) (Bg ⧸ D.M)))
    (hd : StokesDuality cM w (Additive ↥D.T)) (hend : IsStokesEndpoint w)
    (u : VCocycle DD rho) (hvan : ∀ χ : ↥(TCharC D), betaChi S hσ χ u = 0) :
    TLiftable hσ u := by
  classical
  haveI : DiscreteTopology (Bg ⧸ D.M) := CentralObstruction.discreteTopology_quotient D
  letI : DistribMulAction Bg (Additive ↥D.T) :=
    DistribMulAction.compHom (Additive ↥D.T) (QuotientGroup.mk' D.M)
  set gq0 := qOfCocycle DD rho σ hσ u with hgq0
  -- (1) a set-lift marking of `g_Q` through `π_T`
  choose f₀ hf₀T using fun i => QuotientGroup.mk_surjective (s := D.T) (gq0.1 (gen i))
  -- (2) the relator values live in `T`
  have hvmem : ∀ k, PWord.eval f₀ (W k) ∈ D.T := by
    intro k
    refine (QuotientGroup.eq_one_iff _).mp ?_
    have h := PWord.map_eval (discreteCMH (QuotientGroup.mk' D.T)) f₀ (W k)
    rw [show (fun i => discreteCMH (QuotientGroup.mk' D.T) (f₀ i)) = fun i => gq0.1 (gen i) from
      funext hf₀T] at h
    exact h.trans (hpres.rel gq0.1 k)
  -- (3) §2: every `d⁰`-invariant dual kills the traced sum of the relator values
  have hgen : Subgroup.closure (Set.range cM) = ⊤ :=
    closure_range_lower_eq_top rho hcc hpres hrhosurj
  have hv : ∀ lam : ElemDual (Additive ↥D.T),
      heisD0 (A := ElemDual (Additive ↥D.T)) cM lam = 0 →
      lam (∑ k, Additive.ofMul (⟨PWord.eval f₀ (W k), hvmem k⟩ : ↥D.T)) = 0 := by
    intro lam hlam
    refine invariant_dual_relatorSum_eq_zeroN S hσ htriv htrivC hpres hres2 hcc hend u hvan f₀
      (fun i => hf₀T i) hvmem lam ?_
    have hmem : lam ∈ ((heisD0 (A := ElemDual (Additive ↥D.T)) cM).ker : Set _) :=
      AddMonoidHom.mem_ker.mpr hlam
    rwa [ker_heisD0_eq_fixedPts hgen] at hmem
  -- (4) `sepWordN` produces the word-level correction
  obtain ⟨x, hx⟩ := AddMonoidHom.mem_range.mp
    (sepWordN hd (fun k => Additive.ofMul (⟨PWord.eval f₀ (W k), hvmem k⟩ : ↥D.T)) hv)
  -- (5) the correction calculus of CB-3 §2, at `π_M : B ↠ B/M` and `j = T ↪ B`
  set j : Additive ↥D.T → Bg := fun a => ((Additive.toMul a : ↥D.T) : Bg) with hj
  have hact : ∀ (g : Bg) (a : Additive ↥D.T), g • a = QuotientGroup.mk' D.M g • a :=
    fun _ _ => rfl
  have hjmul : ∀ a b : Additive ↥D.T, j (a + b) = j a * j b := fun _ _ => rfl
  have hjconj : ∀ (g : Bg) (a : Additive ↥D.T), j (g • a) = g * j a * g⁻¹ := by
    intro g a
    show ((Additive.toMul (QuotientGroup.mk' D.M g • a) : ↥D.T) : Bg) = _
    rw [cActT_toMul]
    exact cactFun_eq D _ rfl (Additive.toMul a)
  have hjker : ∀ a : Additive ↥D.T, QuotientGroup.mk' D.M (j a) = 1 := fun a =>
    (QuotientGroup.eq_one_iff _).mpr (D.hTM (Additive.toMul a).2)
  have hjkerT : ∀ a : Additive ↥D.T, QuotientGroup.mk' D.T (j a) = 1 := fun a =>
    (QuotientGroup.eq_one_iff _).mpr (Additive.toMul a).2
  have hker₂ : ∀ g : Bg, QuotientGroup.mk' D.M g = 1 → g * g = 1 := fun g hg =>
    D.helem g ((QuotientGroup.eq_one_iff _).mp hg)
  have hf₀M : ∀ i, QuotientGroup.mk' D.M (f₀ i) = cM i := by
    intro i
    rw [show QuotientGroup.mk' D.M (f₀ i) = piTM D (QuotientGroup.mk (f₀ i)) from
      (piTM_mk (D := D) (f₀ i)).symm, hf₀T i, piTM_qLiftsOver, hcc i]
  have hkill : ∀ k, PWord.eval (fun i => j (x i) * f₀ i) (W k) = 1 := by
    intro k
    rw [eval_corrected_heisD1 (QuotientGroup.mk' D.M) j hact hjmul hjconj hf₀M hresT x k,
      show heisD1 (A := Additive ↥D.T) cM w x k
        = Additive.ofMul (⟨PWord.eval f₀ (W k), hvmem k⟩ : ↥D.T) from congrFun hx k]
    exact D.helem _ (D.hTM (hvmem k))
  -- (6) clause (iii) descends, and rigidity pins the descent
  obtain ⟨Phi, hPhi⟩ := hpres.extend (fun i => j (x i) * f₀ i) hkill
    (isWildTwo_corrected (QuotientGroup.mk' D.M) j hjker hf₀M hwild2 hker₂ x)
  have hPhiM : ∀ γ : Γ, (QuotientGroup.mk (Phi γ) : Bg ⧸ D.M) = rho γ := by
    have hpin : ContinuousMonoidHom.comp (discreteCMH (QuotientGroup.mk' D.M)) Phi = rho :=
      eq_of_eqOn_gen hpres.gen_top fun i => by
        show QuotientGroup.mk' D.M (Phi (gen i)) = rho (gen i)
        rw [hPhi i, pi_corrected (QuotientGroup.mk' D.M) j hjker hf₀M x i, hcc i]
    exact fun γ => congrArg (fun ψ : ContinuousMonoidHom Γ (Bg ⧸ D.M) => ψ γ) hpin
  have hPhiT : ∀ γ : Γ, (QuotientGroup.mk (Phi γ) : Bg ⧸ D.T) = gq0.1 γ := by
    have hpin : ContinuousMonoidHom.comp (discreteCMH (QuotientGroup.mk' D.T)) Phi = gq0.1 :=
      eq_of_eqOn_gen hpres.gen_top fun i => by
        show QuotientGroup.mk' D.T (Phi (gen i)) = gq0.1 (gen i)
        rw [hPhi i, map_mul, hjkerT (x i), one_mul, QuotientGroup.mk'_apply]
        exact hf₀T i
    exact fun γ => congrArg (fun ψ : ContinuousMonoidHom Γ (Bg ⧸ D.T) => ψ γ) hpin
  exact ⟨⟨Phi, hPhiM⟩, Subtype.ext (ContinuousMonoidHom.ext fun γ => hPhiT γ)⟩

end HSepMarking

/-! ## §4. The verbatim `SourceDataN.hsep` field goal, marking-route form

The same shape as `Count/Separation.lean` §7, with `h2sep : IsTwoSeparating Γ (Additive ↥T)`
replaced by the marking route's word-side inputs.  Note what is *not* here and is in CB-4's
version: no `hcompT` — the marking route never uses a `Γ`-action on `Additive ↥T`, only the
campaign's canonical `cActT` over `Y_B ⧸ M`, so the record's `T`-layer `letI` block is not
needed either. -/

section HSepFieldGoal

open GQ2.Dyadic

variable {H E : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
  [CommGroup E] [TopologicalSpace E] [DiscreteTopology E] [Finite E]
  {Y : Type} [Group Y] [Finite Y] {T : MarkedTarget H E Y}
  {Blk : SectionSeven.MinimalBlock T.LY} {RF : RecursionFrame T Blk}
  {q : ℕ} {P : ProfiniteGrp} {nuP : ContinuousMonoidHom P Ztwo}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- **`SourceDataN.hsep`, verbatim at one frame** (`GQ2/Dyadic/SourceDataN.lean:229`), closed by
the marking route.  The binders beyond the record's own data are the branch's word-side payload,
all of which it already carries for the other clauses. -/
theorem hsep_field_goal_marking
    (b : ContinuousMonoidHom Γ ↥(boundarySubgroupQ q nuP)) (F : BoundaryFrameK q P H E)
    (En : RF.Enrichment) (l : RF.DR) (h : l ≠ RF.zeroDR)
    (Dsc : Descent (En.radData l h)) (ρ : BoundaryLiftsK b F RF.TC)
    (smulZmod2 : DistribMulAction Γ (ZMod 2))
    (htriv : letI := smulZmod2; ∀ (γ : Γ) (m : ZMod 2), γ • m = m)
    (smulZmod2C : DistribMulAction (RF.YB ⧸ (En.radData l h).M) (ZMod 2))
    (htrivC : letI := smulZmod2C
      ∀ (g : RF.YB ⧸ (En.radData l h).M) (m : ZMod 2), g • m = m)
    {gen : ι → Γ} {W : κ → PWord ι} {w : κ → FreeGroup ι}
    {cM : ι → RF.YB ⧸ (En.radData l h).M} {J : Set ι}
    (hpres : IsAdmissibleMarkedPresentation Γ gen W J)
    (hcc : ∀ i, rhoPrimeK RF b F (En.radData l h) rfl ρ (gen i) = cM i)
    (hwild2 : IsWildTwo J cM)
    (hres2 : letI := smulZmod2C
      ResolvesAt W w (WordLift (ZMod 2) (RF.YB ⧸ (En.radData l h).M)))
    (hresT : ResolvesAt W w
      (WordLift (Additive ↥(En.radData l h).T) (RF.YB ⧸ (En.radData l h).M)))
    (hd : StokesDuality cM w (Additive ↥(En.radData l h).T)) (hend : IsStokesEndpoint w)
    (c : VCocycle (En.descData l h) (rhoPrimeK RF b F (En.radData l h) rfl ρ))
    (hvan : letI := smulZmod2
      ∀ χ : ↥(TCharC (En.radData l h)),
        betaChi (descSections En l h Dsc) (descSigma_spec En l h Dsc) χ c = 0) :
    letI := smulZmod2
    TLiftable (descSigma_spec En l h Dsc) c := by
  letI := smulZmod2
  letI := smulZmod2C
  exact hsepN_marking (descSections En l h Dsc) (descSigma_spec En l h Dsc) htriv htrivC hpres
    hcc hwild2 (rhoPrimeK_surjective RF b F (En.radData l h) rfl ρ) hres2 hresT hd hend c hvan

end HSepFieldGoal

/-! ## §5. Branch instantiation of `Count/Separating.lean` §5, at `Vmod`

CB-5's `isRightSeparating_of_selfDualN` is the candidate-side supplier of the *other* fork,
`hpartialN`'s.  That fork is `IsRightSeparating Γ DD.Vmod` — the **`V`-module over `C = DD.C0`**,
not the `T`-module CB-VAR's §9 instantiates — so this section's level is
`exp(H(V) ⋊ C₀)`, not `exp(H(T) ⋊ (B ⧸ M))`, and what each row owes is a `StokesDuality`
payload at `Vmod`.  Everything else is CB-VAR §2's argument verbatim: the three `WordLift`
targets are subgroups of the Heisenberg lift, so **one** level resolves all four, and it is
chosen at the target.

Two things are *not* asked for, exactly as in CB-VAR §9: `hr` (`lower_rel` derives it from the
presentation) and any hypothesis about the level (`heisLevel_ne_zero_and_even` is a theorem at
every `(A, C)`).

⚠ **`hsd` is a count clause.**  `IsSelfDualN n c w Vmod` carries the degree `n`; a branch that
prefers to hand over a `StokesDuality` payload instead reaches it through
`isSelfDualN_of_stokesDuality`, whose `hdeg : #ι = #ρ + (n + 1)` is the only place a cardinality
enters this file at all.  Nothing here reads `standardNumerics`, and no exponent constant is
ported. -/

section VmodBranches

open GQ2.Dyadic.Certificates GQ2.FoxH GQ2.SectionEight.AffineTLift GQ2.Dyadic

attribute [local instance] GQ2.Dyadic.Count.heisTopologicalSpace
  GQ2.Dyadic.Count.heisDiscreteTopology

variable {Bg : Type} [Group Bg] [Finite Bg] {D : RadicalCoverData Bg}

/-- **The `V`-stage level.**  CB-VAR §9's `heisLevel` at the module the `hpartial` fork lives
at: `exp(H(V) ⋊ C₀)`. -/
noncomputable def vmodLevel (DD : DescData D) : ℕ := Monoid.exponent (HeisLift DD.Vmod DD.C0)

theorem vmodLevel_ne_zero {DD : DescData D} : vmodLevel DD ≠ 0 :=
  heisLevel_ne_zero_and_even.1

theorem vmodLevel_even {DD : DescData D} : (vmodLevel DD).factorization 2 ≠ 0 :=
  heisLevel_ne_zero_and_even.2

section Rows

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [DistribMulAction Γ (ZMod 2)]
  [ContinuousSMul Γ (ZMod 2)]
  {DD : DescData D}
  [TopologicalSpace DD.C0] [DiscreteTopology DD.C0] [DistribMulAction DD.C0 (ZMod 2)]
  [TopologicalSpace DD.Vmod] [DiscreteTopology DD.Vmod]
  [DistribMulAction Γ DD.Vmod]
  [TopologicalSpace (ElemDual DD.Vmod)] [DiscreteTopology (ElemDual DD.Vmod)]
  [ContinuousSMul Γ (ElemDual DD.Vmod)]
  (rhoC : ContinuousMonoidHom Γ DD.C0)
  (hcompat : ∀ (γ : Γ) (a : DD.Vmod), γ • a = rhoC γ • a)

include hcompat

/-- **Row 1 — compact `N`** (selection-freeze row 2), at `Vmod`. -/
theorem isRightSeparating_vmod_nCompactFam {n α h q : ℕ} (hα : 1 ≤ α) (hq : Even q)
    {gen : Generator (2 + 2 * h) → Γ} {J : Set (Generator (2 + 2 * h))}
    {c : Generator (2 + 2 * h) → DD.C0} (hc : ∀ i, rhoC (gen i) = c i)
    (hpres : IsAdmissibleMarkedPresentation Γ gen
      (gammaFam (2 + 2 * h) q (Words.nCompactW α h)) J)
    (hwild2 : IsWildTwo J c)
    (hsd : IsSelfDualN n c (nCompactFam α h q (omega2Exp (vmodLevel DD))) DD.Vmod) :
    IsRightSeparating Γ DD.Vmod :=
  isRightSeparating_of_selfDualN rhoC hcompat hc hpres hwild2
    (resolvesAt_and_endpoint_nCompactFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLiftScal_dvd_heisExponent (A := DD.Vmod)) hα hq).1
    (resolvesAt_and_endpoint_nCompactFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLift_dvd_heisExponent (A := DD.Vmod)) hα hq).1
    (resolvesAt_and_endpoint_nCompactFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLiftDual_dvd_heisExponent (A := DD.Vmod)) hα hq).1
    (resolvesAt_and_endpoint_nCompactFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_heisLift_dvd (A := DD.Vmod)) hα hq).1
    hsd
    (resolvesAt_and_endpoint_nCompactFam (Q := HeisLift DD.Vmod DD.C0)
      vmodLevel_ne_zero vmodLevel_even (orderOf_heisLift_dvd (A := DD.Vmod)) hα hq).2
    (Vmod_exp2 DD)

/-- **Row 2 — compact `M`** (selection-freeze row 4), at `Vmod`. -/
theorem isRightSeparating_vmod_mCompactFam {n α h q : ℕ} (hq : Even q)
    {gen : Generator (2 + 2 * h) → Γ} {J : Set (Generator (2 + 2 * h))}
    {c : Generator (2 + 2 * h) → DD.C0} (hc : ∀ i, rhoC (gen i) = c i)
    (hpres : IsAdmissibleMarkedPresentation Γ gen
      (gammaFam (2 + 2 * h) q (Words.MCompact.mCompactW α h)) J)
    (hwild2 : IsWildTwo J c)
    (hsd : IsSelfDualN n c (MCompact.mCompactFam α h q (omega2Exp (vmodLevel DD))) DD.Vmod) :
    IsRightSeparating Γ DD.Vmod :=
  isRightSeparating_of_selfDualN rhoC hcompat hc hpres hwild2
    (resolvesAt_and_endpoint_mCompactFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLiftScal_dvd_heisExponent (A := DD.Vmod)) (α := α) hq).1
    (resolvesAt_and_endpoint_mCompactFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLift_dvd_heisExponent (A := DD.Vmod)) (α := α) hq).1
    (resolvesAt_and_endpoint_mCompactFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLiftDual_dvd_heisExponent (A := DD.Vmod)) (α := α) hq).1
    (resolvesAt_and_endpoint_mCompactFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_heisLift_dvd (A := DD.Vmod)) (α := α) hq).1
    hsd
    (resolvesAt_and_endpoint_mCompactFam (Q := HeisLift DD.Vmod DD.C0)
      vmodLevel_ne_zero vmodLevel_even (orderOf_heisLift_dvd (A := DD.Vmod)) (α := α) hq).2
    (Vmod_exp2 DD)

/-- **Row 3 — `L_sq`**, the R2-signed primary type-`L` word (selection-freeze row 1), at
`Vmod`. -/
theorem isRightSeparating_vmod_lSqFam {n h q : ℕ} (hq : Even q)
    {gen : Generator (2 * h + 1) → Γ} {J : Set (Generator (2 * h + 1))}
    {c : Generator (2 * h + 1) → DD.C0} (hc : ∀ i, rhoC (gen i) = c i)
    (hpres : IsAdmissibleMarkedPresentation Γ gen
      (gammaFam (2 * h + 1) q (Words.LSq.lSqW h)) J)
    (hwild2 : IsWildTwo J c)
    (hsd : IsSelfDualN n c (LSqStokes.lSqFam h q (omega2Exp (vmodLevel DD))) DD.Vmod) :
    IsRightSeparating Γ DD.Vmod :=
  isRightSeparating_of_selfDualN rhoC hcompat hc hpres hwild2
    (resolvesAt_and_endpoint_lSqFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLiftScal_dvd_heisExponent (A := DD.Vmod)) hq).1
    (resolvesAt_and_endpoint_lSqFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLift_dvd_heisExponent (A := DD.Vmod)) hq).1
    (resolvesAt_and_endpoint_lSqFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLiftDual_dvd_heisExponent (A := DD.Vmod)) hq).1
    (resolvesAt_and_endpoint_lSqFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_heisLift_dvd (A := DD.Vmod)) hq).1
    hsd
    (resolvesAt_and_endpoint_lSqFam (Q := HeisLift DD.Vmod DD.C0)
      vmodLevel_ne_zero vmodLevel_even (orderOf_heisLift_dvd (A := DD.Vmod)) hq).2
    (Vmod_exp2 DD)

/-- **Row 4 — procyclic `M`**, at an `ω₂`-only `η`-display (selection-freeze row 5), at
`Vmod`. -/
theorem isRightSeparating_vmod_mpcFam {n α r pp h q : ℕ} (hα : 1 ≤ α) (hq : Even q)
    {η : Words.Mpc.EtaDisplay} (hη : η.IsOmega2Only)
    {gen : Generator (2 + 2 * h) → Γ} {J : Set (Generator (2 + 2 * h))}
    {c : Generator (2 + 2 * h) → DD.C0} (hc : ∀ i, rhoC (gen i) = c i)
    (hpres : IsAdmissibleMarkedPresentation Γ gen
      (gammaFam (2 + 2 * h) q (Words.Mpc.mpcW α r pp η h)) J)
    (hwild2 : IsWildTwo J c)
    (hsd : IsSelfDualN n c (MProcyclic.mpcFam α r pp h q (omega2Exp (vmodLevel DD)) η)
      DD.Vmod) :
    IsRightSeparating Γ DD.Vmod :=
  isRightSeparating_of_selfDualN rhoC hcompat hc hpres hwild2
    (resolvesAt_and_endpoint_mpcFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLiftScal_dvd_heisExponent (A := DD.Vmod)) hα hq hη).1
    (resolvesAt_and_endpoint_mpcFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLift_dvd_heisExponent (A := DD.Vmod)) hα hq hη).1
    (resolvesAt_and_endpoint_mpcFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLiftDual_dvd_heisExponent (A := DD.Vmod)) hα hq hη).1
    (resolvesAt_and_endpoint_mpcFam vmodLevel_ne_zero vmodLevel_even
      (orderOf_heisLift_dvd (A := DD.Vmod)) hα hq hη).1
    hsd
    (resolvesAt_and_endpoint_mpcFam (Q := HeisLift DD.Vmod DD.C0)
      vmodLevel_ne_zero vmodLevel_even (orderOf_heisLift_dvd (A := DD.Vmod)) hα hq hη).2
    (Vmod_exp2 DD)

/-- **Row 5 — noncompact/procyclic `N`**, at CB-FR2's two-valued resolver (selection-freeze
row 3, the corrected `L_c` row), at `Vmod`.  As in CB-VAR §9 the row costs nothing extra: the
level is chosen at the target, so CB-FR's "no honest constant resolver at level `6`" does not
bite. -/
theorem isRightSeparating_vmod_npcFamOf {n α r h q : ℕ} (hα : 1 ≤ α) (hq : Even q)
    (d : GQ2.Dyadic.EtaData) (E₂ : ℤ_[2] → ℤ)
    {gen : Generator (2 + 2 * h) → Γ} {J : Set (Generator (2 + 2 * h))}
    {c : Generator (2 + 2 * h) → DD.C0} (hc : ∀ i, rhoC (gen i) = c i)
    (hpres : IsAdmissibleMarkedPresentation Γ gen
      (gammaFam (2 + 2 * h) q (Words.Npc.npcW α r h d)) J)
    (hwild2 : IsWildTwo J c)
    (hsd : IsSelfDualN n c (npcFamOf α r h q d (npcResolver (vmodLevel DD) d) E₂) DD.Vmod) :
    IsRightSeparating Γ DD.Vmod :=
  isRightSeparating_of_selfDualN rhoC hcompat hc hpres hwild2
    (resolvesAt_and_endpoint_npcFamOf vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLiftScal_dvd_heisExponent (A := DD.Vmod)) hα hq d E₂).1
    (resolvesAt_and_endpoint_npcFamOf vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLift_dvd_heisExponent (A := DD.Vmod)) hα hq d E₂).1
    (resolvesAt_and_endpoint_npcFamOf vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLiftDual_dvd_heisExponent (A := DD.Vmod)) hα hq d E₂).1
    (resolvesAt_and_endpoint_npcFamOf vmodLevel_ne_zero vmodLevel_even
      (orderOf_heisLift_dvd (A := DD.Vmod)) hα hq d E₂).1
    hsd
    (resolvesAt_and_endpoint_npcFamOf (Q := HeisLift DD.Vmod DD.C0)
      vmodLevel_ne_zero vmodLevel_even (orderOf_heisLift_dvd (A := DD.Vmod)) hα hq d E₂).2
    (Vmod_exp2 DD)

/-- **Row 4', the procyclic-`M` `.hat` display** — outside the `ω₂`-only fragment, sharing row
5's resolver — at `Vmod`. -/
theorem isRightSeparating_vmod_mpcFamOf_hat {n α r pp h q : ℕ} (hα : 1 ≤ α) (hq : Even q)
    (num den : ℤ) (E₂ : ℤ_[2] → ℤ)
    {gen : Generator (2 + 2 * h) → Γ} {J : Set (Generator (2 + 2 * h))}
    {c : Generator (2 + 2 * h) → DD.C0} (hc : ∀ i, rhoC (gen i) = c i)
    (hpres : IsAdmissibleMarkedPresentation Γ gen
      (gammaFam (2 + 2 * h) q (Words.Mpc.mpcW α r pp (.hat num den) h)) J)
    (hwild2 : IsWildTwo J c)
    (hsd : IsSelfDualN n c (mpcFamOf α r pp h q (.hat num den)
      (npcResolver (vmodLevel DD) ⟨num, den⟩) E₂) DD.Vmod) :
    IsRightSeparating Γ DD.Vmod :=
  isRightSeparating_of_selfDualN rhoC hcompat hc hpres hwild2
    (resolvesAt_and_endpoint_mpcFamOf_hat vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLiftScal_dvd_heisExponent (A := DD.Vmod)) hα hq num den E₂).1
    (resolvesAt_and_endpoint_mpcFamOf_hat vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLift_dvd_heisExponent (A := DD.Vmod)) hα hq num den E₂).1
    (resolvesAt_and_endpoint_mpcFamOf_hat vmodLevel_ne_zero vmodLevel_even
      (orderOf_wordLiftDual_dvd_heisExponent (A := DD.Vmod)) hα hq num den E₂).1
    (resolvesAt_and_endpoint_mpcFamOf_hat vmodLevel_ne_zero vmodLevel_even
      (orderOf_heisLift_dvd (A := DD.Vmod)) hα hq num den E₂).1
    hsd
    (resolvesAt_and_endpoint_mpcFamOf_hat (Q := HeisLift DD.Vmod DD.C0)
      vmodLevel_ne_zero vmodLevel_even (orderOf_heisLift_dvd (A := DD.Vmod)) hα hq num den E₂).2
    (Vmod_exp2 DD)

end Rows

end VmodBranches

end GQ2.Dyadic.Count
