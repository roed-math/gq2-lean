/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using Claude Opus-5
-/
module

public import GQ2.Dyadic.Count.Compare
public import GQ2.Dyadic.AdmissibleR
public import GQ2.Dyadic.GammaRHom

@[expose] public section

/-!
# `Γ_R` is an admissibly marked presentation (dyadic campaign, tickets CB-MP, CB-TR)

CB-1 proved the count lane's comparison isomorphism `z1Equiv` degree-generically over an abstract
carrier, against a hypothesis class `IsMarkedPresentation` whose clause (iii) reads *every*
relator-killing marking of a finite discrete group extends over `Γ`.  It left the instance for
`GammaR n q R` unbuilt.

**That instance does not exist, and cannot: the plain clause (iii) is false at `Γ_R`.**  GR1
redefined `GammaR` as the admissible limit `F ⧸ N_R`, the pro-`2` clause on the wild part being
part of the definition (`GQ2/Dyadic/AdmissibleR.lean` §3).  The plain clause is *equivalent* to
being the bare presentation `GammaBare`, and CB-W's `ℤ/3` markings (`Count/Wild.lean` §2–§4) kill
both relators while sending a wild letter to an element of order `3`; they extend over
`GammaBare` (`Count.testHom`) and provably not over `Γ_R` — §5 below re-derives the obstruction
self-containedly.

So this file builds the **restricted** instance, of `Count.IsAdmissibleMarkedPresentation`, whose
clause (iii) asks only for markings satisfying `Count.IsWildTwo` — the normal closure of the
images of the wild letters is a `2`-group.  That property is CB-1's with (iii) weakened, and
`Count.IsMarkedPresentation.toAdmissible` records that the plain class implies it.

## ⚠ The seam is gone (ticket CB-TR)

CB-MP shipped this file with one undischarged hypothesis, `ResolvesGammaRelators n q R w`: the
word lane's `heisToFree`-resolved family `w` and the profinite relator set `gammaRelators n q R`
cut out the same closed normal subgroup of `F`.  CB-RES then **refuted** it: `ω₂` is a profinite
exponent, `Count.zpowHat_omega2_ne_zpow` shows no integer represents it in `F`, and
`Count.lift_gammaGen_nCompactFam_ne_one` shows the resolved relator is a nontrivial element of
`Γ_R` itself — so the hypothesis is not merely unproved but false at the intrinsic branch words,
and the refuting characters are `2`-groups, so the admissibility restriction does not rescue it.

The resolution is that the resolver is **target-dependent** and must be chosen per target, which
clause (iii) already quantifies over.  `Count.IsAdmissibleMarkedPresentation` now carries the
intrinsic family `W : ρ → PWord ι` and reads it with `PWord.eval` *inside each finite discrete
target*; `PWord.eval_eq_evalNat_of_dvd` resolves `ω₂` there at `omega2Exp N`.  Consequently:

* **the instance below has no hypotheses** — the relators of `Γ_R` are `gammaFam n q R` on the
  nose, and both clauses are one application of `Marking.map_eval`;
* the word lane's family enters only through `Count.ResolvesAt`, at the single target the count is
  taken in, and that is a *theorem* (`Count.resolvesAt_heisToFree`), §7.5;
* `ResolvesGammaRelators` survives in §3 as a **retired** definition, kept because
  `Count/Resolve.lean` states its refutations against it.

## What this file lands

* **§1** `wildAlphabet n = {x₀, …, x_n} ⊆ Generator n`, the distinguished subset `J` that
  instantiates the restricted class, and its two image lemmas (one of which identifies
  `AdmissibleR.wildFree n` as its image upstairs).
* **§2** `freeToProf`, the canonical `FreeGroup X →* F(X)`, and `comp_freeToProf`.  Retired with
  §3, and kept for the same reason.
* **§3** `ResolvesGammaRelators` — **retired**, see above.
* **§4** `gammaFam n q R = ![tameRelW n q, R]`, the intrinsic relator family, and the instance
  `isAdmissibleMarkedPresentation_gammaR`, **hypothesis-free**, built on GR1's machine:
  `gammaLift` for the lift, with `hrel` from `Marking.map_eval` and `hcore` from `IsWildTwo`
  transported through `Subgroup.map_normalClosure_le`.
* **§5** the discharge of `z1Equiv`'s side condition `hwild2` at `Γ_R`:
  `isWildTwo_gammaGen_of_surjective`, from GR1's `isPGroup_two_wildNormalClosure`.  Surjectivity
  of `ρ` — already a hypothesis of `tcocycle_cardN`/`hZcardN` — is exactly what is needed.
  **Unchanged by CB-TR.**
* **§6** the sanity check that the restriction is **not vacuous**: `not_isWildTwo_zmodThree`, no
  marking into `ℤ/3` with a surviving wild letter is admissible.  CB-W's `testMarking n c d` is
  of that shape for the exponents `exists_test_exponents` produces, so the restricted clause
  excludes precisely the counterexamples, and nothing else.
* **§7** the discharges of `z1Equiv`'s other side condition `hA₂` at the two recursion
  modules: `D.T` and `DD.Vmod` are `2`-torsion, from `RadicalCoverData.helem`.  **Unchanged by
  CB-TR.**
* **§7.5** the target-resolution lemmas: `resolvesAt_gammaFam`, `nCompactFam_eq_gammaFam`,
  `resolvesAt_nCompactFam`, and the two arithmetic pins — `omega2Exp_six` (`e = 3` is `omega2Exp
  6`, hence correct at exactly the targets of exponent dividing `6`) and `omega2Exp_two_pow`
  (`e = 1` is the resolver at **every** `2`-group target, which is the case the count lane is in).
* **§8** the pilot compositions at `Γ_R`, in two forms: with the target resolution as a hypothesis
  (generic `R`), and with it discharged at the **intrinsic** compact-`N` word.  Both forms are
  **level-generic** (ticket CB-LV): the resolver is a parameter `e` with `Odd e`, and the
  discharged form reads it off a nonzero even level `N` as `omega2Exp N`.  The literal pins
  `e = 3` / `orderOf x ∣ 6` are gone — CB-FR2 refuted their source.
* the five frozen branch families are `Count/Frozen.lean`, a leaf: each is a specialization of
  §4's instance at its own intrinsic word, with no hypothesis.

## Axiom posture

`sorry`-free, **no new axiom**; every headline `#print axioms` is the standard three.  The two
`decide`s in §6 are kernel `decide`s in the three-element group.
-/

namespace GQ2.Dyadic

namespace Count

open GQ2 GQ2.FoxH GQ2.Dyadic ContCoh
open GQ2.SectionEight GQ2.SectionEight.CentralObstruction GQ2.SectionEight.AffineTLift
open GQ2.SectionEight.RadicalEdgeGammaA

/-! ## §1 The distinguished letters

`IsAdmissibleMarkedPresentation` is parametrized by a set `J ⊆ ι` of letters whose normal closure
the admissibility clause constrains.  For the campaign's alphabet that set is the wild block. -/

section WildLetters

variable {n : ℕ}

/-- The **wild letters** `{x₀, …, x_n}` of `Generator n`, as a subset — the value of the
`IsAdmissibleMarkedPresentation` parameter `J` for every branch of the campaign. -/
/- ORCHESTRATOR RENAME 2026-08-01: this was `wildLetters`, which collides with
`Count/Wild.lean`'s `wildLetters (n q R) : Set (GammaR n q R)` — a genuinely different
object (group elements, not alphabet letters).  Renamed here because this file's notion is
the distinguished ALPHABET subset `J`; CB-W's keeps the old name. -/
def wildAlphabet (n : ℕ) : Set (Generator n) := Set.range (Generator.wild (n := n))

theorem wild_mem_wildAlphabet (i : Fin (n + 1)) : Generator.wild i ∈ wildAlphabet n := ⟨i, rfl⟩

/-- The image of the wild block under any marking is the range of its wild values.  This is the
shape every `IsPGroup` statement about `J` is really about. -/
theorem image_wildAlphabet {G : Type*} (f : Generator n → G) :
    f '' wildAlphabet n = Set.range fun i : Fin (n + 1) => f (Generator.wild i) := by
  rw [wildAlphabet, ← Set.range_comp]
  rfl

/-- `AdmissibleR.wildFree n` — the wild letters upstairs in `F`, which is what
`IsAdmissibleU`'s pro-`2` clause is stated about — is the image of `wildAlphabet n` under the
tautological marking. -/
theorem image_wildAlphabet_of :
    (FreeProfiniteGroup.of (X := Generator n)) '' wildAlphabet n = wildFree n :=
  image_wildAlphabet _

end WildLetters

/-! ## §2 The free group inside the free profinite group

CB-1's seam has a trivial half and a hard half.  The trivial half is this: there *is* a canonical
`FreeGroup X →* F(X)`, and a continuous hom out of `F(X)` restricts along it to the `FreeGroup`
lift of its own marking.  (The hard half is §3.) -/

section FreeToProf

/-- The canonical map from the discrete free group into its profinite completion.  The repo has
been inlining this as a `set` (seven copies: `FinitelyGenerated.lean:69`, `Prop32.lean:70`,
`TameQuotientK.lean:303`, …); it is named once here because §3 quantifies over its values. -/
noncomputable def freeToProf (X : Type) : FreeGroup X →* ((FreeProfiniteGroup X) : Type) :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (FreeGroup X))).hom

@[simp] theorem freeToProf_of (X : Type) (x : X) :
    freeToProf X (FreeGroup.of x) = FreeProfiniteGroup.of x := rfl

/-- **Restriction along `freeToProf` is `FreeGroup.lift` of the marking.**  Both sides are
homomorphisms out of `FreeGroup X` agreeing on the letters. -/
theorem comp_freeToProf {X : Type} {Q : Type*} [Group Q]
    (φ : ((FreeProfiniteGroup X) : Type) →* Q) (v : FreeGroup X) :
    φ (freeToProf X v) = FreeGroup.lift (fun x => φ (FreeProfiniteGroup.of x)) v := by
  have h : φ.comp (freeToProf X) = FreeGroup.lift fun x => φ (FreeProfiniteGroup.of x) := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rfl
  exact congrArg (fun ψ : FreeGroup X →* Q => ψ v) h

end FreeToProf

/-! ## §3 The retired seam

⚠ **Nothing below this heading is used any more.**  `ResolvesGammaRelators` was CB-MP's name for
the seam: *one* `FreeGroup`-family agreeing with the intrinsic relators inside `F`.  CB-RES
proved that unachievable — `Count.zpowHat_omega2_ne_zpow` shows `Y ^ᶻ ω₂ ≠ Y ^ k` for every
integer `k`, so the `ω₂`-carrying branch words have no integer-resolved twin in `F` at all — and
`Count.lift_gammaGen_nCompactFam_ne_one` sharpens that to: the word-lane relator is a *nontrivial
element of `Γ_R`*.

The structure is kept because `Count/Resolve.lean` states its refutations against it.  The
presentation of §4 does not mention it: clause (ii)/(iii) of
`Count.IsAdmissibleMarkedPresentation` now read the intrinsic `PWord` relators **at each finite
discrete target**, where `PWord.eval` resolves `ω₂` correctly on its own, and the word lane's
family enters only through `Count.ResolvesAt`, a per-target statement that is a *theorem*
(`Count.resolvesAt_heisToFree`) rather than a hypothesis. -/

section Resolves

variable {n q : ℕ} {R : PWord (Generator n)} {κ : Type*}

/-- **The word-lane family and the profinite relators cut out the same closed normal subgroup.**

`fam_mem` says the family dies wherever the relators do; `rel_mem` says the relators die wherever
the family does.

⚠ **Retired** (see the section heading): this is the global identification CB-RES refuted, and no
declaration in the count lane consumes it any more. -/
structure ResolvesGammaRelators (n q : ℕ) (R : PWord (Generator n))
    (w : κ → FreeGroup (Generator n)) : Prop where
  /-- Each word-lane relator lies in the closed normal closure of the profinite relator set. -/
  fam_mem : ∀ k, freeToProf (Generator n) (w k) ∈ relatorSubgroup (gammaRelators n q R)
  /-- Each profinite relator lies in the closed normal closure of the word-lane family. -/
  rel_mem : ∀ r ∈ gammaRelators n q R, r ∈ (Subgroup.normalClosure
    (Set.range fun k => freeToProf (Generator n) (w k))).topologicalClosure

/-- **The sufficient condition a branch checks**: the family's profinite images are *exactly* the
two relators.  For a two-relator family `![w₀, w₁]` this is the pair of equations
`freeToProf w₀ = tameRelatorGen n q` and `freeToProf w₁ = (freeMarking n).eval R`. -/
theorem ResolvesGammaRelators.of_range_eq {w : κ → FreeGroup (Generator n)}
    (h : (Set.range fun k => freeToProf (Generator n) (w k)) = gammaRelators n q R) :
    ResolvesGammaRelators n q R w where
  fam_mem k :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (h ▸ Set.mem_range_self k))
  rel_mem _ hr :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (h ▸ hr))

/-- **The two-relator form**, which is the shape every frozen branch has: `Γ_R` has two relators,
so a `Fin 2`-indexed word-lane family resolves them as soon as its two profinite images are the
tame relator and `R`.  This also witnesses that `ResolvesGammaRelators` is *satisfiable* — take
any `R` whose `PWord` carries no genuine profinite exponent, so that `(freeMarking n).eval R` is
literally a `freeToProf` image. -/
theorem ResolvesGammaRelators.of_two {v : Fin 2 → FreeGroup (Generator n)}
    (h0 : freeToProf (Generator n) (v 0) = tameRelatorGen n q)
    (h1 : freeToProf (Generator n) (v 1) = (freeMarking n).eval R) :
    ResolvesGammaRelators n q R v :=
  ResolvesGammaRelators.of_range_eq <| by
    rw [TopGen.range_fin_two, h0, h1]
    rfl

end Resolves

/-! ## §4 The intrinsic relator family, and the instance

`Γ_R` is cut out by the *set* `gammaRelators n q R = {tameRelatorGen n q, (freeMarking n).eval R}`;
the presentation interface wants a *family of `PWord`s*.  `gammaFam n q R = ![tameRelW n q, R]` is
that family, and `freeMarking_eval_gammaFam` says its profinite denotations at the tautological
marking are exactly the two relators.  From there both clauses are one application of `PWord`
naturality (`Marking.map_eval`, F2):

* `rel` at a finite discrete quotient `φ` — evaluate `gammaFam` at `φ ∘ gammaGen`, which is the
  free marking pushed along `φ ∘ gammaMk`, so it is `φ (gammaMk (relator)) = φ 1 = 1`;
* `extend` at a relator-killing marking `f` — evaluate at the classifying map of `f`, which turns
  `hf` into `hrel`, and then `gammaLift`.

⚠ **No hypothesis.**  CB-MP's `hres : ResolvesGammaRelators n q R w` is gone, and not because it
was assumed away: with the relators read *at the target* there is no integer resolver to choose,
so there is nothing left to reconcile.  `hcore` is still `gammaLift`'s third argument and still
comes from the restricted clause's own `IsWildTwo` hypothesis — the admissibility restriction is
untouched by this change. -/

section Instance

variable {n q : ℕ} {R : PWord (Generator n)} {κ : Type*}

/-! ⚠ **De-duplicated (ticket CB-DD).**  The `gen_top` input below used to be a local
`gammaGen_topGen`; it is now `GQ2.Dyadic.topGen_gammaR` (`GQ2/Dyadic/GammaRHom.lean` §2), which
this file imports.  The statement and proof were verbatim identical. -/

/-- A word-lane relator dies in `Γ_R` as soon as it lies in the relator subgroup.  (Retired with
§3: no clause of the presentation is stated in `FreeGroup` any more.) -/
theorem lift_gammaGen_eq_one {v : FreeGroup (Generator n)}
    (hv : freeToProf (Generator n) v ∈ relatorSubgroup (gammaRelators n q R)) :
    FreeGroup.lift (gammaGen n q R) v = 1 := by
  have h : FreeGroup.lift (gammaGen n q R) v = gammaMk n q R (freeToProf (Generator n) v) :=
    (comp_freeToProf (gammaMk n q R).toMonoidHom v).symm
  rw [h]
  exact gammaMk_eq_one_iff.mpr (relatorSubgroup_le_NR hv)

/-- **The intrinsic relator family of `Γ_R`**: the tame word `τ^σ (τ^q)⁻¹` and the branch word
`R`, as reflected `PWord`s.  This — not any `heisToFree`-resolution of it — is what the
presentation is a presentation *by*. -/
def gammaFam (n q : ℕ) (R : PWord (Generator n)) : Fin 2 → PWord (Generator n) :=
  ![Certificates.tameRelW n q, R]

@[simp] theorem gammaFam_zero (n q : ℕ) (R : PWord (Generator n)) :
    gammaFam n q R 0 = Certificates.tameRelW n q := rfl

@[simp] theorem gammaFam_one (n q : ℕ) (R : PWord (Generator n)) : gammaFam n q R 1 = R := rfl

/-- The tame word carries no profinite exponent at all. -/
@[simp] theorem isOmega2Only_tameRelW (n q : ℕ) :
    (Certificates.tameRelW n q).IsOmega2Only := ⟨⟨trivial, trivial⟩, trivial⟩

/-- The intrinsic family is `ω₂`-only as soon as the branch word is. -/
theorem isOmega2Only_gammaFam (n q : ℕ) {R : PWord (Generator n)} (hR : R.IsOmega2Only) :
    ∀ k, (gammaFam n q R k).IsOmega2Only := by
  intro k
  match k with
  | 0 => exact isOmega2Only_tameRelW n q
  | 1 => exact hR

/-- **The family's profinite denotations are the relators of `Γ_R`.** -/
theorem freeMarking_eval_gammaFam (n q : ℕ) (R : PWord (Generator n)) (k : Fin 2) :
    (freeMarking n).eval (gammaFam n q R k) ∈ gammaRelators n q R := by
  match k with
  | 0 =>
      rw [gammaFam_zero, Certificates.freeMarking_eval_tameRelW]
      exact Set.mem_insert _ _
  | 1 => exact Set.mem_insert_of_mem _ rfl

/-- **Naturality, in the shape both clauses use**: pushing the free-marking denotation of a word
along a continuous hom out of `F` is evaluating the word at the hom's own marking.  This is
`Marking.map_eval` with the two `Marking` wrappers unfolded. -/
theorem map_freeMarking_eval {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [Finite Q] (ψ : ContinuousMonoidHom ((FreeProfiniteGroup (Generator n)) : Type) Q)
    (v : PWord (Generator n)) :
    ψ ((freeMarking n).eval v) = PWord.eval (fun g => ψ (FreeProfiniteGroup.of g)) v :=
  Marking.map_eval ψ (freeMarking n) v

/-- **`Γ_R` is an admissibly marked presentation, unconditionally.**

`Γ_R` is presented by its own generators modulo its own relator family, with the wild block as
the distinguished letters.  This is the instance `z1Equiv` consumes, and it has **no
hypotheses** — the seam CB-1 flagged and CB-MP named was an artefact of stating the relators in
`FreeGroup`, where `ω₂` cannot be written.

⚠ The **plain** class `IsMarkedPresentation` is *not* available here, and the failure is not an
artefact of this proof: `Count.not_isWildTwo_zmodThree` (§6) exhibits, for every `n ≥ 1`, the
markings clause (iii) would have to extend and cannot. -/
theorem isAdmissibleMarkedPresentation_gammaR (n q : ℕ) (R : PWord (Generator n)) :
    IsAdmissibleMarkedPresentation ((GammaR n q R) : Type) (gammaGen n q R) (gammaFam n q R)
      (wildAlphabet n) where
  gen_top := topGen_gammaR n q R
  rel := by
    intro Q _ _ _ _ φ k
    have hcomp : ∀ g : Generator n,
        (φ.comp (gammaMk n q R)) (FreeProfiniteGroup.of g) = φ (gammaGen n q R g) := fun _ => rfl
    rw [show (fun i => φ (gammaGen n q R i))
        = fun g => (φ.comp (gammaMk n q R)) (FreeProfiniteGroup.of g) from (funext hcomp).symm,
      ← map_freeMarking_eval (φ.comp (gammaMk n q R))]
    show φ (gammaMk n q R ((freeMarking n).eval (gammaFam n q R k))) = 1
    rw [relator_gammaMk_eq_one (freeMarking_eval_gammaFam n q R k), map_one]
  extend := by
    intro Q _ _ _ _ f hf hw2
    -- the classifying map of `f` out of the free profinite group, at the plain carrier instances
    -- (the type ascription is load-bearing, exactly as for `Count.testBaseHom`)
    let φ : ContinuousMonoidHom ((FreeProfiniteGroup (Generator n)) : Type) Q :=
      ((FreeProfiniteGroup.homEquiv (Generator n) (ProfiniteGrp.of Q)).symm f).hom
    have hφ_of : ∀ g : Generator n, φ.toMonoidHom (FreeProfiniteGroup.of g) = f g := fun g =>
      FreeProfiniteGroup.homEquiv_symm_of _ _ _
    have hφfun : (fun g => φ.toMonoidHom (FreeProfiniteGroup.of g)) = f := funext hφ_of
    -- the relators die: the family does, and naturality moves that to the relators
    have hfam : ∀ k, φ ((freeMarking n).eval (gammaFam n q R k)) = 1 := by
      intro k
      rw [map_freeMarking_eval φ, show (fun g => φ (FreeProfiniteGroup.of g)) = f from hφfun]
      exact hf k
    have hrel : ∀ r ∈ gammaRelators n q R, φ r = 1 := by
      intro r hr
      simp only [gammaRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · have h := hfam 0
        rwa [gammaFam_zero, Certificates.freeMarking_eval_tameRelW] at h
      · exact hfam 1
    -- the wild-`2` clause of `gammaLift`, from the restricted clause's own hypothesis
    have himg : ⇑φ.toMonoidHom '' wildFree n = f '' wildAlphabet n := by
      rw [← image_wildAlphabet_of, ← Set.image_comp,
        show ⇑φ.toMonoidHom ∘ (FreeProfiniteGroup.of (X := Generator n)) = f from hφfun]
    have hw2' : IsPGroup 2 (Subgroup.normalClosure (f '' wildAlphabet n)) := hw2
    have hle : (Subgroup.normalClosure (wildFree n)).map φ.toMonoidHom
        ≤ Subgroup.normalClosure (f '' wildAlphabet n) :=
      (Subgroup.map_normalClosure_le _ _).trans (le_of_eq (congrArg Subgroup.normalClosure himg))
    have hcore : ∀ V : OpenNormalSubgroup Q, IsPGroup 2 ((Subgroup.normalClosure (wildFree n)).map
        ((QuotientGroup.mk' V.toSubgroup).comp φ.toMonoidHom)) := by
      intro V
      rw [← Subgroup.map_map]
      exact (hw2'.to_le hle).map _
    exact ⟨gammaLift n q R φ hrel hcore,
      fun g => (gammaLift_gammaMk n q R φ hrel hcore (FreeProfiniteGroup.of g)).trans (hφ_of g)⟩

end Instance

/-! ## §5 Discharging `z1Equiv`'s admissibility side condition

The restricted clause bites in exactly one place downstream — `Count.toZ1w_surjective`, which
needs `IsWildTwo J c` for the *lower* marking `c = ρ ∘ gen`.  At `Γ_R` that is a theorem, and it
is GR1's `isPGroup_two_wildNormalClosure` read at the open normal subgroup `ker ρ`.  The
surjectivity hypothesis is the one `tcocycle_cardN`/`hZcardN` already carry. -/

section Wild2

variable {n q : ℕ} {R : PWord (Generator n)} {Q : Type} [Group Q] [TopologicalSpace Q]
  [DiscreteTopology Q]

/-- **The pushed marking of `Γ_R` is admissible**, for every finite discrete quotient.  This is
the `hwild2` argument of `z1Equiv`, `tcocycle_cardN` and `hZcardN`. -/
theorem isWildTwo_gammaGen_of_surjective (rho : ContinuousMonoidHom ((GammaR n q R) : Type) Q)
    (hsurj : Function.Surjective rho) :
    IsWildTwo (wildAlphabet n) fun g => rho (gammaGen n q R g) := by
  -- `ker ρ`, as an open normal subgroup of `Γ_R`
  have hopen : IsOpen ((rho.toMonoidHom.ker : Subgroup _) : Set ((GammaR n q R) : Type)) :=
    (isOpen_discrete ({1} : Set Q)).preimage rho.continuous_toFun
  let W : OpenNormalSubgroup ((GammaR n q R) : Type) :=
    { toSubgroup := rho.toMonoidHom.ker, isOpen' := hopen }
  -- GR1's clause at `W`, moved from `normalClosure ∘ image` to `map`
  have hquot : IsPGroup 2 ((Subgroup.normalClosure
      (Set.range fun i : Fin (n + 1) => gammaGen n q R (.wild i))).map
        (QuotientGroup.mk' W.toSubgroup)) := by
    rw [Subgroup.map_normalClosure _ _ (QuotientGroup.mk'_surjective _)]
    exact isPGroup_two_wildNormalClosure W
  -- transfer across `ker (mk' W) = W = ker ρ`
  have hmap : IsPGroup 2 ((Subgroup.normalClosure
      (Set.range fun i : Fin (n + 1) => gammaGen n q R (.wild i))).map rho.toMonoidHom) :=
    isPGroup_map_of_ker_le (QuotientGroup.mk' W.toSubgroup) rho.toMonoidHom
      (le_of_eq (QuotientGroup.ker_mk' _)) hquot
  have hset : (fun g => rho (gammaGen n q R g)) '' wildAlphabet n
      = ⇑rho.toMonoidHom '' (Set.range fun i : Fin (n + 1) => gammaGen n q R (.wild i)) := by
    rw [image_wildAlphabet, ← Set.range_comp]
    rfl
  show IsPGroup 2 (Subgroup.normalClosure ((fun g => rho (gammaGen n q R g)) '' wildAlphabet n))
  rw [hset, ← Subgroup.map_normalClosure _ _ hsurj]
  exact hmap

/-- The form `tcocycle_cardN` and `hZcardN` want, with the marking presented as `c` through
their own `hc` hypothesis. -/
theorem isWildTwo_of_gammaGen {c : Generator n → Q}
    (rho : ContinuousMonoidHom ((GammaR n q R) : Type) Q) (hsurj : Function.Surjective rho)
    (hc : ∀ g, rho (gammaGen n q R g) = c g) : IsWildTwo (wildAlphabet n) c := by
  rw [← funext hc]
  exact isWildTwo_gammaGen_of_surjective rho hsurj

/-! ### Degree one through the actual finite image

`isWildTwo_gammaGen_of_surjective` is enough for the count lane, whose radical-cover maps are
surjective.  A source-cohomology proof, however, naturally quantifies over an arbitrary finite
continuous representation `rho`.  Requiring that representation to be onto would change the
theorem.

The correct repair is to replace `Q` temporarily by `rho.range`.  The range-restricted map is
surjective, its action on the coefficient module is the restriction of the `Q`-action, and the
word differential is unchanged by `heisD1_map_base`.  The resolver does not become a new
hypothesis: `ResolvesAt.pullback` restricts the given resolver along the injective map
`A ⋊ rho.range ↪ A ⋊ Q`. -/

/-- **`H¹` comparison for an arbitrary finite image of `GammaR`.**  This is `h1Equiv` with its
surjectivity-only admissibility seam discharged by factoring through `rho.range`.  The statement
retains the original arbitrary `rho : GammaR → Q`, the original `Q`-action on `A`, and exactly
the original resolver hypothesis at `WordLift A Q`; no surjectivity or normality of `rho.range`
in `Q` is assumed.

Normality really cannot be assumed here: the normal closure of the wild image in all of `Q` need
not be a `2`-group when `rho.range` is not normal.  The factorization avoids that false claim by
performing the presentation extension in the actual image group. -/
noncomputable def h1Equiv_gammaR_range
    [Finite Q]
    {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [DistribMulAction Q A] [DistribMulAction ((GammaR n q R) : Type) A]
    [ContinuousSMul ((GammaR n q R) : Type) A]
    [TopologicalSpace (WordLift A Q)] [DiscreteTopology (WordLift A Q)]
    {w : Fin 2 → FreeGroup (Generator n)}
    (rho : ContinuousMonoidHom ((GammaR n q R) : Type) Q)
    (hcompat : ∀ (γ : (GammaR n q R : Type)) (a : A), γ • a = rho γ • a)
    (hres : ResolvesAt (gammaFam n q R) w (WordLift A Q))
    (hA₂ : ∀ a : A, a + a = 0) :
    H1 ((GammaR n q R) : Type) A ≃+
      StokesH1
        (heisD0 (A := A) (fun i => rho (gammaGen n q R i)))
        (heisD1 (A := A) (fun i => rho (gammaGen n q R i)) w) := by
  let rhoR : ContinuousMonoidHom ((GammaR n q R) : Type) ↥rho.toMonoidHom.range :=
    { toMonoidHom := rho.toMonoidHom.rangeRestrict
      continuous_toFun := rho.continuous_toFun.subtype_mk _ }
  letI actR : DistribMulAction ↥rho.toMonoidHom.range A :=
    DistribMulAction.compHom A rho.toMonoidHom.range.subtype
  letI : TopologicalSpace (WordLift A ↥rho.toMonoidHom.range) := ⊥
  letI : DiscreteTopology (WordLift A ↥rho.toMonoidHom.range) := ⟨rfl⟩
  let inclR : ContinuousMonoidHom (WordLift A ↥rho.toMonoidHom.range) (WordLift A Q) :=
    ⟨wordLiftMapBase rho.toMonoidHom.range.subtype (fun _ _ => rfl),
      continuous_of_discreteTopology⟩
  have hinclR : Function.Injective inclR := by
    intro p p' hp
    apply WordLift.ext
    · exact congrArg (fun z : WordLift A Q => z.u) hp
    · exact Subtype.ext (congrArg (fun z : WordLift A Q => z.g) hp)
  have hresR :
      ResolvesAt (gammaFam n q R) w (WordLift A ↥rho.toMonoidHom.range) :=
    hres.pullback inclR hinclR
  have hcompatR : ∀ (γ : (GammaR n q R : Type)) (a : A), γ • a = rhoR γ • a := by
    intro γ a
    exact hcompat γ a
  have hwildR : IsWildTwo (wildAlphabet n) (fun i => rhoR (gammaGen n q R i)) :=
    isWildTwo_gammaGen_of_surjective rhoR rho.toMonoidHom.rangeRestrict_surjective
  let z1R := z1Equiv (C := ↥rho.toMonoidHom.range) rhoR hcompatR (fun _ => rfl)
    (isAdmissibleMarkedPresentation_gammaR n q R) hresR hA₂ hwildR
  have hd0 :
      heisD0 (A := A) (fun i => rhoR (gammaGen n q R i)) =
        heisD0 (A := A) (fun i => rho (gammaGen n q R i)) := by
    ext a i
    rfl
  have hd1 :
      heisD1 (A := A) (fun i => rhoR (gammaGen n q R i)) w =
        heisD1 (A := A) (fun i => rho (gammaGen n q R i)) w := by
    exact heisD1_map_base rho.toMonoidHom.range.subtype (fun _ _ => rfl) _ _
  let z1D := toZ1w rho hcompat (fun _ => rfl)
    (isAdmissibleMarkedPresentation_gammaR n q R) hres
  have hz1D_inj : Function.Injective z1D :=
    toZ1w_injective rho hcompat (fun _ => rfl)
      (isAdmissibleMarkedPresentation_gammaR n q R) hres
  have hz1D_surj : Function.Surjective z1D := by
    intro y
    let yR : ↥(heisD1 (A := A)
        (fun i => rhoR (gammaGen n q R i)) w).ker :=
      ⟨y.1, AddMonoidHom.mem_ker.mpr (by
        rw [hd1]
        exact AddMonoidHom.mem_ker.mp y.2)⟩
    obtain ⟨z, hz⟩ := z1R.surjective yR
    refine ⟨z, Subtype.ext ?_⟩
    have hzv := congrArg Subtype.val hz
    change (fun i ↦ z.1 (gammaGen n q R i)) = y.1
    change (fun i ↦ z.1 (gammaGen n q R i)) = y.1 at hzv
    exact hzv
  let eD : Z1 ((GammaR n q R) : Type) A ≃+
      ↥(heisD1 (A := A) (fun i => rho (gammaGen n q R i)) w).ker :=
    AddEquiv.ofBijective z1D ⟨hz1D_inj, hz1D_surj⟩
  have hmap :
      ((B1 ((GammaR n q R) : Type) A).addSubgroupOf
          (Z1 ((GammaR n q R) : Type) A)).map eD.toAddMonoidHom =
        (heisD0 (A := A) (fun i => rho (gammaGen n q R i))).range.addSubgroupOf
          (heisD1 (A := A) (fun i => rho (gammaGen n q R i)) w).ker := by
    have hcob : ∀ (m : A) (z : Z1 ((GammaR n q R) : Type) A),
        dZero ((GammaR n q R) : Type) A m = z.1 →
          evalGen (gammaGen n q R) z =
            heisD0 (A := A) (fun i => rho (gammaGen n q R i)) m := by
      intro m z hm
      funext i
      show z.1 (gammaGen n q R i) = rho (gammaGen n q R i) • m - m
      rw [← hm]
      show gammaGen n q R i • m - m = rho (gammaGen n q R i) • m - m
      rw [hcompat]
    ext y
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨z, ⟨m, hm⟩, rfl⟩
      exact ⟨m, (hcob m z hm).symm⟩
    · rintro ⟨m, hm⟩
      refine ⟨⟨dZero ((GammaR n q R) : Type) A m, B1_le_Z1 ⟨m, rfl⟩⟩,
        ⟨m, rfl⟩, Subtype.ext ?_⟩
      show evalGen (gammaGen n q R)
          (⟨dZero ((GammaR n q R) : Type) A m, B1_le_Z1 ⟨m, rfl⟩⟩ :
            Z1 ((GammaR n q R) : Type) A) = y.1
      rw [hcob m _ rfl, hm]
  exact QuotientAddGroup.congr _ _ eD hmap

/-- Representative formula for the arbitrary-image `GammaR` degree-one comparison.  The range
factorization is used only to prove that the direct evaluation map is surjective; the comparison
itself therefore sends a continuous cocycle class to the class of its values on the marked
generators without any transport cast. -/
@[simp] theorem h1Equiv_gammaR_range_H1mk
    [Finite Q]
    {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [DistribMulAction Q A] [DistribMulAction ((GammaR n q R) : Type) A]
    [ContinuousSMul ((GammaR n q R) : Type) A]
    [TopologicalSpace (WordLift A Q)] [DiscreteTopology (WordLift A Q)]
    {w : Fin 2 → FreeGroup (Generator n)}
    (rho : ContinuousMonoidHom ((GammaR n q R) : Type) Q)
    (hcompat : ∀ (γ : (GammaR n q R : Type)) (a : A), γ • a = rho γ • a)
    (hres : ResolvesAt (gammaFam n q R) w (WordLift A Q))
    (hA₂ : ∀ a : A, a + a = 0) (z : Z1 ((GammaR n q R) : Type) A) :
    h1Equiv_gammaR_range rho hcompat hres hA₂
        (H1mk ((GammaR n q R) : Type) A z) =
      stokesH1Mk
        (heisD0 (A := A) (fun i => rho (gammaGen n q R i)))
        (heisD1 (A := A) (fun i => rho (gammaGen n q R i)) w)
        (toZ1w rho hcompat (fun _ => rfl)
          (isAdmissibleMarkedPresentation_gammaR n q R) hres z) := rfl

end Wild2

/-! ## §6 The restriction is not vacuous

CB-W's counterexamples are markings into `ℤ/3` that kill both relators while leaving `x₀` or `x₁`
nontrivial (`Count.exists_test_exponents`).  Every such marking fails `IsWildTwo`, so the
restricted clause (iii) excludes exactly them — and the plain clause, which would have to extend
them over `Γ_R`, is refuted.

Stated for an arbitrary `ℤ/3`-marking rather than for `Count.testMarking` itself, so that the
statement is self-contained; `Count.testMarking n c d` at CB-W's exponents is an instance, its
`(.wild 0)` or `(.wild 1)` value being nontrivial by `exists_test_exponents`. -/

section NotVacuous

variable {n : ℕ}

/-- Cubing kills `ℤ/3` — kernel `decide` on a three-element group. -/
theorem pow_three_eq_one (y : ZmodThree) : y ^ 3 = 1 := by revert y; decide

/-- A `2`-group inside `ℤ/3` has no nontrivial element: `3 ∣ 2 ^ k` is false. -/
theorem not_isPGroup_two_of_mem_zmodThree {H : Subgroup ZmodThree} (hp : IsPGroup 2 H)
    {y : ZmodThree} (hy : y ∈ H) (hy1 : y ≠ 1) : False := by
  obtain ⟨k, hk⟩ := hp ⟨y, hy⟩
  have hk1 : y ^ 2 ^ k = 1 := congrArg Subtype.val hk
  have hord : orderOf y = 3 := by
    rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three _
      (orderOf_dvd_of_pow_eq_one (pow_three_eq_one y)) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hy1
    · exact h
  have hdvd : (3 : ℕ) ∣ 2 ^ k := by
    have h := orderOf_dvd_of_pow_eq_one hk1
    rwa [hord] at h
  have h32 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
  omega

/-- **The exclusion is real.**  No marking of the alphabet into `ℤ/3` with a surviving wild letter
is admissible — so no such marking is required to extend over `Γ_R`, and CB-W's are all of this
shape.  Contrast `Count.testHom`, which extends them over `GammaBare`. -/
theorem not_isWildTwo_zmodThree (f : Generator n → ZmodThree) {i : Fin (n + 1)}
    (hne : f (Generator.wild i) ≠ 1) : ¬ IsWildTwo (wildAlphabet n) f := fun hw2 =>
  not_isPGroup_two_of_mem_zmodThree hw2
    (Subgroup.subset_normalClosure ⟨Generator.wild i, wild_mem_wildAlphabet i, rfl⟩) hne

end NotVacuous

/-! ## §7 The `2`-torsion side condition, at the recursion's two modules

`z1Equiv`'s other new hypothesis, `hA₂ : ∀ a : A, a + a = 0`, is the campaign's standing spelling
of "`A` is an `𝔽₂`-module" (`GQ2/LocalLiftingDuality.lean:222`).  Both modules the count lane
feeds it are `2`-torsion by construction, so a branch never has to think about it: `T ≤ M` and
`M` is elementary abelian (`RadicalCoverData.helem`), and `V = M/T` is a quotient of `M`. -/

section TwoTorsion

variable {Bg : Type} [Group Bg] [Finite Bg]

/-- `D.T` is `2`-torsion: it sits inside the elementary abelian layer `M`. -/
theorem radT_add_self (D : RadicalCoverData Bg) (a : Additive ↥D.T) : a + a = 0 :=
  Additive.toMul.injective (Subtype.ext (D.helem _ (D.hTM (Additive.toMul a).2)))

/-- `DD.Vmod = M/T` is `2`-torsion: it is a quotient of the elementary abelian `M`. -/
theorem vmod_add_self {D : RadicalCoverData Bg} (DD : DescData D) (v : DD.Vmod) : v + v = 0 := by
  obtain ⟨m, hm⟩ := DD.hdesc_surj (Multiplicative.ofAdd v)
  have hmm : m * m = (1 : ↥D.M) := Subtype.ext (D.helem _ m.2)
  have h : Multiplicative.ofAdd (v + v) = (1 : Multiplicative DD.Vmod) := by
    rw [ofAdd_add, ← hm, ← map_mul, hmm, map_one]
  exact Multiplicative.ofAdd.injective h

end TwoTorsion

/-! ## §7.5 The word lane's family, resolved at a target

The one thing `z1Equiv` still wants from the word lane, and the *whole* of what the seam has
become: `Count.ResolvesAt (gammaFam n q R) w Q`, at the single target `Q` the count is taken in.
`Count.resolvesAt_heisToFree` discharges it for the family resolved at `omega2Exp N`, `N` any
exponent level of `Q`; the frozen branch families are exactly of that shape, so all that is left
per branch is to name an `N`.

`omega2Exp 6 = 3` is the arithmetic behind the frozen resolver: **`e = 3` is the correct resolver
at every target of exponent dividing `6`, and at no other**.  That is precisely CB-RES's point
read positively — the refuting characters land in `ℤ/8` and `ℤ/4` (exponent ∤ 6) and in `ℤ/3` for
the `e = 1` pin, i.e. outside the range where the pinned resolver is honest.

⚠ **The two pins are no longer how anything downstream is stated** (ticket CB-LV).  `∣ 6` reduces
to `∀ g : Bg ⧸ D.M, orderOf g ∣ 3` on the lower group and that is *false* at the campaign's own
witness datum (`Count/Frozen.lean` §8.1), while `∣ 2 ^ a` asks the counting target to be a
`2`-group, which it is not (it surjects onto the tame head).  `resolvesAt_nCompactFam` — generic
in `N` — is the honest statement, and it is what §8 and `Count/Frozen.lean` §10 both consume.
`resolvesAt_nCompactFam_three` and `resolvesAt_nCompactFam_one` are kept: both are true, both are
the sharpness statements `Count/Resolve.lean` argues against, and `Count/Scalar.lean` still names
the first. -/

section TargetResolution

variable {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]

/-- **The intrinsic family is resolved by its own `heisToFree` image at the target's level.** -/
theorem resolvesAt_gammaFam {N : ℕ} (hN : N ≠ 0) (hord : ∀ x : Q, orderOf x ∣ N)
    (n q : ℕ) {R : PWord (Generator n)} (hR : R.IsOmega2Only) :
    ResolvesAt (gammaFam n q R)
      (fun k => heisToFree (fun _ => (omega2Exp N : ℤ)) (fun _ => (omega2Exp N : ℤ))
        (gammaFam n q R k)) Q :=
  resolvesAt_heisToFree hN hord (isOmega2Only_gammaFam n q hR)

/-- The frozen compact-`N` family **is** the `heisToFree` image of the intrinsic family: both
entries agree on the nose, the tame one because `Certificates.tameRelW` is `gammaFam`'s first
entry by definition. -/
theorem nCompactFam_eq_gammaFam (α h q e : ℕ) :
    Certificates.nCompactFam α h q e
      = fun k => heisToFree (fun _ => (e : ℤ)) (fun _ => (e : ℤ))
        (gammaFam (2 + 2 * h) q (Words.nCompactW α h) k) := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl

/-- **The compact-`N` family resolves the relators of `Γ_R` at the intrinsic branch word**, at
every target whose elements are killed by `N`, when the resolver is chosen to be `omega2Exp N`.

Contrast `Count.not_resolves_nCompactFam`, which is CB-RES's refutation of the *global* statement
at the pinned `e = 3`.  Both are true; they are about different things. -/
theorem resolvesAt_nCompactFam {N : ℕ} (hN : N ≠ 0) (hord : ∀ x : Q, orderOf x ∣ N)
    (α h q : ℕ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.nCompactW α h))
      (Certificates.nCompactFam α h q (omega2Exp N)) Q := by
  rw [nCompactFam_eq_gammaFam]
  exact resolvesAt_gammaFam hN hord _ _ (Words.isOmega2Only_nCompact α h)

/-- `omega2Exp 6 = 3`: the frozen resolver, identified.  `v₂(6) = 1` and `6 / 2 = 3`, so the
representative is `3 ^ (2 ^ 0) % 6 = 3` — the unique `e < 6` with `e ≡ 1 (2)` and `e ≡ 0 (3)`. -/
theorem omega2Exp_six : omega2Exp 6 = 3 := by
  have hfac : (6 : ℕ).factorization 2 = 1 := by
    rw [show (6 : ℕ) = 2 ^ 1 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  norm_num [omega2Exp, hfac]

/-- **The frozen resolver `e = 3` is correct exactly where it should be**: at any target of
exponent dividing `6`.  This is the hypothesis-free form of the seam at the compact-`N` row. -/
theorem resolvesAt_nCompactFam_three (hord : ∀ x : Q, orderOf x ∣ 6) (α h q : ℕ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.nCompactW α h))
      (Certificates.nCompactFam α h q 3) Q := by
  have h := resolvesAt_nCompactFam (N := 6) (by norm_num) hord α h q
  rwa [omega2Exp_six] at h

/-- `omega2Exp (2 ^ a) = 1` for `a ≠ 0`: on a `2`-group, `ω₂` acts as the identity — it is the
idempotent that is `1` on the `2`-part, and there is nothing else for it to kill. -/
theorem omega2Exp_two_pow {a : ℕ} (ha : a ≠ 0) : omega2Exp (2 ^ a) = 1 := by
  have hfac : (2 ^ a).factorization 2 = a := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hpos : 0 < (2 : ℕ) ^ a := Nat.two_pow_pos a
  have hlt : (1 : ℕ) < 2 ^ a := Nat.one_lt_two_pow_iff.mpr ha
  rw [omega2Exp]
  simp only [hfac, if_neg ha, Nat.div_self hpos, one_pow, Nat.mod_eq_of_lt hlt]

/-- **At a `2`-group target the resolver is `1`.**

⚠ This, not `resolvesAt_nCompactFam_three`, is very likely the case the count lane is actually
in: the comparison is taken at the split group `A ⋊ C` with `A = Additive ↥D.T` elementary
abelian, so as soon as `C` is a `2`-group the target is one too — and there `e = 3` is correct
only if the exponent is `≤ 2`, while `e = 1` is correct always.  The frozen `e = 3` families are
honest at exponent dividing `6`; the `e = 1` pins (`Certificates.LSqStokes.lSqFam 0 4 1` is one)
are honest at every `2`-group.

This is CB-RES's refutation read positively: its witnesses land in `ℤ/8` and `ℤ/4`, which is
exactly where `omega2Exp = 1 ≠ 3`. -/
theorem resolvesAt_nCompactFam_one {a : ℕ} (ha : a ≠ 0) (hord : ∀ x : Q, orderOf x ∣ 2 ^ a)
    (α h q : ℕ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.nCompactW α h))
      (Certificates.nCompactFam α h q 1) Q := by
  have h := resolvesAt_nCompactFam (N := 2 ^ a) (Nat.two_pow_pos a).ne'
    hord α h q
  rwa [omega2Exp_two_pow ha] at h

end TargetResolution

/-! ## §8 The pilot composition, end to end

The point of the file, assembled: at the `√−2` pilot both `SourceDataN` field values hold **over
`Γ_R` itself**, with every hypothesis this file introduced discharged in place.  What a branch
still supplies is exactly what it supplied before the correction — `rho`/`theta` and their
compatibilities, surjectivity, the `StokesDuality` payload — plus the one genuinely new item, the
relator-resolution seam `hres`.

Read against `Count/Compare.lean` §8: the `hpres` argument is now `IsAdmissibleMarkedPresentation`
and comes from §4, `hA₂` from §7, `hwild2` from §5.  Nothing is left for CB-4 to invent.

⚠ **The resolver level is a parameter, not the literal `3`** (ticket CB-LV, following CB-FR2).
The pins `e = 3` and `orderOf x ∣ 6` this section used to carry were never facts about the
counting target: `omega2Exp_six` is the arithmetic a *constant* resolver needs in order to be
honest, and the residue `∀ g : Bg ⧸ D.M, orderOf g ∣ 3` that `6 = 2 · 3` reduces to is **false**
at the campaign's own witness datum — `Count/Frozen.lean` §8.1 refutes it with
`GQ2.CardH2GammaA.datum`, whose `Bg ⧸ D.M` has order `2`.  So the four theorems below are stated
at an arbitrary level instead:

* the two `_gammaR` wrappers take the resolver `e` together with `Odd e`, which is all the
  endpoint condition (`Certificates.nCompact_isStokesEndpoint`) ever wanted of it; they therefore
  compose `nCompact_tcocycle_card` / `nCompact_hZcard` directly, rather than
  `Count/Compare.lean`'s `sqrtNegTwo_*` specializations, which pin `e = 3` in their statements;
* the two `_nCompact` theorems take a **level** `N`, nonzero with a nontrivial `2`-part, and read
  the resolver off it as `omega2Exp N`; `Odd (omega2Exp N)` is `GQ2.omega2Exp_modEq_one` read
  modulo `2`.

**Nothing is weakened.**  The old statements are the `e = 3` and `N = 6` instances: `Odd 3` and
`(6).factorization 2 ≠ 0` are immediate, and `omega2Exp_six` turns the level-`6` family back into
the frozen `nCompactFam 2 0 2 3`.

The level the count lane actually runs at is the **split level** `2 · exp(Bg ⧸ D.M)`, which is
nonzero and even for free — the `2` is the lift level, i.e. the `2`-torsion of `Additive ↥D.T`
(§7's `radT_add_self`) showing up as a factor.  Both facts about it are stated downstream in
`Count/Frozen.lean` §8.2 (`Count.orderOf_wordLift_radT_dvd_exponent`,
`Count.splitLevel_ne_zero_and_even`), which is where they can be shared with the other four branch
rows; this file is *upstream* of `Count/Frozen.lean`, so the instantiation is taken there. -/

section PilotComposition

open GQ2.Dyadic.Certificates

variable {q : ℕ} {R : PWord (Generator 2)}
  {Bg : Type} [Group Bg] [TopologicalSpace Bg] [DiscreteTopology Bg] [Finite Bg]
  {D : RadicalCoverData Bg}

/-- **The `√−2` pilot's `tcocycle_card` field value, over `Γ_R`, at an arbitrary odd resolver.**
CB-1's `nCompact_tcocycle_card` with the restricted presentation, the `2`-torsion of `T` and the
admissibility of the lower marking all supplied here, and the endpoint condition supplied from
`Odd e` alone (`Certificates.nCompact_isStokesEndpoint`).

The frozen `e = 3` is the instance at `he := ⟨1, rfl⟩`; see the section heading for why it is no
longer the statement. -/
theorem sqrtNegTwo_tcocycle_card_gammaR {e : ℕ}
    [TopologicalSpace (Additive ↥D.T)] [DiscreteTopology (Additive ↥D.T)]
    [DistribMulAction ((GammaR 2 q R) : Type) (Additive ↥D.T)]
    [ContinuousSMul ((GammaR 2 q R) : Type) (Additive ↥D.T)]
    [TopologicalSpace (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    [DiscreteTopology (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    {t : Marking 2 (Bg ⧸ D.M)}
    (rho : ContinuousMonoidHom ((GammaR 2 q R) : Type) (Bg ⧸ D.M))
    (hcomp : ∀ (γ : ((GammaR 2 q R) : Type)) (a : Additive ↥D.T), γ • a = rho γ • a)
    (hc : ∀ g, rho (gammaGen 2 q R g) = t g)
    (hres : ResolvesAt (gammaFam 2 q R) (nCompactFam 2 0 2 e)
      (WordLift (Additive ↥D.T) (Bg ⧸ D.M)))
    (he : Odd e)
    (hsurj : Function.Surjective rho)
    (hd : StokesDuality (⇑t) (nCompactFam 2 0 2 e) (Additive ↥D.T)) :
    Nat.card (TCocycle D rho)
      = (standardNumerics 2).tMult (Nat.card (Additive ↥D.T))
        * Nat.card (fixedPts (Bg ⧸ D.M) (ElemDual (Additive ↥D.T))) :=
  nCompact_tcocycle_card (h := 0) rho hcomp hc (isAdmissibleMarkedPresentation_gammaR 2 q R) hres
    (radT_add_self D) (isWildTwo_of_gammaGen rho hsurj hc) hsurj hd
    (nCompact_isStokesEndpoint one_le_two even_two he)

/-- **The `√−2` pilot's `hZcard` field value, over `Γ_R`** — the `V`-side twin, likewise at an
arbitrary odd resolver. -/
theorem sqrtNegTwo_hZcard_gammaR {e : ℕ} {DD : DescData D}
    {E : Type} [Group E] [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace DD.Vmod] [DiscreteTopology DD.Vmod]
    [DistribMulAction E DD.Vmod] [DistribMulAction ((GammaR 2 q R) : Type) DD.Vmod]
    [TopologicalSpace (WordLift DD.Vmod E)] [DiscreteTopology (WordLift DD.Vmod E)]
    {t : Marking 2 E} {rho : ContinuousMonoidHom ((GammaR 2 q R) : Type) (Bg ⧸ D.M)}
    (theta : ContinuousMonoidHom ((GammaR 2 q R) : Type) E)
    (hround : ∀ (γ : ((GammaR 2 q R) : Type)) (v : DD.Vmod), rho0 DD rho γ • v = theta γ • v)
    (hact : ∀ (γ : ((GammaR 2 q R) : Type)) (v : DD.Vmod), γ • v = theta γ • v)
    (hc : ∀ g, theta (gammaGen 2 q R g) = t g)
    (hres : ResolvesAt (gammaFam 2 q R) (nCompactFam 2 0 2 e) (WordLift DD.Vmod E))
    (he : Odd e)
    (hsurj : Function.Surjective theta)
    (hd : StokesDuality (⇑t) (nCompactFam 2 0 2 e) DD.Vmod)
    (hsimple : IsSimpleModTwo E DD.Vmod) (hnt : ∃ (g : E) (v : DD.Vmod), g • v ≠ v) :
    Nat.card (VCocycle DD rho)
      = Nat.card DD.Vmod * (standardNumerics 2).h1Mult (Nat.card DD.Vmod) :=
  nCompact_hZcard (h := 0) theta hround hact hc (isAdmissibleMarkedPresentation_gammaR 2 q R) hres
    (vmod_add_self DD) (isWildTwo_of_gammaGen theta hsurj hc) hsurj hd
    (nCompact_isStokesEndpoint one_le_two even_two he) hsimple hnt

/-! ### The pilot, with the resolution discharged

At the *intrinsic* compact-`N` branch word — `R = Words.nCompactW 2 0`, so the group really is the
`Γ_R` of the `√−2` branch and not a lookalike — the resolution hypothesis is a theorem, given only
a **level** for the counting target: a nonzero `N` killing it, with a nontrivial `2`-part.  The
resolver is then not a number but a function of that level, `omega2Exp N`, and the two conditions
are exactly what the two halves need: `hN` and `hord` for the resolution
(`resolvesAt_nCompactFam`), `hN` and `hv` for the endpoint (`Odd (omega2Exp N)`).

At the count lane's own split target this pair costs nothing — the level is
`2 · exp(Bg ⧸ D.M)`, `hord` is the lift-level bound over the `2`-torsion module `Additive ↥D.T`
and `hv` is the lift level's own factor `2`.  Both are `Count/Frozen.lean` §8.2, downstream. -/

/-- **The `√−2` pilot's `tcocycle_card` field value at the intrinsic branch word**, with no
resolution hypothesis: at any level `N` killing the target, `omega2Exp N` resolves it, and `N`
having a nontrivial `2`-part makes that resolver odd, which is the endpoint condition.

The old `orderOf x ∣ 6` form is the `N = 6` instance (`omega2Exp_six` rewrites the family back to
the frozen `nCompactFam 2 0 2 3`); it is no longer the statement because its reduction
`∀ g : Bg ⧸ D.M, orderOf g ∣ 3` is refuted at the campaign's own witness datum. -/
theorem sqrtNegTwo_tcocycle_card_gammaR_nCompact {N : ℕ}
    [TopologicalSpace (Additive ↥D.T)] [DiscreteTopology (Additive ↥D.T)]
    [DistribMulAction ((GammaR 2 2 (Words.nCompactW 2 0)) : Type) (Additive ↥D.T)]
    [ContinuousSMul ((GammaR 2 2 (Words.nCompactW 2 0)) : Type) (Additive ↥D.T)]
    [TopologicalSpace (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    [DiscreteTopology (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    {t : Marking 2 (Bg ⧸ D.M)}
    (rho : ContinuousMonoidHom ((GammaR 2 2 (Words.nCompactW 2 0)) : Type) (Bg ⧸ D.M))
    (hcomp : ∀ (γ : ((GammaR 2 2 (Words.nCompactW 2 0)) : Type)) (a : Additive ↥D.T),
      γ • a = rho γ • a)
    (hc : ∀ g, rho (gammaGen 2 2 (Words.nCompactW 2 0) g) = t g)
    (hN : N ≠ 0) (hv : N.factorization 2 ≠ 0)
    (hord : ∀ x : WordLift (Additive ↥D.T) (Bg ⧸ D.M), orderOf x ∣ N)
    (hsurj : Function.Surjective rho)
    (hd : StokesDuality (⇑t) (nCompactFam 2 0 2 (omega2Exp N)) (Additive ↥D.T)) :
    Nat.card (TCocycle D rho)
      = (standardNumerics 2).tMult (Nat.card (Additive ↥D.T))
        * Nat.card (fixedPts (Bg ⧸ D.M) (ElemDual (Additive ↥D.T))) :=
  sqrtNegTwo_tcocycle_card_gammaR rho hcomp hc (resolvesAt_nCompactFam hN hord 2 0 2)
    (Nat.odd_iff.mpr ((omega2Exp_modEq_one hN hv).of_dvd (dvd_pow_self 2 hv))) hsurj hd

/-- **The `√−2` pilot's `hZcard` field value at the intrinsic branch word**, with no resolution
hypothesis — the `V`-side twin, at the same level pair. -/
theorem sqrtNegTwo_hZcard_gammaR_nCompact {N : ℕ} {DD : DescData D}
    {E : Type} [Group E] [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace DD.Vmod] [DiscreteTopology DD.Vmod]
    [DistribMulAction E DD.Vmod]
    [DistribMulAction ((GammaR 2 2 (Words.nCompactW 2 0)) : Type) DD.Vmod]
    [TopologicalSpace (WordLift DD.Vmod E)] [DiscreteTopology (WordLift DD.Vmod E)]
    {t : Marking 2 E}
    {rho : ContinuousMonoidHom ((GammaR 2 2 (Words.nCompactW 2 0)) : Type) (Bg ⧸ D.M)}
    (theta : ContinuousMonoidHom ((GammaR 2 2 (Words.nCompactW 2 0)) : Type) E)
    (hround : ∀ (γ : ((GammaR 2 2 (Words.nCompactW 2 0)) : Type)) (v : DD.Vmod),
      rho0 DD rho γ • v = theta γ • v)
    (hact : ∀ (γ : ((GammaR 2 2 (Words.nCompactW 2 0)) : Type)) (v : DD.Vmod),
      γ • v = theta γ • v)
    (hc : ∀ g, theta (gammaGen 2 2 (Words.nCompactW 2 0) g) = t g)
    (hN : N ≠ 0) (hv : N.factorization 2 ≠ 0)
    (hord : ∀ x : WordLift DD.Vmod E, orderOf x ∣ N)
    (hsurj : Function.Surjective theta)
    (hd : StokesDuality (⇑t) (nCompactFam 2 0 2 (omega2Exp N)) DD.Vmod)
    (hsimple : IsSimpleModTwo E DD.Vmod) (hnt : ∃ (g : E) (v : DD.Vmod), g • v ≠ v) :
    Nat.card (VCocycle DD rho)
      = Nat.card DD.Vmod * (standardNumerics 2).h1Mult (Nat.card DD.Vmod) :=
  sqrtNegTwo_hZcard_gammaR theta hround hact hc (resolvesAt_nCompactFam hN hord 2 0 2)
    (Nat.odd_iff.mpr ((omega2Exp_modEq_one hN hv).of_dvd (dvd_pow_self 2 hv))) hsurj hd
    hsimple hnt

end PilotComposition

end Count

end GQ2.Dyadic
