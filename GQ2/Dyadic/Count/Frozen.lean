/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using Claude Opus-5
-/
module

public import GQ2.Dyadic.Count.Presentation
public import GQ2.Dyadic.Words.L
public import GQ2.Dyadic.Words.Npc
public import GQ2.Dyadic.Words.M0
public import GQ2.Dyadic.Words.Mpc
public import GQ2.Dyadic.Certificates.M0
public import GQ2.Dyadic.Certificates.L
public import GQ2.Dyadic.Certificates.MpcStokes
public import GQ2.Dyadic.Certificates.Npc
public import GQ2.CardH2GammaA

@[expose] public section

/-!
# The five frozen branch families, presented and resolved at their intrinsic words
(tickets CB-TR, CB-FR)

`Count/Presentation.lean` proves `Count.isAdmissibleMarkedPresentation_gammaR`, which is generic
in the branch word `R` and carries **no hypotheses**.  The five frozen rows of the count lane are
therefore specializations of it and nothing more — which is the whole point of the CB-TR redesign:
with the relators read at each finite discrete target, there is no per-branch reconciliation left
to do.  This file records the five, plus the `ω₂`-only status that decides which of them
`Count.resolvesAt_gammaFam` covers on the word side.

It is a **leaf**: `Count/Presentation.lean` deliberately does not import the four `Words.*`
modules the other four rows need (measured delta: `148 → 216` `GQ2` modules, driven by the
`Roe.Labute` span stack behind `Words.Mpc`), because that file is the count lane's interface and
CB-4 consumes it.  Everything here is a corollary, so it pays the import cost instead.  §8.1 adds
`GQ2.CardH2GammaA` for the refutation witness, a further `+6` `GQ2` modules.

## Contents (CB-FR, CB-FR2)

* **§1/§2** (CB-TR) the five hypothesis-free presentation instances and the `ω₂`-only inventory.
* **§3** `ResolvesAt` for the three remaining `ω₂`-only certificate families — `mCompactFam`,
  `lSqFam`, `mpcFam` — at the target-chosen resolver `omega2Exp N`; **§3.1** both pins per row
  (`e = 3` at exponent dividing `6`, `e = 1` at every `2`-group).
* **§4** the `IsStokesEndpoint` twins at `e = 1`.  Audit result: every one of the five generic
  endpoint theorems is already generic in `e` under `Odd e` alone, so **no branch's frozen Stokes
  payload is pinned at an unusable `e`** — the `e = 1` forms are corollaries, not re-pins.
* **§5** the procyclic-`N` row.  Its `η̂`-node is a `.profPow` at `etaHatZ η`, not a `z2pow`, so
  what it needs is a *second value of the `ℤ̂`-resolver*: `zpowHat_etaHatZ_zpow` supplies it, and
  `resolvedAt_npcW` walks the word.  **§5.3** is the sharp negative — `ω₂` kills pro-odd elements
  while `η̂` fixes them, so no *constant* resolver survives odd torsion, and at exponent level `6`
  this row has no honest `e` at all.  **§5.4** records that the same node occurs in the
  procyclic-`M` row's `.hat` display.
* **§6** reduces the count lane's standing `orderOf x ∣ 6` to the lower group: the `6` is
  `2` (lift level, `WordLift.orderOf_dvd_two_mul`) times `3` (the tame head's `τ`-order).
* **§7** (CB-FR2) takes the decision §5.3 forces: `npcResolver N d` is the **two-valued** resolver,
  `omega2Exp N` at `ω₂` and `1 + padicOmega2Exp (η − 1) N` at `η̂`, and with it
  `resolvesAt_npcFamOf` carries **exactly** `hN` and `hord` — the same two hypotheses the four
  `ω₂`-only rows carry, with no `2`-group restriction and no congruence on `η`.  **§7.3** carries
  the Stokes payload across (only `Odd (E ω₂)` is visible to it, so `npc_isStokesEndpoint` is the
  *constant instance* of `npcOf_isStokesEndpoint`), and **§7.4** assembles the matched
  `(hres, hend)` pair, including at level `6` where §5.3 says the constant family has no pin.
* **§8** (CB-FR2) §6's residue, both ways.  **§8.1**: `∀ g : Bg ⧸ D.M, orderOf g ∣ 3` is **not a
  theorem** — `GQ2.Dyadic.TameQ.odd_order` concludes `Odd`, not `∣ 3`, and the campaign's own
  witness `GQ2.CardH2GammaA.datum` refutes the statement at §6's generality.  **§8.2**: it is also
  not needed — once the resolver is target-chosen the level is `Monoid.exponent`, and the
  lift-level bound and the resolution are both hypothesis-free.
* **§9** (CB-FR2) closes §5.4: the mpc-side `ResolvedAt` walk, so the procyclic-`M` `.hat` display
  resolves at the *same* `npcResolver`, and its endpoint comes free from
  `Certificates.MProcyclic.epsZ_mpcW`, which was already resolver- and display-generic.
* **§10** (CB-FR2) **all five rows** as matched `(hres, hend)` pairs at one arbitrary nonzero even
  level — the other four needed no new work, only `odd_omega2Exp` in place of the literal `Odd 3`,
  because their `resolvesAt_*` were already level-generic and only §3.1's *pins* were not.  With
  §8.2's split level this leaves the count lane owing nothing about the target.  (CB-LV2) Every
  row is then *instantiated* at that split level, so no consumer has to assemble the pair itself:
  rows 1–4 and 4' on the `T` side, and row 1's `V`-side twin at `2 · exp E` — the `V`-side lower
  group being `E`, not `Bg ⧸ D.M`, which is why §8.2's level fact is proved for an arbitrary
  finite group and `splitLevel_ne_zero_and_even` is its `Bg ⧸ D.M` instance.  Row 5 was already
  instantiated at §8.2.  Only the branch-word conditions survive.
* **§11** (CB-LV2) the same move on `Count/Presentation.lean` §8's two pilot compositions, which
  CB-LV left level-generic because that file is upstream of this one: at `2 · exp(Bg ⧸ D.M)` and
  `2 · exp E` respectively, `hN`, `hv` and `hord` are all theorems, so both `SourceDataN` field
  values hold over `Γ_R` with **no arithmetic hypothesis about the counting target**.

## Axiom posture

`sorry`-free, no new axiom; every declaration prints the standard three, except
`not_isOmega2Only_hatDisplay`, which prints the strict subset `[propext]`.  `decide` occurs twice,
in §8.1's witness computations (`cardH2GammaA_sq_eq_one`, `cardH2GammaA_ne_one`) — kernel
`decide` on `DihedralGroup 2` and `DihedralGroup 4`, no `native_decide`, no axiom change.

## ⚠ Hoist candidates (here for file-ownership reasons only)

None of these is about the frozen rows; each belongs next to its own machinery and should move
when its file is next open.  Recorded so the duplication is deliberate rather than lost:

* `resolvesAt_of_resolvedAt` (§5.2) → `Count/Compare.lean`, beside `resolvesAt_heisToFree`;
* `resolvedAt_prodList` (§5.1) → `Words/Alphabet.lean`, beside `isOmega2Only_prodList`;
* `zpowHat_padicOmega2_zpow`, `zpowHat_etaHatZ_zpow` (§5.1) → `Word/Syntax.lean`, beside
  `zpowHat_padicOmega2` and `zpowHat_etaHatZ`;
* `zsmul_zmod2_odd` (§7.3) → `Word/Stokes.lean`, beside `zsmul_natCast_zmod2_odd`;
* `odd_omega2Exp` (§7.4) → `GQ2/Omega2.lean`, beside `omega2Exp_modEq_one` (it is the one-line
  corollary `GQ2/FoxHeisenberg/Basic.lean` already inlines);
* `resolvedAt_etaDisplay`, `resolvedAt_mpcW` (§9.1) → `Words/Mpc.lean`, beside
  `isOmega2Only_etaDisplay` and `isOmega2Only_mpcW`, whose proofs they mirror bullet for bullet.
-/

namespace GQ2.Dyadic

namespace Count

open GQ2 GQ2.Dyadic

/-! ## §1 The five instances

The presentation instance is generic in `R` and hypothesis-free, so each frozen branch's instance
is a *specialization and nothing more* — which is the point: with the relators read at the target
there is no per-branch reconciliation left to do.  The five below are the count lane's five rows,
each at its own **intrinsic** branch word, hence at the genuine `Γ_R` of that branch.

⚠ Read against `Count/Resolve.lean`'s `isAdmissible_gammaR_*`, which are the same five statements
at `resolvedRelator e R` — the word with its `ω₂`-nodes replaced by `e`.  Those are presentations
of a **different group** (CB-RES §7/§8 prove `Γ_{resolveWord e R} ≠ Γ_R` by exhibiting an element
nontrivial in one and trivial in the other), and that is exactly why they were the wrong object to
compute at. -/

section Frozen

/-- **Compact `N`** (the `√−2`, `√−1` rows). -/
theorem isAdmissible_gammaR_nCompactW (α h q : ℕ) :
    IsAdmissibleMarkedPresentation
      ((GammaR (2 + 2 * h) q (Words.nCompactW α h)) : Type)
      (gammaGen (2 + 2 * h) q (Words.nCompactW α h))
      (gammaFam (2 + 2 * h) q (Words.nCompactW α h)) (wildAlphabet (2 + 2 * h)) :=
  isAdmissibleMarkedPresentation_gammaR _ _ _

/-- **Procyclic `N`.** -/
theorem isAdmissible_gammaR_npcW (α r h q : ℕ) (d : EtaData) :
    IsAdmissibleMarkedPresentation
      ((GammaR (2 + 2 * h) q (Words.Npc.npcW α r h d)) : Type)
      (gammaGen (2 + 2 * h) q (Words.Npc.npcW α r h d))
      (gammaFam (2 + 2 * h) q (Words.Npc.npcW α r h d)) (wildAlphabet (2 + 2 * h)) :=
  isAdmissibleMarkedPresentation_gammaR _ _ _

/-- **Compact `M`** (the `√2`, `√5` rows). -/
theorem isAdmissible_gammaR_mCompactW (α h q : ℕ) :
    IsAdmissibleMarkedPresentation
      ((GammaR (2 + 2 * h) q (Words.MCompact.mCompactW α h)) : Type)
      (gammaGen (2 + 2 * h) q (Words.MCompact.mCompactW α h))
      (gammaFam (2 + 2 * h) q (Words.MCompact.mCompactW α h)) (wildAlphabet (2 + 2 * h)) :=
  isAdmissibleMarkedPresentation_gammaR _ _ _

/-- **Procyclic `M`** (the `√−10`, `√10` rows). -/
theorem isAdmissible_gammaR_mpcW (α r pp h q : ℕ) (η : Words.Mpc.EtaDisplay) :
    IsAdmissibleMarkedPresentation
      ((GammaR (2 + 2 * h) q (Words.Mpc.mpcW α r pp η h)) : Type)
      (gammaGen (2 + 2 * h) q (Words.Mpc.mpcW α r pp η h))
      (gammaFam (2 + 2 * h) q (Words.Mpc.mpcW α r pp η h)) (wildAlphabet (2 + 2 * h)) :=
  isAdmissibleMarkedPresentation_gammaR _ _ _

/-- **`L_sq`.** -/
theorem isAdmissible_gammaR_lSqW (h q : ℕ) :
    IsAdmissibleMarkedPresentation
      ((GammaR (2 * h + 1) q (Words.LSq.lSqW h)) : Type)
      (gammaGen (2 * h + 1) q (Words.LSq.lSqW h))
      (gammaFam (2 * h + 1) q (Words.LSq.lSqW h)) (wildAlphabet (2 * h + 1)) :=
  isAdmissibleMarkedPresentation_gammaR _ _ _

/-! ### The `ω₂`-only status of the five, i.e. which rows `resolvesAt_gammaFam` covers

`Count.resolvesAt_heisToFree` needs the branch word to be `ω₂`-only.  Four of the five rows are;
the procyclic-`N` word is **not** (`Words.Npc.not_isOmega2Only_npcW`), because its `η̂`-twist is a
genuine `ℤ₂`-exponent.  Nothing about the presentation changes there — the instance above is
unconditional — but the target-resolution of its *word-lane* family needs a `ℤ₂`-resolver at the
target as well as the `ω₂` one, which is the count lane's remaining word-side item. -/

theorem isOmega2Only_gammaFam_nCompactW (α h q : ℕ) :
    ∀ k, (gammaFam (2 + 2 * h) q (Words.nCompactW α h) k).IsOmega2Only :=
  isOmega2Only_gammaFam _ _ (Words.isOmega2Only_nCompact α h)

theorem isOmega2Only_gammaFam_mCompactW (α h q : ℕ) :
    ∀ k, (gammaFam (2 + 2 * h) q (Words.MCompact.mCompactW α h) k).IsOmega2Only :=
  isOmega2Only_gammaFam _ _ (Words.MCompact.isOmega2Only_mCompact α h)

theorem isOmega2Only_gammaFam_mpcW (α r pp h q : ℕ) {η : Words.Mpc.EtaDisplay}
    (hη : η.IsOmega2Only) :
    ∀ k, (gammaFam (2 + 2 * h) q (Words.Mpc.mpcW α r pp η h) k).IsOmega2Only :=
  isOmega2Only_gammaFam _ _ (Words.Mpc.isOmega2Only_mpcW α r pp hη h)

theorem isOmega2Only_gammaFam_lSqW (h q : ℕ) :
    ∀ k, (gammaFam (2 * h + 1) q (Words.LSq.lSqW h) k).IsOmega2Only :=
  isOmega2Only_gammaFam _ _ (Words.LSq.isOmega2Only_lSq h)

end Frozen

/-! ## §3 `ResolvesAt` for the certificate families of the four `ω₂`-only rows

`Count/Presentation.lean` §7.5 does the compact-`N` row; the other three `ω₂`-only rows are the
same two steps, because all five `Certificates.*Fam` are **literally** `heisToFree` applied to
`gammaFam` at a constant resolver:

* `*Fam_eq_gammaFam` — the frozen family *is* the `heisToFree` image of the intrinsic family, on
  the nose (both entries by `rfl`, the tame one because `Certificates.tameRelW` is `gammaFam`'s
  first entry by definition);
* `resolvesAt_gammaFam` at `omega2Exp N` — the target-chosen resolver, on an `ω₂`-only word.

⚠ The procyclic-`N` row is **not** here: `Words.Npc.npcW` is not `ω₂`-only, and §5 treats it
separately (and differently — the constant resolver is genuinely constrained there). -/

section TargetResolution

variable {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]

/-- The frozen compact-`M` family **is** the `heisToFree` image of the intrinsic family. -/
theorem mCompactFam_eq_gammaFam (α h q e : ℕ) :
    Certificates.MCompact.mCompactFam α h q e
      = fun k => heisToFree (fun _ => (e : ℤ)) (fun _ => (e : ℤ))
        (gammaFam (2 + 2 * h) q (Words.MCompact.mCompactW α h) k) := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl

/-- **The compact-`M` family resolves the relators of `Γ_R` at the intrinsic branch word**, at
every target killed by `N`, when the resolver is `omega2Exp N`. -/
theorem resolvesAt_mCompactFam {N : ℕ} (hN : N ≠ 0) (hord : ∀ x : Q, orderOf x ∣ N) (α h q : ℕ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.MCompact.mCompactW α h))
      (Certificates.MCompact.mCompactFam α h q (omega2Exp N)) Q := by
  rw [mCompactFam_eq_gammaFam]
  exact resolvesAt_gammaFam hN hord _ _ (Words.MCompact.isOmega2Only_mCompact α h)

/-- The frozen `L_sq` family **is** the `heisToFree` image of the intrinsic family. -/
theorem lSqFam_eq_gammaFam (h q e : ℕ) :
    Certificates.LSqStokes.lSqFam h q e
      = fun k => heisToFree (fun _ => (e : ℤ)) (fun _ => (e : ℤ))
        (gammaFam (2 * h + 1) q (Words.LSq.lSqW h) k) := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl

/-- **The `L_sq` family resolves the relators of `Γ_R` at the intrinsic branch word.** -/
theorem resolvesAt_lSqFam {N : ℕ} (hN : N ≠ 0) (hord : ∀ x : Q, orderOf x ∣ N) (h q : ℕ) :
    ResolvesAt (gammaFam (2 * h + 1) q (Words.LSq.lSqW h))
      (Certificates.LSqStokes.lSqFam h q (omega2Exp N)) Q := by
  rw [lSqFam_eq_gammaFam]
  exact resolvesAt_gammaFam hN hord _ _ (Words.LSq.isOmega2Only_lSq h)

/-- The frozen procyclic-`M` family **is** the `heisToFree` image of the intrinsic family. -/
theorem mpcFam_eq_gammaFam (α r pp h q e : ℕ) (η : Words.Mpc.EtaDisplay) :
    Certificates.MProcyclic.mpcFam α r pp h q e η
      = fun k => heisToFree (fun _ => (e : ℤ)) (fun _ => (e : ℤ))
        (gammaFam (2 + 2 * h) q (Words.Mpc.mpcW α r pp η h) k) := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl

/-- **The procyclic-`M` family resolves the relators of `Γ_R` at the intrinsic branch word**, for
every `ω₂`-only `η̂`-display.  (`Words.Mpc.EtaDisplay.IsOmega2Only` is the display-level condition
that the `η̂`-slot is spelled by `ω₂`-powers; the `.one` display of the frozen `√±10` pins
satisfies it, and that is the difference from the procyclic-`N` row of §5.) -/
theorem resolvesAt_mpcFam {N : ℕ} (hN : N ≠ 0) (hord : ∀ x : Q, orderOf x ∣ N)
    (α r pp h q : ℕ) {η : Words.Mpc.EtaDisplay} (hη : η.IsOmega2Only) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.Mpc.mpcW α r pp η h))
      (Certificates.MProcyclic.mpcFam α r pp h q (omega2Exp N) η) Q := by
  rw [mpcFam_eq_gammaFam]
  exact resolvesAt_gammaFam hN hord _ _ (Words.Mpc.isOmega2Only_mpcW α r pp hη h)

/-! ### §3.1 The two pins, per row

`Count/Presentation.lean` §7.5 pins the compact-`N` row twice — at `omega2Exp 6 = 3` and at
`omega2Exp (2 ^ a) = 1` — and flags that **which one the count lane may use is decided by the
counting target, not by the branch**.  The same two pins for the other three `ω₂`-only rows are
below, so that the choice is available uniformly and no row has to be re-derived when the target
is settled.

Read `Count/Resolve.lean` §7 alongside: its refutations of the *global* statement at the frozen
`e = 3` land in `ℤ/8` and `ℤ/4`, i.e. at `2`-groups, which is exactly the regime where
`omega2Exp = 1 ≠ 3`.  Nothing here contradicts them — these are statements at one target. -/

/-- Compact `M` at `e = 3`: honest at every target of exponent dividing `6`. -/
theorem resolvesAt_mCompactFam_three (hord : ∀ x : Q, orderOf x ∣ 6) (α h q : ℕ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.MCompact.mCompactW α h))
      (Certificates.MCompact.mCompactFam α h q 3) Q := by
  have h := resolvesAt_mCompactFam (N := 6) (by norm_num) hord α h q
  rwa [omega2Exp_six] at h

/-- **Compact `M` at `e = 1`: honest at every `2`-group target.** -/
theorem resolvesAt_mCompactFam_one {a : ℕ} (ha : a ≠ 0) (hord : ∀ x : Q, orderOf x ∣ 2 ^ a)
    (α h q : ℕ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.MCompact.mCompactW α h))
      (Certificates.MCompact.mCompactFam α h q 1) Q := by
  have h := resolvesAt_mCompactFam (N := 2 ^ a) (Nat.two_pow_pos a).ne' hord α h q
  rwa [omega2Exp_two_pow ha] at h

/-- `L_sq` at `e = 3`. -/
theorem resolvesAt_lSqFam_three (hord : ∀ x : Q, orderOf x ∣ 6) (h q : ℕ) :
    ResolvesAt (gammaFam (2 * h + 1) q (Words.LSq.lSqW h))
      (Certificates.LSqStokes.lSqFam h q 3) Q := by
  have hr := resolvesAt_lSqFam (N := 6) (by norm_num) hord h q
  rwa [omega2Exp_six] at hr

/-- **`L_sq` at `e = 1`.**  This is the row whose frozen Stokes pin already sits at `e = 1`
(`Certificates.LSqStokes.qFour_isStokesEndpoint` is `IsStokesEndpoint (lSqFam 0 4 1)`), so for
`L_sq` the resolver pin and the Stokes pin already agree at the `2`-group value. -/
theorem resolvesAt_lSqFam_one {a : ℕ} (ha : a ≠ 0) (hord : ∀ x : Q, orderOf x ∣ 2 ^ a) (h q : ℕ) :
    ResolvesAt (gammaFam (2 * h + 1) q (Words.LSq.lSqW h))
      (Certificates.LSqStokes.lSqFam h q 1) Q := by
  have hr := resolvesAt_lSqFam (N := 2 ^ a) (Nat.two_pow_pos a).ne' hord h q
  rwa [omega2Exp_two_pow ha] at hr

/-- Procyclic `M` at `e = 3`. -/
theorem resolvesAt_mpcFam_three (hord : ∀ x : Q, orderOf x ∣ 6) (α r pp h q : ℕ)
    {η : Words.Mpc.EtaDisplay} (hη : η.IsOmega2Only) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.Mpc.mpcW α r pp η h))
      (Certificates.MProcyclic.mpcFam α r pp h q 3 η) Q := by
  have hr := resolvesAt_mpcFam (N := 6) (by norm_num) hord α r pp h q hη
  rwa [omega2Exp_six] at hr

/-- **Procyclic `M` at `e = 1`.** -/
theorem resolvesAt_mpcFam_one {a : ℕ} (ha : a ≠ 0) (hord : ∀ x : Q, orderOf x ∣ 2 ^ a)
    (α r pp h q : ℕ) {η : Words.Mpc.EtaDisplay} (hη : η.IsOmega2Only) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.Mpc.mpcW α r pp η h))
      (Certificates.MProcyclic.mpcFam α r pp h q 1 η) Q := by
  have hr := resolvesAt_mpcFam (N := 2 ^ a) (Nat.two_pow_pos a).ne' hord α r pp h q hη
  rwa [omega2Exp_two_pow ha] at hr

end TargetResolution

/-! ## §4 The Stokes payload at the `e = 1` pin

⚠ **Audit item.**  A branch's `hres`, `hd` and `hend` must all be read at *one* `e`: `hZcardN`
and `tcocycle_cardN` take `ResolvesAt W w Q`, `StokesDuality c w V` and `IsStokesEndpoint w` at
the same family `w`.  Eight of the campaign's nine frozen Stokes pins sit at `e = 3`
(`sqrtNegTwo_`, `sqrtTwo_`, `sqrtFive_`, `sqrtNeg10_`, `sqrt10_`, `npcPin_`, `qTwo_`), and one at
`e = 1` (`qFour_isStokesEndpoint`, `lSqFam 0 4 1`).  So if the counting target is a `2`-group,
where §3.1's `e = 1` pins are the honest ones, the `e = 3` Stokes pins are stated at a family the
resolver cannot use.

That is **not** a defect in the Stokes lane: every one of the five generic endpoint theorems is
already generic in `e` under `Odd e` alone, and `1` is odd.  So the `e = 1` twins below are
*corollaries of the frozen generic theorems*, obtained by supplying `Odd 1` in place of `Odd 3` —
nothing is re-proved and no frozen declaration is re-pinned.  They are recorded here so that the
count lane can take a matched `(hres, hend)` pair at either pin without touching a `Certificates`
file. -/

section StokesAtOne

open GQ2.Dyadic.Certificates

/-- Compact `N` at `e = 1` — the `e = 1` twin of `sqrtNegTwo_isStokesEndpoint`. -/
theorem nCompact_isStokesEndpoint_one {α h q : ℕ} (hα : 1 ≤ α) (hq : Even q) :
    IsStokesEndpoint (nCompactFam α h q 1) :=
  nCompact_isStokesEndpoint hα hq odd_one

/-- Compact `M` at `e = 1` — the twin of `sqrtTwo_`/`sqrtFive_isStokesEndpoint`. -/
theorem mCompact_isStokesEndpoint_one {α h q : ℕ} (hq : Even q) :
    IsStokesEndpoint (MCompact.mCompactFam α h q 1) :=
  MCompact.mCompact_isStokesEndpoint hq odd_one

/-- `L_sq` at `e = 1` — this one the campaign already froze, at `lSqFam 0 4 1`. -/
theorem lSq_isStokesEndpoint_one {h q : ℕ} (hq : Even q) :
    IsStokesEndpoint (LSqStokes.lSqFam h q 1) :=
  LSqStokes.lSq_isStokesEndpoint hq odd_one

/-- Procyclic `M` at `e = 1` — the twin of `sqrtNeg10_`/`sqrt10_isStokesEndpoint`. -/
theorem mpc_isStokesEndpoint_one {α r pp h q : ℕ} {η : Words.Mpc.EtaDisplay} (hα : 1 ≤ α)
    (hq : Even q) : IsStokesEndpoint (MProcyclic.mpcFam α r pp h q 1 η) :=
  MProcyclic.mpc_isStokesEndpoint hα hq odd_one

/-- Procyclic `N` at `e = 1` — the twin of `npcPin_isStokesEndpoint`.  The Stokes payload of this
row is available at `e = 1` exactly as the other four are; §5 is about the *resolver*, which is
where this row genuinely differs. -/
theorem npc_isStokesEndpoint_one {α r h q : ℕ} (hα : 1 ≤ α) (hq : Even q) (d : EtaData) :
    IsStokesEndpoint (Npc.npcFam α r h q 1 d) :=
  Npc.npc_isStokesEndpoint hα hq odd_one d

end StokesAtOne

/-! ## §5 The procyclic-`N` row: the second resolver

`Words.Npc.not_isOmega2Only_npcW` puts this row outside §3's route.  The obstruction is a single
node — the conjugator `A = σ^{η̂}` of `Words.Npc.aW`, a `.profPow` at `d.toZhat = etaHatZ η`,
which `Words.Npc.etaHatZ_ne_omega2` separates from `ω₂` for **every** `η`.  There is no `z2pow`
node anywhere in `npcW`; the `ℤ₂`-exponent enters `ℤ̂` through the splitting
`padicOmega2 : ℤ₂ ↪ ℤ̂`, so what the row needs is a **second value of the `ℤ̂`-resolver `E`**, not
a value of `E₂`.  Otherwise CB-TR's principle applies verbatim: at a target of exponent level `N`,

* `E ω₂ = omega2Exp N` (`GQ2.zpowHat_omega2_zpow`), and
* `E η̂ = 1 + padicOmega2Exp (η − 1) N` (`zpowHat_etaHatZ_zpow` below),

both functions of the target alone.  §5.1 records the walk, §5.2 the consequence for the
**frozen** family, and §5.3 the sharp negative: `Certificates.Npc.npcFam` resolves the two nodes
with the *same constant* `e`, so it is honest only where those two levels coincide. -/

section Procyclic

open GQ2.Dyadic.Certificates Words.Npc

/-! ### §5.1 The `η̂`-resolver at a level, and the walk over `npcW` -/

variable {P : Type} [Group P] [TopologicalSpace P] [DiscreteTopology P] [Finite P]

/-- **The `ℤ₂`-exponent resolver at a level** — the `padicOmega2` analogue of
`GQ2.zpowHat_omega2_zpow`: on a target killed by `N`, `x ^ᶻ (z·ω₂)` is the honest integer power
`x ^ padicOmega2Exp z N`, an exponent depending on the target and not on `x`. -/
theorem zpowHat_padicOmega2_zpow {N : ℕ} (hN : N ≠ 0) {x : P} (hx : orderOf x ∣ N) (z : ℤ_[2]) :
    x ^ᶻ padicOmega2 z = x ^ padicOmega2Exp z N := by
  rw [zpowHat_padicOmega2]
  exact (pow_eq_pow_iff_modEq.mpr (padicOmega2Exp_modEq hx hN z)).symm

/-- **The `η̂`-resolver at a level**: `x ^ᶻ η̂ = x ^ (1 + padicOmega2Exp (η − 1) N)`.  This is the
procyclic-`N` row's second resolver value, and it is what CB-TR's target-dependent principle
produces at an `η̂`-node. -/
theorem zpowHat_etaHatZ_zpow {N : ℕ} (hN : N ≠ 0) {x : P} (hx : orderOf x ∣ N) (η : ℤ_[2]) :
    x ^ᶻ etaHatZ η = x ^ (1 + padicOmega2Exp (η - 1) N) := by
  rw [etaHatZ, zpowHat_mul, zpowHat_ofInt, zpow_one, zpowHat_padicOmega2_zpow hN hx,
    pow_add, pow_one]

section Walk

variable {X : Type*} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- `PWord.prodList` of resolved words is resolved — the `ResolvedAt` twin of
`Words.isOmega2Only_prodList`. -/
theorem resolvedAt_prodList (μ : X → G) (E : Zhat → ℤ) (E₂ : ℤ_[2] → ℤ) :
    ∀ {l : List (PWord X)}, (∀ w ∈ l, PWord.ResolvedAt μ E E₂ w) →
      PWord.ResolvedAt μ E E₂ (PWord.prodList l)
  | [], _ => trivial
  | w :: _ws, hw =>
      ⟨hw w (List.mem_cons_self ..),
       resolvedAt_prodList μ E E₂ fun u hu => hw u (List.mem_cons_of_mem _ hu)⟩

variable {h : ℕ} {d : EtaData} {E : Zhat → ℤ} {E₂ : ℤ_[2] → ℤ}
  (μ : Generator (2 + 2 * h) → G)
  (hω : ∀ x : G, x ^ᶻ omega2 = x ^ E omega2)
  (hη : ∀ x : G, x ^ᶻ d.toZhat = x ^ E d.toZhat)

include hη in
/-- The conjugator `A = σ^{η̂}` is resolved exactly when `E` is correct at `η̂`. -/
theorem resolvedAt_aW : PWord.ResolvedAt μ E E₂ (aW h d) := ⟨trivial, hη _⟩

include hω in
/-- `δ₀` is `ω₂`-only, so `E ω₂` alone resolves it. -/
theorem resolvedAt_deltaZeroW : PWord.ResolvedAt μ E E₂ (deltaZeroW h) := by
  refine resolvedAt_prodList μ E E₂ ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨resolvedAt_prodList μ E E₂ (by intro u hu; fin_cases hu <;> exact trivial), hω _⟩
  · exact trivial

include hω hη in
/-- The compressed `D`-block: `δ₀`-copies at `ω₂`, conjugators at `η̂` and at a `ℤ`-power. -/
theorem resolvedAt_dBlockW (r : ℕ) : PWord.ResolvedAt μ E E₂ (dBlockW h r d) := by
  have hδ : PWord.ResolvedAt μ E E₂ (deltaZeroW h) := resolvedAt_deltaZeroW μ hω
  have hA : PWord.ResolvedAt μ E E₂ (aW h d) := resolvedAt_aW μ hη
  refine resolvedAt_prodList μ E E₂ ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨hδ, hA⟩
  · exact ⟨resolvedAt_prodList μ E E₂ (by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hδ
      · exact ⟨hδ, hA⟩), trivial⟩

include hω hη in
/-- **The procyclic-`N` word is resolved by a resolver correct at `ω₂` and at `η̂`.**

This is the row's whole word-side content: `npcW`'s six factors use exactly two profinite
exponents, and no `ℤ₂`-exponent node at all, so two values of `E` suffice.  Compare
`Count/Resolve.lean`'s `not_resolvedAt_npcW`, which is the *same word at the free profinite
marking*, where no pair of values works — the difference is entirely that `P` here is finite. -/
theorem resolvedAt_npcW (α r : ℕ) : PWord.ResolvedAt μ E E₂ (npcW α r h d) := by
  refine resolvedAt_prodList μ E E₂ ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact trivial
  · exact ⟨trivial, resolvedAt_aW μ hη⟩
  · exact ⟨trivial, resolvedAt_prodList μ E E₂ (by intro u hu; fin_cases hu <;> exact trivial)⟩
  · exact ⟨resolvedAt_prodList μ E E₂ (by intro u hu; fin_cases hu <;> exact trivial), hω _⟩
  · exact ⟨resolvedAt_dBlockW μ hω hη r, trivial⟩
  · exact PWord.resolvedAt_of_isOmega2Only μ E E₂ hω _ (Words.isOmega2Only_handlesW h)

end Walk

/-! ### §5.2 The frozen family, and the constraint the constant resolver imposes

`Certificates.Npc.npcFam α r h q e d` resolves **both** profinite exponents by the *same* constant
`e`.  So where §3's rows needed one arithmetic identity (`omega2Exp N = e`), this row needs two,
and they are identities about different things: `e` has to be simultaneously the `ω₂`-level and
the `η̂`-level of the target. -/

variable {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]

/-- The frozen procyclic-`N` family **is** the `heisToFree` image of the intrinsic family. -/
theorem npcFam_eq_gammaFam (α r h q e : ℕ) (d : EtaData) :
    Npc.npcFam α r h q e d
      = fun k => heisToFree (fun _ => (e : ℤ)) (fun _ => (e : ℤ))
        (gammaFam (2 + 2 * h) q (Words.Npc.npcW α r h d) k) := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl

/-- **`ResolvedAt` at every marking gives `ResolvesAt`** — the general bridge behind
`Count.resolvesAt_heisToFree`, with the `ω₂`-only hypothesis replaced by the resolution itself.
This is what lets a row outside the `ω₂`-only fragment still reach `ResolvesAt`. -/
theorem resolvesAt_of_resolvedAt {ι ρ : Type*} {W : ρ → PWord ι} {E : Zhat → ℤ} {E₂ : ℤ_[2] → ℤ}
    (hres : ∀ (f : ι → Q) (k : ρ), PWord.ResolvedAt f E E₂ (W k)) :
    ResolvesAt W (fun k => heisToFree E E₂ (W k)) Q := by
  intro f k
  rw [← evalZ_eq_lift_heisToFree f E E₂ (W k)]
  exact (PWord.eval_eq_evalZ f E E₂ (W k) (hres f k)).symm

/-- **The procyclic-`N` family resolves the relators of `Γ_R` at the intrinsic branch word**, at
any target killed by `N`, provided the frozen constant `e` is *both* resolver levels of that
target: the `ω₂`-level `omega2Exp N` and the `η̂`-level `1 + padicOmega2Exp (η − 1) N`.

The second hypothesis is the whole difference from `Count.resolvesAt_nCompactFam`, and it is not
vacuous: §5.3 exhibits targets where the two levels provably disagree. -/
theorem resolvesAt_npcFam {N : ℕ} (hN : N ≠ 0) (hord : ∀ x : Q, orderOf x ∣ N)
    (α r h q : ℕ) (d : EtaData) {e : ℕ} (hω : omega2Exp N = e)
    (hη : 1 + padicOmega2Exp (d.toPadic - 1) N = e) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.Npc.npcW α r h d))
      (Npc.npcFam α r h q e d) Q := by
  rw [npcFam_eq_gammaFam]
  refine resolvesAt_of_resolvedAt ?_
  have hωx : ∀ x : Q, x ^ᶻ omega2 = x ^ ((e : ℤ)) := by
    intro x
    rw [PWord.zpowHat_omega2_zpow hN (hord x), hω]
  have hηx : ∀ x : Q, x ^ᶻ d.toZhat = x ^ ((e : ℤ)) := by
    intro x
    rw [EtaData.toZhat, zpowHat_etaHatZ_zpow hN (hord x), hη, zpow_natCast]
  intro f k
  match k with
  | 0 => exact PWord.resolvedAt_of_isOmega2Only f _ _ hωx _ (isOmega2Only_tameRelW _ q)
  | 1 => exact resolvedAt_npcW f hωx hηx α r

/-- **The procyclic-`N` row at the `e = 1` pin, on a `2`-group target.**

`omega2Exp (2 ^ a) = 1` supplies the `ω₂` level; the `η̂` level is `1` exactly when
`padicOmega2Exp (η − 1) (2 ^ a) = 0`, i.e. when `η ≡ 1 (mod 2^a)`.  That congruence is a genuine
condition on the branch datum at `a ≥ 2` — see `resolvesAt_npcFam_one_of_exponent_two` for the
case where it is automatic. -/
theorem resolvesAt_npcFam_one {a : ℕ} (ha : a ≠ 0) (hord : ∀ x : Q, orderOf x ∣ 2 ^ a)
    (α r h q : ℕ) (d : EtaData) (hd : padicOmega2Exp (d.toPadic - 1) (2 ^ a) = 0) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.Npc.npcW α r h d))
      (Npc.npcFam α r h q 1 d) Q :=
  resolvesAt_npcFam (Nat.two_pow_pos a).ne' hord α r h q d (omega2Exp_two_pow ha) (by rw [hd])

/-- **At an exponent-`2` target the `e = 1` pin is unconditional**, for every `2`-adic unit `η`
that is a `1`-unit: `v₂(2) = 1`, so `Fox`'s `padicOmega2Exp_eta_eq_zero` kills the `η̂` level
whatever `η` is.  This is the elementary-abelian case, i.e. the `A`-coordinate of the count
lane's split target read on its own. -/
theorem resolvesAt_npcFam_one_of_exponent_two (hord : ∀ x : Q, orderOf x ∣ 2)
    (α r h q : ℕ) (d : EtaData) (z : ℤ_[2]) (hz : d.toPadic = 1 + 2 * z) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.Npc.npcW α r h d))
      (Npc.npcFam α r h q 1 d) Q := by
  have hfac : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  refine resolvesAt_npcFam (N := 2) two_ne_zero hord α r h q d ?_ ?_
  · simp [omega2Exp, hfac]
  · rw [padicOmega2Exp_eta_eq_zero z hz (le_of_eq hfac)]

/-! ### §5.3 The sharp negative: no constant resolver survives odd torsion

CB-RES's impossibility is global — no integer resolves `ω₂` in the *free profinite group*.  The
procyclic-`N` row has a second, strictly local obstruction of the same flavour, and it is what
makes this row genuinely different from the other four rather than merely longer:

`ω₂` **kills** pro-odd elements (Gate B rule T1) while `η̂` **fixes** them (rule T2).  So at any
target carrying a nontrivial element of odd order the two exponents are separated — this is
`Words.Npc.etaHatZ_ne_omega2`'s argument, read as a statement about resolvers — and a family that
spends a *single* constant on both cannot be honest there, at any value of the constant. -/

/-- **No constant resolves both `ω₂` and `η̂` at an element of odd order `> 1`.**

Hence `Certificates.Npc.npcFam α r h q e d` — which resolves both nodes at the same `e` — cannot
resolve `Words.Npc.npcW` at any target with nontrivial odd torsion, for **any** `e`.  Contrast
the other four rows, where every target admits the honest constant `omega2Exp N`. -/
theorem not_constant_resolver_of_odd {x : P} (hodd : Odd (orderOf x)) (hx : x ≠ 1) (η : ℤ_[2])
    (k : ℤ) : ¬ (x ^ᶻ omega2 = x ^ k ∧ x ^ᶻ etaHatZ η = x ^ k) := by
  rintro ⟨h1, h2⟩
  rw [← zpowHat_padicOmega2_one, zpowHat_padicOmega2_eq_one_of_odd hodd] at h1
  rw [zpowHat_etaHatZ_of_odd hodd] at h2
  exact hx (h2.trans h1.symm)

/-- **The `e = 3` pin is unavailable to the procyclic-`N` row.**  At exponent level `6` the `ω₂`
level is `3` (`Count.omega2Exp_six`) while the `η̂` level is `1` for every `1`-unit `η`, because
`v₂(6) = 1`.  So `resolvesAt_npcFam`'s two hypotheses are contradictory at `N = 6`: the row that
the campaign froze at `e = 3` alongside the other four has no `e` at all there.

This is the precise sense in which the procyclic-`N` row's resolver pin is *not* a free choice
between `3` and `1`: on a target of exponent `6` it is neither. -/
theorem npc_levels_ne_at_six {η : ℤ_[2]} (z : ℤ_[2]) (hη : η = 1 + 2 * z) :
    omega2Exp 6 ≠ 1 + padicOmega2Exp (η - 1) 6 := by
  have hfac : (6 : ℕ).factorization 2 = 1 := by
    rw [show (6 : ℕ) = 2 ^ 1 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  rw [omega2Exp_six, padicOmega2Exp_eta_eq_zero z hη (le_of_eq hfac)]
  norm_num

/-! ### §5.4 ⚠ The `η̂`-obstruction is not confined to the procyclic-`N` row

`Words.Mpc.EtaDisplay` has three constructors and `IsOmega2Only` is `False` on exactly one of
them, `.hat num den` — whose denoted exponent is, on the nose, the *same* `η̂` node as
`Words.Npc.aW`'s.  So §3's `resolvesAt_mpcFam` excludes the `.hat` display for the same reason
§3 excludes the procyclic-`N` row, and §5's two-level treatment is what that display needs.

**This does not block the count lane today**: the campaign's frozen procyclic-`M` Stokes pins
(`Certificates.MProcyclic.sqrtNeg10_isStokesEndpoint`, `sqrt10_isStokesEndpoint`) both use the
`.one` display, on which `IsOmega2Only` is `trivial`, so `resolvesAt_mpcFam` covers them.  But the
`.hat` display is a certified word of the row (`Words/Mpc.lean`'s `etahat display` ast-hash pin),
and for it the row is **not** covered — closing that is a `ResolvedAt` walk over `mpcW`, the
mpc-side twin of §5.1's walk over `npcW`. -/

/-- The `.hat` display denotes the very same `η̂` exponent as the procyclic-`N` conjugator. -/
theorem mpc_hatDisplay_zhat (num den : ℤ) :
    (Words.Mpc.EtaDisplay.hat num den).zhat = EtaData.toZhat ⟨num, den⟩ := rfl

/-- Hence it is never `ω₂`, at any `num`, `den` — so `§3`'s route is unavailable there, and
`not_constant_resolver_of_odd` applies to it verbatim. -/
theorem mpc_hatDisplay_ne_omega2 (num den : ℤ) :
    (Words.Mpc.EtaDisplay.hat num den).zhat ≠ omega2 :=
  Words.Npc.toZhat_ne_omega2 _

/-- And `IsOmega2Only` is definitionally `False` there — the exclusion `resolvesAt_mpcFam`'s `hη`
performs, made explicit. -/
theorem not_isOmega2Only_hatDisplay (num den : ℤ) :
    ¬ (Words.Mpc.EtaDisplay.hat num den).IsOmega2Only := id

/-- **The procyclic-`N` row has no constant pin at exponent level `6`** — the two hypotheses of
`resolvesAt_npcFam` are jointly unsatisfiable there, at every `e`.

This is the actionable form of §5.3 for the count lane, because `6` is the level the count lane
has actually committed to (`Count/Presentation.lean`'s two standing `orderOf x ∣ 6` hypotheses).
At that level the other four rows take `e = omega2Exp 6 = 3`; this row takes nothing.  Its
options are exactly two: move the row to a `2`-group target and use `resolvesAt_npcFam_one`, or
give `Certificates.Npc.npcFam` a *two-valued* resolver — `resolvesAt_of_resolvedAt` together with
`resolvedAt_npcW` already supports the latter, at the honest pair
`(omega2Exp N, 1 + padicOmega2Exp (η − 1) N)`. -/
theorem no_constant_pin_npcFam_at_six {η : ℤ_[2]} (z : ℤ_[2]) (hη : η = 1 + 2 * z) (e : ℕ) :
    ¬ (omega2Exp 6 = e ∧ 1 + padicOmega2Exp (η - 1) 6 = e) := by
  rintro ⟨h1, h2⟩
  exact npc_levels_ne_at_six z hη (h1.trans h2.symm)

end Procyclic

/-! ## §6 Discharging the count lane's standing exponent hypothesis

`Count/Presentation.lean`'s `sqrtNegTwo_*_gammaR_nCompact` carry `orderOf x ∣ 6` at the split
target as an **undischarged hypothesis**, and every `resolvesAt_*` above consumes exactly that
shape.  The lift-level lemma discharges it from a statement about the *lower* group alone:
`Additive ↥D.T` is `2`-torsion (`Count.radT_add_self`), so
`GQ2.Dyadic.WordLift.orderOf_dvd_two_mul` gives `orderOf x ∣ 2 · N` for any `N` killing
`Bg ⧸ D.M`.

⚠ The `6` is therefore **`2 · 3`, not a `2`-power**: the factor `2` is the lift level and the
factor `3` is the lower group's.  `Bg ⧸ D.M` is not a `2`-group in the campaign's frame — it
surjects onto the finite tame head, whose `τ`-image has odd order
(`GQ2.Dyadic.TameQ.odd_order`) — so CB-TR's alternative "if `C` is a `2`-group the target is one
too" is *not* the case the count lane is in, and `e = 3` is the honest pin for the four
`ω₂`-only rows.  Which is precisely why §5.3 bites: at that same target the procyclic-`N` row has
no constant pin at all. -/

section LiftLevel

open GQ2.FoxH GQ2.SectionEight GQ2.SectionEight.AffineTLift

variable {Bg : Type} [Group Bg] [Finite Bg]

/-- **The count lane's `hord`, from the lower group.**  Over the `2`-torsion coefficient module
`Additive ↥D.T`, every element of the split target is killed by `2 · N` as soon as the lower
group is killed by `N`. -/
theorem orderOf_wordLift_radT_dvd (D : RadicalCoverData Bg) {N : ℕ}
    (hbase : ∀ g : Bg ⧸ D.M, orderOf g ∣ N) (x : WordLift (Additive ↥D.T) (Bg ⧸ D.M)) :
    orderOf x ∣ 2 * N :=
  WordLift.orderOf_dvd_two_mul (radT_add_self D) hbase x

/-- **`orderOf x ∣ 6` at the split target, from `orderOf g ∣ 3` at the lower group** — the exact
hypothesis `Count/Presentation.lean`'s pilot theorems leave open, reduced to the tame head's
`τ`-order.  This is the `e = 3` regime of `resolvesAt_nCompactFam_three`. -/
theorem orderOf_wordLift_radT_dvd_six (D : RadicalCoverData Bg)
    (hbase : ∀ g : Bg ⧸ D.M, orderOf g ∣ 3) (x : WordLift (Additive ↥D.T) (Bg ⧸ D.M)) :
    orderOf x ∣ 6 := by simpa using orderOf_wordLift_radT_dvd D hbase x

/-- The `V`-side twin, over `DD.Vmod = M/T`. -/
theorem orderOf_wordLift_vmod_dvd {D : RadicalCoverData Bg} (DD : DescData D)
    {E : Type} [Group E] [DistribMulAction E DD.Vmod] {N : ℕ}
    (hbase : ∀ g : E, orderOf g ∣ N) (x : WordLift DD.Vmod E) :
    orderOf x ∣ 2 * N :=
  WordLift.orderOf_dvd_two_mul (vmod_add_self DD) hbase x

end LiftLevel

/-! ## §7 The two-valued resolver, and the procyclic-`N` row without side conditions

§5.3 leaves the procyclic-`N` row with two options and shows the first one — "move the row to a
`2`-group target" — is unavailable to the count lane, because §6 shows the counting target is
`2 · 3`-torsion and not a `2`-group.  This section takes the second: **give the row a resolver
with two values**, one per profinite exponent node of `npcW`.

The point is that `Certificates.Npc.npcFam`'s `E = fun _ ↦ e` is the only thing that was ever
constrained.  `npcW` has exactly two `ℤ̂`-exponents, `ω₂` and `η̂`, and *no* `ℤ₂`-exponent node at
all; §5.1's `resolvedAt_npcW` already asks for nothing but a resolver correct at those two.  So
the honest object is `E = npcResolver N d`, and with it §5.2's two arithmetic hypotheses **both
disappear**: `resolvesAt_npcFamOf` carries exactly `hN` and `hord`, the same two hypotheses
`Count.resolvesAt_gammaFam` carries for the four `ω₂`-only rows, and no more.  In particular
there is no `2`-group restriction and no `η ≡ 1 (mod 2^a)` congruence.

§5.3's two negatives are untouched and still bound what may be claimed: they are statements about
*constant* resolvers, and `npcResolver N d` is not constant — `npcResolver_ne_const` records that
this is exactly how the row escapes them, at the very targets where `not_constant_resolver_of_odd`
bites. -/

section TwoValued

open GQ2.Dyadic.Certificates Words.Npc

/-! ### §7.1 The resolver

Two values, and the `ℤ̂`-elements they sit at are distinct for every `η`
(`Words.Npc.toZhat_ne_omega2`), so the definition by cases is well posed and both projections are
`rfl`-level. -/

/-- **The procyclic-`N` row's `ℤ̂`-resolver at level `N`** — CB-FR's two values, assembled:
`omega2Exp N` at `ω₂` and `1 + padicOmega2Exp (η − 1) N` at `η̂`.  Both are functions of the target
level `N` and the branch datum alone, which is CB-TR's target-dependence principle applied twice
rather than once.

The value away from the two nodes is irrelevant — `npcW` has no other profinite exponent — and is
taken to be the `η̂` one so that the definition needs a single decision. -/
noncomputable def npcResolver (N : ℕ) (d : EtaData) (γ : Zhat) : ℤ :=
  @ite _ (γ = omega2) (Classical.propDecidable _) (omega2Exp N : ℤ)
    ((1 + padicOmega2Exp (d.toPadic - 1) N : ℕ) : ℤ)

@[simp] theorem npcResolver_omega2 (N : ℕ) (d : EtaData) :
    npcResolver N d omega2 = (omega2Exp N : ℤ) := if_pos rfl

@[simp] theorem npcResolver_toZhat (N : ℕ) (d : EtaData) :
    npcResolver N d d.toZhat = ((1 + padicOmega2Exp (d.toPadic - 1) N : ℕ) : ℤ) :=
  if_neg (Words.Npc.toZhat_ne_omega2 d)

/-- **The resolver is genuinely two-valued at the count lane's own level**: `3` at `ω₂` and `1` at
`η̂`, for every `1`-unit `η`.

This is exactly how §7 escapes §5.3, and it escapes it without weakening it:
`not_constant_resolver_of_odd` and `no_constant_pin_npcFam_at_six` are statements about *constant*
resolvers and both remain true — the row's obstruction was never to resolution as such, only to
resolving two different profinite exponents with one integer. -/
theorem npcResolver_ne_const (d : EtaData) (z : ℤ_[2]) (hd : d.toPadic = 1 + 2 * z) :
    npcResolver 6 d omega2 ≠ npcResolver 6 d d.toZhat := by
  rw [npcResolver_omega2, npcResolver_toZhat, Ne, Nat.cast_inj]
  exact npc_levels_ne_at_six z hd

/-! ### §7.2 The family at a general resolver, and the resolution with no side condition -/

variable {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]

/-- **The procyclic-`N` family at an arbitrary resolver pair.**  `Certificates.Npc.npcFam` is the
constant instance (`npcFamOf_const`, by `rfl`), so this is a generalization of the frozen family
and not a competitor to it: everything below specializes back. -/
noncomputable def npcFamOf (α r h q : ℕ) (d : EtaData) (E : Zhat → ℤ) (E₂ : ℤ_[2] → ℤ) :
    Fin 2 → FreeGroup (Generator (2 + 2 * h)) :=
  fun k => heisToFree E E₂ (gammaFam (2 + 2 * h) q (Words.Npc.npcW α r h d) k)

@[simp] theorem npcFamOf_zero (α r h q : ℕ) (d : EtaData) (E : Zhat → ℤ) (E₂ : ℤ_[2] → ℤ) :
    npcFamOf α r h q d E E₂ 0 = heisToFree E E₂ (tameRelW (2 + 2 * h) q) := rfl

@[simp] theorem npcFamOf_one (α r h q : ℕ) (d : EtaData) (E : Zhat → ℤ) (E₂ : ℤ_[2] → ℤ) :
    npcFamOf α r h q d E E₂ 1 = heisToFree E E₂ (Words.Npc.npcW α r h d) := rfl

/-- The frozen family is the constant instance. -/
theorem npcFamOf_const (α r h q e : ℕ) (d : EtaData) :
    npcFamOf α r h q d (fun _ => (e : ℤ)) (fun _ => (e : ℤ)) = Npc.npcFam α r h q e d :=
  (npcFam_eq_gammaFam α r h q e d).symm

/-- **The procyclic-`N` row resolves at every target killed by `N`, with no side condition.**

This is the row's ticket into the count lane, and the exact analogue of
`Count.resolvesAt_gammaFam` for a word that is not `ω₂`-only: same two hypotheses (`N ≠ 0` and
`hord`), same shape of conclusion, nothing extra.  Compare `resolvesAt_npcFam`, which needs `e` to
be simultaneously both levels of the target — a demand §5.3 shows is unsatisfiable at the count
lane's own level `6`. -/
theorem resolvesAt_npcFamOf {N : ℕ} (hN : N ≠ 0) (hord : ∀ x : Q, orderOf x ∣ N)
    (α r h q : ℕ) (d : EtaData) (E₂ : ℤ_[2] → ℤ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.Npc.npcW α r h d))
      (npcFamOf α r h q d (npcResolver N d) E₂) Q := by
  refine resolvesAt_of_resolvedAt ?_
  have hωx : ∀ x : Q, x ^ᶻ omega2 = x ^ npcResolver N d omega2 := by
    intro x
    rw [npcResolver_omega2, PWord.zpowHat_omega2_zpow hN (hord x), zpow_natCast]
  have hηx : ∀ x : Q, x ^ᶻ d.toZhat = x ^ npcResolver N d d.toZhat := by
    intro x
    rw [npcResolver_toZhat, EtaData.toZhat, zpowHat_etaHatZ_zpow hN (hord x), zpow_natCast]
  intro f k
  match k with
  | 0 => exact PWord.resolvedAt_of_isOmega2Only f _ _ hωx _ (isOmega2Only_tameRelW _ q)
  | 1 => exact resolvedAt_npcW f hωx hηx α r

/-! ### §7.3 The Stokes payload at the two-valued resolver

A branch's `hres`, `hd` and `hend` must be read at *one* family (§4's audit item), so moving the
row to `npcFamOf` obliges us to carry the Stokes endpoint across.  It carries for free, and the
reason is the one §4 already identified for the `e = 1` twins: the endpoint condition sees only
the mod-`2` **abelianized** exponent vector, and `npcW`'s two `η̂`-flavoured factors — the front
block `[x₀, A]` and the correction `E_{r,η} = [D_{r,η}, x₁]` — are commutators.  So `E`'s value at
`η̂` is invisible to it, and `E₂` is never consulted at all because `npcW` has no `z2pow` node.

Only `E ω₂` survives, through the single visible `ω₂`-node `(x₂τ)^{ω₂}`, and all it has to be is
odd.  `npc_isStokesEndpoint` is therefore the constant instance of `npcOf_isStokesEndpoint`, not
the other way round. -/

/-- An odd **integer** scalar is the identity on `ZMod 2` values — the `ℤ`-native twin of
`zsmul_natCast_zmod2_odd`, needed because a general resolver's `ω₂`-value is an integer and not
the cast of a natural. -/
theorem zsmul_zmod2_odd {k : ℤ} (hk : Odd k) (z : ZMod 2) : k • z = z := by
  obtain ⟨m, rfl⟩ := hk
  have h : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by push_cast [CharTwo.two_eq_zero]; ring
  rw [zsmul_eq_mul, h, one_mul]

/-- **The endpoint condition at an arbitrary resolver.**  Only `Odd (E ω₂)` is used; the resolver
is unconstrained at `η̂` and `E₂` is unconstrained everywhere. -/
theorem npcOf_isStokesEndpoint {α r h q : ℕ} {E : Zhat → ℤ} {E₂ : ℤ_[2] → ℤ} (hα : 1 ≤ α)
    (hq : Even q) (he : Odd (E omega2)) (d : EtaData) :
    IsStokesEndpoint (npcFamOf α r h q d E E₂) := by
  intro i
  rw [Fin.sum_univ_two, npcFamOf_zero, npcFamOf_one]
  have htame : heisEps i (heisToFree E E₂ (tameRelW (2 + 2 * h) q))
      = heisEps i (FreeGroup.of Generator.tau)
        * (heisEps i (FreeGroup.of Generator.tau) ^ (q : ℤ))⁻¹ := by
    rw [tameRelW, heisToFree, PWord.evalZ_mul, PWord.evalZ_conj, PWord.evalZ_inv,
      PWord.evalZ_zpow, PWord.evalZ_gen, PWord.evalZ_gen, map_mul, map_conjR,
      conjR_eq_self_of_comm, map_inv, map_zpow]
  have hwild : heisEps i (heisToFree E E₂ (npcW α r h d))
      = heisEps i (FreeGroup.of (Words.coreLetter h 0)) ^ ((2 : ℤ) + 2 ^ α)
        * ((heisEps i (FreeGroup.of (Words.coreLetter h 2)))⁻¹
            * (heisEps i (FreeGroup.of (Words.coreLetter h 2))
                * heisEps i (FreeGroup.of Generator.tau)) ^ E omega2) := by
    rw [npcW, heisToFree, PWord.evalZ_prodList]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, PWord.evalZ_zpow, PWord.evalZ_gen, map_zpow,
      PWord.evalZ_comm, monoidHom_commR_eq_one, PWord.evalZ_inv, PWord.evalZ_conj,
      PWord.evalZ_gen, PWord.evalZ_prodList, map_inv, map_conjR, conjR_eq_self_of_comm,
      PWord.omega2Pow, PWord.evalZ_profPow, map_zpow, PWord.prodList_cons,
      PWord.prodList_cons, PWord.prodList_nil, PWord.evalZ_mul, PWord.evalZ_mul,
      PWord.evalZ_gen, PWord.evalZ_gen, PWord.evalZ_one, mul_one, map_mul, one_mul,
      eBlockW, PWord.evalZ_comm, monoidHom_commR_eq_one, Npc.heisEps_handlesW]
    simp only [mul_one]
  rw [htame, hwild]
  simp only [Npc.heisEps_of, toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_ofAdd]
  rw [zsmul_natCast_zmod2_even hq, zsmul_zmod2_odd he,
    show ((2 : ℤ) + 2 ^ α) • (if Words.coreLetter h 0 = i then (1 : ZMod 2) else 0) = 0 by
      rw [show ((2 : ℤ) + 2 ^ α) = ((2 + 2 ^ α : ℕ) : ℤ) by push_cast; ring]
      exact zsmul_natCast_zmod2_even (Npc.even_two_add_two_pow hα) _]
  rw [CharTwo.neg_eq, CharTwo.neg_eq]
  abel_nf
  simp [CharTwo.two_eq_zero]

/-! ### §7.4 The matched pair

§4's audit item asks for `hres` and `hend` at **one** family.  For the procyclic-`N` row that
family is `npcFamOf α r h q d (npcResolver N d) E₂`, and the pair is available at every level `N`
that kills the target and has a nontrivial `2`-part — the second condition only because
`IsStokesEndpoint` needs the `ω₂`-value odd, which `omega2Exp` delivers exactly when `2 ∣ N`.

The count lane's own level `6` satisfies both, and so does every `2 ^ a` with `a ≥ 1`; note that
this is the row's *first* pin of any kind at level `6`, since §5.3 shows the constant-resolver
family has none there. -/

/-- `omega2Exp N` is odd whenever `N` has a nontrivial `2`-part — it is `≡ 1` modulo `2^{v₂ N}`
(`GQ2.omega2Exp_modEq_one`), hence modulo `2`. -/
theorem odd_omega2Exp {N : ℕ} (hN : N ≠ 0) (hv : N.factorization 2 ≠ 0) : Odd (omega2Exp N) :=
  Nat.odd_iff.mpr ((omega2Exp_modEq_one hN hv).of_dvd (dvd_pow_self 2 hv))

/-- The two-valued resolver's `ω₂`-value is odd, as an integer. -/
theorem odd_npcResolver_omega2 {N : ℕ} (hN : N ≠ 0) (hv : N.factorization 2 ≠ 0) (d : EtaData) :
    Odd (npcResolver N d omega2) := by
  obtain ⟨m, hm⟩ := odd_omega2Exp hN hv
  exact ⟨m, by rw [npcResolver_omega2, hm]; push_cast; ring⟩

/-- **The endpoint condition at the two-valued resolver**, at every even level. -/
theorem npcResolver_isStokesEndpoint {α r h q N : ℕ} (hα : 1 ≤ α) (hq : Even q) (hN : N ≠ 0)
    (hv : N.factorization 2 ≠ 0) (d : EtaData) (E₂ : ℤ_[2] → ℤ) :
    IsStokesEndpoint (npcFamOf α r h q d (npcResolver N d) E₂) :=
  npcOf_isStokesEndpoint hα hq (odd_npcResolver_omega2 hN hv d) d

/-- **The procyclic-`N` row's matched `(hres, hend)` pair at one family** — the object CB-2…CB-6
consume.  No `2`-group restriction, no congruence on `η`, no constraint relating the branch datum
to the target: the only hypotheses are that the level kills the target and is even. -/
theorem resolvesAt_and_endpoint_npcFamOf {N : ℕ} (hN : N ≠ 0) (hv : N.factorization 2 ≠ 0)
    (hord : ∀ x : Q, orderOf x ∣ N) {α r h q : ℕ} (hα : 1 ≤ α) (hq : Even q) (d : EtaData)
    (E₂ : ℤ_[2] → ℤ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (npcW α r h d))
        (npcFamOf α r h q d (npcResolver N d) E₂) Q
      ∧ IsStokesEndpoint (npcFamOf α r h q d (npcResolver N d) E₂) :=
  ⟨resolvesAt_npcFamOf hN hord α r h q d E₂, npcResolver_isStokesEndpoint hα hq hN hv d E₂⟩

/-- **The pair at the count lane's own level `6`.**  Contrast `no_constant_pin_npcFam_at_six`:
the constant-resolver family has no `e` at all here. -/
theorem resolvesAt_and_endpoint_npcFamOf_six (hord : ∀ x : Q, orderOf x ∣ 6) {α r h q : ℕ}
    (hα : 1 ≤ α) (hq : Even q) (d : EtaData) (E₂ : ℤ_[2] → ℤ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (npcW α r h d))
        (npcFamOf α r h q d (npcResolver 6 d) E₂) Q
      ∧ IsStokesEndpoint (npcFamOf α r h q d (npcResolver 6 d) E₂) := by
  refine resolvesAt_and_endpoint_npcFamOf (by norm_num) ?_ hord hα hq d E₂
  rw [show (6 : ℕ) = 2 ^ 1 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  norm_num

/-- **The resolution at the target's own exponent: no hypotheses at all.**

This is CB-TR's target-dependence principle taken to its conclusion for this row, and it is the
`ω₂`+`η̂` twin of `Count.resolvesAt_heisToFree_exponent`.  Every finite discrete target has a
nonzero exponent that kills it, so the level is never something the count lane has to *assume* —
see §8 for what that does to the standing `orderOf x ∣ 6`. -/
theorem resolvesAt_npcFamOf_exponent (α r h q : ℕ) (d : EtaData) (E₂ : ℤ_[2] → ℤ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (npcW α r h d))
      (npcFamOf α r h q d (npcResolver (Monoid.exponent Q) d) E₂) Q :=
  resolvesAt_npcFamOf Monoid.exponent_ne_zero_of_finite
    (fun x => Monoid.order_dvd_exponent x) α r h q d E₂

end TwoValued

/-! ## §8 The standing exponent hypothesis: `∣ 3` is not available, and is not needed

§6 reduces `Count/Presentation.lean`'s standing `orderOf x ∣ 6` at the split target to
`∀ g : Bg ⧸ D.M, orderOf g ∣ 3` at the lower group, and names the tame head's `τ`-order as the
input.  That reduction is arithmetically correct but the residue is **not a theorem**, and §7
makes it unnecessary.  Both halves are recorded below, because the pair is what actually settles
the count lane's level question.

**§8.1 (negative).**  `GQ2.Dyadic.TameQ.odd_order` concludes `Odd (orderOf t)` — not `orderOf t ∣ 3`
— and only for the `τ`-image, so the `3` never had a formal source.  Worse, at the generality of
§6's `orderOf_wordLift_radT_dvd_six`, which quantifies over every finite `Bg` and every
`RadicalCoverData Bg`, the residue is **false**: the campaign's own witness datum
`GQ2.CardH2GammaA.datum` (the `𝔽₂ → D₈ → 𝔽₂²` cover) has `Bg ⧸ D.M` of order `2`, and `2 ∤ 3`.
So `orderOf_wordLift_radT_dvd_six`'s `hbase` cannot be discharged from `D` alone, at all.

**§8.2 (positive).**  It does not need to be.  The `6` was never a fact about the target — it was
the arithmetic needed to make a *constant* resolver honest (`omega2Exp 6 = 3`).  Once the resolver
is chosen at the target, as CB-TR's redesign intends and as §7 completes for the last row, the
level is `Monoid.exponent Q`, which every finite target supplies for free.  So the honest lift-level
statement is hypothesis-free, and so is the resolution that consumes it.

⚠ What does *not* become free is the Stokes endpoint: it needs the `ω₂`-value odd, i.e. `2 ∣ N`
(`odd_omega2Exp`).  On the split target that is the statement that the `2`-torsion coefficient
module `Additive ↥D.T` is nontrivial, which is a condition on the branch data — a real one, but a
much weaker and much more clearly-sourced one than `∣ 3`. -/

section ExponentHypothesis

open GQ2.FoxH GQ2.SectionEight GQ2.SectionEight.AffineTLift

/-! ### §8.1 The `∣ 3` residue is refuted by the campaign's own witness -/

/-- The witness datum's lower group `Bg ⧸ D.M` has an element of order `2`: the class of the
rotation `r 1`, which is outside `M = ker φ₀ = {r 0, sr 0}`. -/
theorem cardH2GammaA_sq_eq_one :
    (QuotientGroup.mk (DihedralGroup.r 1) : CardH2GammaA.Base ⧸ CardH2GammaA.datum.M) ^ 2 = 1 := by
  rw [← QuotientGroup.mk'_apply, ← map_pow, show (DihedralGroup.r 1 : CardH2GammaA.Base) ^ 2 = 1 by
    decide, map_one]

theorem cardH2GammaA_ne_one :
    (QuotientGroup.mk (DihedralGroup.r 1) : CardH2GammaA.Base ⧸ CardH2GammaA.datum.M) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff]
  show (DihedralGroup.r 1 : CardH2GammaA.Base) ∉ CardH2GammaA.Mlayer
  rw [CardH2GammaA.Mlayer, MonoidHom.mem_ker]
  decide

/-- **§6's residue is not a theorem.**  `∀ g : Bg ⧸ D.M, orderOf g ∣ 3` fails at the campaign's own
`RadicalCoverData` witness, so no proof of it from `(D : RadicalCoverData Bg)` alone can exist —
and `orderOf_wordLift_radT_dvd_six` is stated at exactly that generality.

The reason is visible in the statement of the input: `GQ2.Dyadic.TameQ.odd_order` gives `Odd`, and
`Odd` does not give `∣ 3`.  Nothing is wrong with §6's arithmetic — `6 = 2 · 3` is right — but the
`3` is a branch-data assumption, not a consequence of the tame boundary. -/
theorem not_forall_orderOf_dvd_three_datum :
    ¬ ∀ g : CardH2GammaA.Base ⧸ CardH2GammaA.datum.M, orderOf g ∣ 3 := by
  intro h
  refine cardH2GammaA_ne_one (orderOf_eq_one_iff.mp (Nat.dvd_one.mp ?_))
  simpa using Nat.dvd_gcd (h _) (orderOf_dvd_of_pow_eq_one cardH2GammaA_sq_eq_one)

/-! ### §8.2 The hypothesis-free replacement -/

variable {Bg : Type} [Group Bg] [Finite Bg]

/-- **The lift-level bound with no hypothesis at all** — §6's `orderOf_wordLift_radT_dvd` at the
lower group's own exponent, which always exists.  This is the honest form of the `6`: not a
number, a function of the target. -/
theorem orderOf_wordLift_radT_dvd_exponent (D : RadicalCoverData Bg)
    (x : WordLift (Additive ↥D.T) (Bg ⧸ D.M)) :
    orderOf x ∣ 2 * Monoid.exponent (Bg ⧸ D.M) :=
  orderOf_wordLift_radT_dvd D (fun g => Monoid.order_dvd_exponent g) x

/-- The `V`-side twin. -/
theorem orderOf_wordLift_vmod_dvd_exponent {D : RadicalCoverData Bg} (DD : DescData D)
    {E : Type} [Group E] [DistribMulAction E DD.Vmod] (x : WordLift DD.Vmod E) :
    orderOf x ∣ 2 * Monoid.exponent E :=
  orderOf_wordLift_vmod_dvd DD (fun g => Monoid.order_dvd_exponent g) x

/-- **The level fact, at the generality both split targets need.**  `2 · exp G` is nonzero and
even for every finite group `G` — the two conditions §7.4's matched pair asks of a level, both
automatic.  The evenness is the lift level itself, so it costs nothing: it is the `2`-torsion of
the coefficient module (`Additive ↥D.T` on the `T` side, `DD.Vmod` on the `V` side) showing up as
a factor of `N`.

⚠ The hypothesis is `[Group G]`, not `[Monoid G]`: `Monoid.exponent_ne_zero_of_finite` needs
`LeftCancelMonoid`, and cancellation is exactly what a bare finite monoid does not give — the
exponent of a finite monoid can be `0`.  Both call sites are groups (`Bg ⧸ D.M` and the `V`-side
`E`), so nothing is lost. -/
theorem twoMulExponent_ne_zero_and_even (G : Type*) [Group G] [Finite G] :
    2 * Monoid.exponent G ≠ 0 ∧ (2 * Monoid.exponent G).factorization 2 ≠ 0 := by
  have he : Monoid.exponent G ≠ 0 := Monoid.exponent_ne_zero_of_finite
  refine ⟨Nat.mul_ne_zero two_ne_zero he, ?_⟩
  rw [Nat.factorization_mul two_ne_zero he, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two]
  simp

/-- The split target's level `2 · exp(Bg ⧸ D.M)` is nonzero and even — the `Bg ⧸ D.M` instance of
`twoMulExponent_ne_zero_and_even`.  Kept under its own name because §7.4's and §10's split rows
all cite it; the statement is unchanged, only the proof now goes through the general lemma. -/
theorem splitLevel_ne_zero_and_even (D : RadicalCoverData Bg) :
    2 * Monoid.exponent (Bg ⧸ D.M) ≠ 0
      ∧ (2 * Monoid.exponent (Bg ⧸ D.M)).factorization 2 ≠ 0 :=
  twoMulExponent_ne_zero_and_even _

/-- **The procyclic-`N` row's matched pair at the count lane's own split target, with no
hypothesis about the target at all.**

This is the end of the level question for this row.  `hord` comes from §8.2's exponent bound and
the evenness from the lift level, so what §6 tried to obtain from the tame head — and could not —
is simply not needed: `2 · exp(Bg ⧸ D.M)` is a level, it kills the target, and it is even because
`Additive ↥D.T` is `2`-torsion.  The only remaining hypotheses are the branch-word conditions
`1 ≤ α` and `Even q`, which are conditions on the *word*, not the target. -/
theorem resolvesAt_and_endpoint_npcFamOf_split (D : RadicalCoverData Bg)
    [TopologicalSpace (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    [DiscreteTopology (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    {α r h q : ℕ} (hα : 1 ≤ α) (hq : Even q) (d : EtaData) (E₂ : ℤ_[2] → ℤ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.Npc.npcW α r h d))
        (npcFamOf α r h q d (npcResolver (2 * Monoid.exponent (Bg ⧸ D.M)) d) E₂)
        (WordLift (Additive ↥D.T) (Bg ⧸ D.M))
      ∧ IsStokesEndpoint
          (npcFamOf α r h q d (npcResolver (2 * Monoid.exponent (Bg ⧸ D.M)) d) E₂) :=
  resolvesAt_and_endpoint_npcFamOf (splitLevel_ne_zero_and_even D).1
    (splitLevel_ne_zero_and_even D).2 (orderOf_wordLift_radT_dvd_exponent D) hα hq d E₂

end ExponentHypothesis

/-! ## §9 The procyclic-`M` row's `.hat` display

§5.4 flags this as uncovered: `Words.Mpc.EtaDisplay.hat` denotes the **same** `η̂` node as the
procyclic-`N` conjugator (`mpc_hatDisplay_zhat`, by `rfl`), so §3's `resolvesAt_mpcFam` excludes
it exactly as §3 excludes the procyclic-`N` row, and the fix is the mpc-side twin of §5.1's walk.

It is mechanical, and for the reason CB-FR predicted: `Words.Mpc.isOmega2Only_mpcW`'s proof is a
walk over the same thirteen factors, and the display enters at exactly two of them — the two
commutators `[C₀, D]` and `[Ĉ₀, D]`.  Replacing each `ω₂`-only leaf by `resolvedAt_of_isOmega2Only`
and those two by `resolvedAt_etaDisplay` is the whole content.

The payoff is that **one resolver serves both rows**: the `.hat` display's exponent is
`EtaData.toZhat ⟨num, den⟩`, so `npcResolver N ⟨num, den⟩` of §7.1 is already correct there, with
no new definition and no new arithmetic. -/

section MpcHat

open Words Words.Mpc

/-! ### §9.1 The walk -/

section Walk

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {h : ℕ} {E : Zhat → ℤ} {E₂ : ℤ_[2] → ℤ}
  (μ : Generator (2 + 2 * h) → G)

/-- The `D`-display is resolved as soon as `E` is correct at the `ℤ̂`-exponent it denotes.  On the
`.one` and `.lit` displays there is no profinite node and the hypothesis is unused; on `.hat` it
is the whole content. -/
theorem resolvedAt_etaDisplay {η : EtaDisplay} (hη : ∀ x : G, x ^ᶻ η.zhat = x ^ E η.zhat) :
    PWord.ResolvedAt μ E E₂ (η.toPWord (n := 2 + 2 * h)) := by
  cases η with
  | one => exact trivial
  | lit k => exact trivial
  | hat num den => exact ⟨trivial, hη _⟩

/-- **The `ResolvedAt` walk over `mpcW`** — the mpc-side twin of §5.1's `resolvedAt_npcW`, valid
at every display.  Like `npcW`, `mpcW` has no `ℤ₂`-exponent node, so `E₂` is unconstrained. -/
theorem resolvedAt_mpcW (hω : ∀ x : G, x ^ᶻ omega2 = x ^ E omega2) {η : EtaDisplay}
    (hη : ∀ x : G, x ^ᶻ η.zhat = x ^ E η.zhat) (α r pp : ℕ) :
    PWord.ResolvedAt μ E E₂ (mpcW α r pp η h) := by
  have hres : ∀ w : PWord (Generator (2 + 2 * h)), w.IsOmega2Only → PWord.ResolvedAt μ E E₂ w :=
    fun w => PWord.resolvedAt_of_isOmega2Only μ E E₂ hω w
  refine resolvedAt_prodList μ E E₂ fun w hw => ?_
  simp only [linFactors, hatFactors, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with (((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) |
    (rfl | rfl)) | htail
  · exact hres _ (isOmega2Only_aW (s r) (m α))
  · exact ⟨hres _ (isOmega2Only_aW (s r) (m α)), hres _ (isOmega2Only_bW pp)⟩
  · exact hres _ (isOmega2Only_c0W (s r))
  · exact ⟨hres _ (isOmega2Only_c0W (s r)), resolvedAt_etaDisplay μ hη⟩
  · exact hres _ (isOmega2Only_e01W (pp + s r * m α) (s r * m α))
  · exact hres _ (isOmega2Only_e2W (s r) (m α) pp)
  · exact hres _ (isOmega2Only_aHatW (s r) (m α))
  · exact ⟨hres _ (isOmega2Only_aHatW (s r) (m α)), hres _ (isOmega2Only_bHatW pp)⟩
  · exact hres _ (isOmega2Only_c0HatW (s r))
  · exact ⟨hres _ (isOmega2Only_c0HatW (s r)), resolvedAt_etaDisplay μ hη⟩
  · exact hres _ (isOmega2Only_e01W (pp + s r * m α) (s r * m α))
  · exact hres _ (isOmega2Only_dW 0)
  · exact ⟨hres _ (isOmega2Only_dW 0), hres _ (isOmega2Only_dW 1)⟩
  · obtain rfl := eq_handlesW_of_mem_handleTail htail
    exact hres _ (isOmega2Only_handlesW _)

end Walk

/-! ### §9.2 The family at a general resolver, and the `.hat` row's resolution -/

variable {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]

/-- **The procyclic-`M` family at an arbitrary resolver pair.** -/
noncomputable def mpcFamOf (α r pp h q : ℕ) (η : EtaDisplay) (E : Zhat → ℤ) (E₂ : ℤ_[2] → ℤ) :
    Fin 2 → FreeGroup (Generator (2 + 2 * h)) :=
  fun k => heisToFree E E₂ (gammaFam (2 + 2 * h) q (mpcW α r pp η h) k)

/-- The frozen family is the constant instance. -/
theorem mpcFamOf_const (α r pp h q e : ℕ) (η : EtaDisplay) :
    mpcFamOf α r pp h q η (fun _ => (e : ℤ)) (fun _ => (e : ℤ))
      = Certificates.MProcyclic.mpcFam α r pp h q e η :=
  (mpcFam_eq_gammaFam α r pp h q e η).symm

/-- **The procyclic-`M` row's `η̂`-display resolves, at every target killed by `N`, with no side
condition** — §5.4's uncovered case, closed at the same resolver the procyclic-`N` row uses.

The two rows share the node, so they share the resolver: `npcResolver N ⟨num, den⟩` is correct at
`ω₂` by construction and at `(EtaDisplay.hat num den).zhat` because that exponent *is*
`EtaData.toZhat ⟨num, den⟩` (`mpc_hatDisplay_zhat`). -/
theorem resolvesAt_mpcFamOf_hat {N : ℕ} (hN : N ≠ 0) (hord : ∀ x : Q, orderOf x ∣ N)
    (α r pp h q : ℕ) (num den : ℤ) (E₂ : ℤ_[2] → ℤ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (mpcW α r pp (.hat num den) h))
      (mpcFamOf α r pp h q (.hat num den) (npcResolver N ⟨num, den⟩) E₂) Q := by
  refine resolvesAt_of_resolvedAt ?_
  have hωx : ∀ x : Q, x ^ᶻ omega2 = x ^ npcResolver N (⟨num, den⟩ : EtaData) omega2 := by
    intro x
    rw [npcResolver_omega2, PWord.zpowHat_omega2_zpow hN (hord x), zpow_natCast]
  have hηx : ∀ x : Q, x ^ᶻ (EtaDisplay.hat num den).zhat
      = x ^ npcResolver N (⟨num, den⟩ : EtaData) ((EtaDisplay.hat num den).zhat) := by
    intro x
    rw [show (EtaDisplay.hat num den).zhat = EtaData.toZhat ⟨num, den⟩ from rfl,
      npcResolver_toZhat, EtaData.toZhat, zpowHat_etaHatZ_zpow hN (hord x), zpow_natCast]
  intro f k
  match k with
  | 0 => exact PWord.resolvedAt_of_isOmega2Only f _ _ hωx _ (isOmega2Only_tameRelW _ q)
  | 1 => exact resolvedAt_mpcW f hωx hηx α r pp

/-! ### §9.3 The Stokes payload, and the `.hat` row's matched pair

The mpc lane's endpoint computation was already written resolver-generically —
`Certificates.MProcyclic.epsZ_mpcW` quantifies over `E`, `E₂` **and** the display, because the
display sits inside the two commutators `[C₀, D]`, `[Ĉ₀, D]` and `epsZ_comm` kills it there.  So
unlike the procyclic-`N` row (§7.3), nothing has to be re-walked: supplying `Odd (E ω₂)` in place
of `Odd e` is the entire change. -/

/-- **The procyclic-`M` endpoint condition at an arbitrary resolver**, at every display. -/
theorem mpcOf_isStokesEndpoint {α r pp h q : ℕ} {E : Zhat → ℤ} {E₂ : ℤ_[2] → ℤ} (hα : 1 ≤ α)
    (hq : Even q) (he : Odd (E omega2)) (η : EtaDisplay) :
    IsStokesEndpoint (mpcFamOf α r pp h q η E E₂) := by
  intro i
  rw [Fin.sum_univ_two]
  show Multiplicative.toAdd
        (Certificates.MProcyclic.epsZ E E₂ i (Certificates.tameRelW (2 + 2 * h) q))
      + Multiplicative.toAdd (Certificates.MProcyclic.epsZ E E₂ i (mpcW α r pp η h)) = 0
  rw [Certificates.MProcyclic.epsZ_tameRelW, Certificates.MProcyclic.epsZ_mpcW _ _ _ hα,
    Certificates.MProcyclic.epsZ_dW]
  simp only [Certificates.MProcyclic.epsZ_gen, toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_ofAdd]
  rw [zsmul_natCast_zmod2_even hq, zsmul_zmod2_odd he, CharTwo.neg_eq, CharTwo.neg_eq]
  abel_nf
  simp [CharTwo.two_eq_zero]

/-- **The `.hat` row's matched `(hres, hend)` pair at one family** — the procyclic-`M` twin of
`resolvesAt_and_endpoint_npcFamOf`, and the statement §5.4 said the row was missing. -/
theorem resolvesAt_and_endpoint_mpcFamOf_hat {N : ℕ} (hN : N ≠ 0) (hv : N.factorization 2 ≠ 0)
    (hord : ∀ x : Q, orderOf x ∣ N) {α r pp h q : ℕ} (hα : 1 ≤ α) (hq : Even q) (num den : ℤ)
    (E₂ : ℤ_[2] → ℤ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (mpcW α r pp (.hat num den) h))
        (mpcFamOf α r pp h q (.hat num den) (npcResolver N ⟨num, den⟩) E₂) Q
      ∧ IsStokesEndpoint (mpcFamOf α r pp h q (.hat num den) (npcResolver N ⟨num, den⟩) E₂) :=
  ⟨resolvesAt_mpcFamOf_hat hN hord α r pp h q num den E₂,
   mpcOf_isStokesEndpoint hα hq (odd_npcResolver_omega2 hN hv _) _⟩

end MpcHat

/-! ## §10 All five rows at one level, and what that leaves owed

§7 and §9 close the two rows that were outside the `ω₂`-only fragment.  What §8 changes for the
*other* four is smaller but just as decisive: their `resolvesAt_*` were **already generic in the
level `N`** (`Count.resolvesAt_nCompactFam`, and §3's three), and it was only the *pins* of §3.1
that fixed `N = 6` or `N = 2 ^ a`.  With `∣ 3` refuted, those pins have no source — but nothing
needs re-proving, because `odd_omega2Exp` supplies the endpoint's `Odd e` at the level-chosen
`e = omega2Exp N` just as it did at the literal `3`.

So the whole count lane runs at one level, and §8.2 says which: `2 · exp(Bg ⧸ D.M)`, nonzero and
even for free.  Below, each of the five rows as a matched `(hres, hend)` pair at an arbitrary
nonzero even level, then (CB-LV2) **every** row instantiated at that split target, where the two
level conditions and `hord` are all discharged and what is left is only the branch-word conditions
`1 ≤ α`, `Even q` and the display's `IsOmega2Only`.  The `V`-side twin of the pilot row runs at
`2 · exp E` instead, which is why §8.2's level fact is proved for an arbitrary finite group
(`twoMulExponent_ne_zero_and_even`) and `splitLevel_ne_zero_and_even` is its `Bg ⧸ D.M` instance.

Rows 5 and 5' (procyclic `N`, and the procyclic-`M` `.hat` display's own resolver) are the two
that need `npcResolver` rather than `omega2Exp`; the first is §8.2's
`resolvesAt_and_endpoint_npcFamOf_split`, the second is below. -/

section AllFive

open GQ2.FoxH GQ2.SectionEight GQ2.SectionEight.AffineTLift GQ2.Dyadic.Certificates

variable {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
variable {N : ℕ} (hN : N ≠ 0) (hv : N.factorization 2 ≠ 0) (hord : ∀ x : Q, orderOf x ∣ N)

include hN hv hord

/-- **Row 1, compact `N`.** -/
theorem resolvesAt_and_endpoint_nCompactFam {α h q : ℕ} (hα : 1 ≤ α) (hq : Even q) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.nCompactW α h))
        (nCompactFam α h q (omega2Exp N)) Q
      ∧ IsStokesEndpoint (nCompactFam α h q (omega2Exp N)) :=
  ⟨resolvesAt_nCompactFam hN hord α h q, nCompact_isStokesEndpoint hα hq (odd_omega2Exp hN hv)⟩

/-- **Row 2, compact `M`.** -/
theorem resolvesAt_and_endpoint_mCompactFam {α h q : ℕ} (hq : Even q) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.MCompact.mCompactW α h))
        (MCompact.mCompactFam α h q (omega2Exp N)) Q
      ∧ IsStokesEndpoint (MCompact.mCompactFam α h q (omega2Exp N)) :=
  ⟨resolvesAt_mCompactFam hN hord α h q,
   MCompact.mCompact_isStokesEndpoint hq (odd_omega2Exp hN hv)⟩

/-- **Row 3, `L_sq`.** -/
theorem resolvesAt_and_endpoint_lSqFam {h q : ℕ} (hq : Even q) :
    ResolvesAt (gammaFam (2 * h + 1) q (Words.LSq.lSqW h))
        (LSqStokes.lSqFam h q (omega2Exp N)) Q
      ∧ IsStokesEndpoint (LSqStokes.lSqFam h q (omega2Exp N)) :=
  ⟨resolvesAt_lSqFam hN hord h q, LSqStokes.lSq_isStokesEndpoint hq (odd_omega2Exp hN hv)⟩

/-- **Row 4, procyclic `M`, at an `ω₂`-only display.**  The `.hat` display is
`resolvesAt_and_endpoint_mpcFamOf_hat` of §9.3. -/
theorem resolvesAt_and_endpoint_mpcFam {α r pp h q : ℕ} (hα : 1 ≤ α) (hq : Even q)
    {η : Words.Mpc.EtaDisplay} (hη : η.IsOmega2Only) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.Mpc.mpcW α r pp η h))
        (MProcyclic.mpcFam α r pp h q (omega2Exp N) η) Q
      ∧ IsStokesEndpoint (MProcyclic.mpcFam α r pp h q (omega2Exp N) η) :=
  ⟨resolvesAt_mpcFam hN hord α r pp h q hη,
   MProcyclic.mpc_isStokesEndpoint hα hq (odd_omega2Exp hN hv)⟩

omit hN hv hord in
/-- **The pilot row at the split target, with no hypothesis about the target** — the compact-`N`
twin of §8.2's `resolvesAt_and_endpoint_npcFamOf_split`, and the shape
`Count/Presentation.lean`'s `sqrtNegTwo_*_gammaR_nCompact` want in place of their `orderOf x ∣ 6`.

The `√−2` pilot itself is the `(α, h, q) = (2, 0, 2)` instance. -/
theorem resolvesAt_and_endpoint_nCompactFam_split {Bg : Type} [Group Bg] [Finite Bg]
    (D : RadicalCoverData Bg)
    [TopologicalSpace (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    [DiscreteTopology (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    {α h q : ℕ} (hα : 1 ≤ α) (hq : Even q) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.nCompactW α h))
        (nCompactFam α h q (omega2Exp (2 * Monoid.exponent (Bg ⧸ D.M))))
        (WordLift (Additive ↥D.T) (Bg ⧸ D.M))
      ∧ IsStokesEndpoint (nCompactFam α h q (omega2Exp (2 * Monoid.exponent (Bg ⧸ D.M)))) :=
  resolvesAt_and_endpoint_nCompactFam (splitLevel_ne_zero_and_even D).1
    (splitLevel_ne_zero_and_even D).2 (orderOf_wordLift_radT_dvd_exponent D) hα hq

omit hN hv hord in
/-- **Row 2, compact `M`, at the split target.** -/
theorem resolvesAt_and_endpoint_mCompactFam_split {Bg : Type} [Group Bg] [Finite Bg]
    (D : RadicalCoverData Bg)
    [TopologicalSpace (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    [DiscreteTopology (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    {α h q : ℕ} (hq : Even q) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.MCompact.mCompactW α h))
        (MCompact.mCompactFam α h q (omega2Exp (2 * Monoid.exponent (Bg ⧸ D.M))))
        (WordLift (Additive ↥D.T) (Bg ⧸ D.M))
      ∧ IsStokesEndpoint
          (MCompact.mCompactFam α h q (omega2Exp (2 * Monoid.exponent (Bg ⧸ D.M)))) :=
  resolvesAt_and_endpoint_mCompactFam (splitLevel_ne_zero_and_even D).1
    (splitLevel_ne_zero_and_even D).2 (orderOf_wordLift_radT_dvd_exponent D) hq

omit hN hv hord in
/-- **Row 3, `L_sq`, at the split target.** -/
theorem resolvesAt_and_endpoint_lSqFam_split {Bg : Type} [Group Bg] [Finite Bg]
    (D : RadicalCoverData Bg)
    [TopologicalSpace (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    [DiscreteTopology (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    {h q : ℕ} (hq : Even q) :
    ResolvesAt (gammaFam (2 * h + 1) q (Words.LSq.lSqW h))
        (LSqStokes.lSqFam h q (omega2Exp (2 * Monoid.exponent (Bg ⧸ D.M))))
        (WordLift (Additive ↥D.T) (Bg ⧸ D.M))
      ∧ IsStokesEndpoint (LSqStokes.lSqFam h q (omega2Exp (2 * Monoid.exponent (Bg ⧸ D.M)))) :=
  resolvesAt_and_endpoint_lSqFam (splitLevel_ne_zero_and_even D).1
    (splitLevel_ne_zero_and_even D).2 (orderOf_wordLift_radT_dvd_exponent D) hq

omit hN hv hord in
/-- **Row 4, procyclic `M` at an `ω₂`-only display, at the split target.** -/
theorem resolvesAt_and_endpoint_mpcFam_split {Bg : Type} [Group Bg] [Finite Bg]
    (D : RadicalCoverData Bg)
    [TopologicalSpace (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    [DiscreteTopology (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    {α r pp h q : ℕ} (hα : 1 ≤ α) (hq : Even q)
    {η : Words.Mpc.EtaDisplay} (hη : η.IsOmega2Only) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.Mpc.mpcW α r pp η h))
        (MProcyclic.mpcFam α r pp h q (omega2Exp (2 * Monoid.exponent (Bg ⧸ D.M))) η)
        (WordLift (Additive ↥D.T) (Bg ⧸ D.M))
      ∧ IsStokesEndpoint
          (MProcyclic.mpcFam α r pp h q (omega2Exp (2 * Monoid.exponent (Bg ⧸ D.M))) η) :=
  resolvesAt_and_endpoint_mpcFam (splitLevel_ne_zero_and_even D).1
    (splitLevel_ne_zero_and_even D).2 (orderOf_wordLift_radT_dvd_exponent D) hα hq hη

omit hN hv hord in
/-- **Row 4', the procyclic-`M` `.hat` display, at the split target** — §9.3's matched pair at the
count lane's own target.  Unlike rows 1–4 the resolver is `npcResolver`, not `omega2Exp`, because
the `.hat` node is the `η̂` one (§5.4); the *level* fed to it is the same split level. -/
theorem resolvesAt_and_endpoint_mpcFamOf_hat_split {Bg : Type} [Group Bg] [Finite Bg]
    (D : RadicalCoverData Bg)
    [TopologicalSpace (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    [DiscreteTopology (WordLift (Additive ↥D.T) (Bg ⧸ D.M))]
    {α r pp h q : ℕ} (hα : 1 ≤ α) (hq : Even q) (num den : ℤ) (E₂ : ℤ_[2] → ℤ) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.Mpc.mpcW α r pp (.hat num den) h))
        (mpcFamOf α r pp h q (.hat num den)
          (npcResolver (2 * Monoid.exponent (Bg ⧸ D.M)) ⟨num, den⟩) E₂)
        (WordLift (Additive ↥D.T) (Bg ⧸ D.M))
      ∧ IsStokesEndpoint (mpcFamOf α r pp h q (.hat num den)
          (npcResolver (2 * Monoid.exponent (Bg ⧸ D.M)) ⟨num, den⟩) E₂) :=
  resolvesAt_and_endpoint_mpcFamOf_hat (splitLevel_ne_zero_and_even D).1
    (splitLevel_ne_zero_and_even D).2 (orderOf_wordLift_radT_dvd_exponent D) hα hq num den E₂

omit hN hv hord in
/-- **Row 1 on the `V` side, at the split target.**  The `V`-side counting target is
`WordLift DD.Vmod E`, so its level is `2 · exp E` and not `2 · exp(Bg ⧸ D.M)`: the lift level is
still the coefficient module's `2`-torsion (`vmod_add_self`), but the *lower group* is now `E`.
This is exactly why §8.2's level fact is stated for an arbitrary finite group. -/
theorem resolvesAt_and_endpoint_nCompactFam_vmod_split {Bg : Type} [Group Bg] [Finite Bg]
    {D : RadicalCoverData Bg} (DD : DescData D)
    {E : Type} [Group E] [Finite E] [DistribMulAction E DD.Vmod]
    [TopologicalSpace (WordLift DD.Vmod E)] [DiscreteTopology (WordLift DD.Vmod E)]
    {α h q : ℕ} (hα : 1 ≤ α) (hq : Even q) :
    ResolvesAt (gammaFam (2 + 2 * h) q (Words.nCompactW α h))
        (nCompactFam α h q (omega2Exp (2 * Monoid.exponent E))) (WordLift DD.Vmod E)
      ∧ IsStokesEndpoint (nCompactFam α h q (omega2Exp (2 * Monoid.exponent E))) :=
  resolvesAt_and_endpoint_nCompactFam (twoMulExponent_ne_zero_and_even E).1
    (twoMulExponent_ne_zero_and_even E).2 (orderOf_wordLift_vmod_dvd_exponent DD) hα hq

end AllFive

/-! ## §11 The `√−2` pilot with nothing left to say about the target

`Count/Presentation.lean` §8's two pilot compositions are stated at an arbitrary level `N` (ticket
CB-LV), carrying `hN`, `hv` and `hord` because that file is *upstream* of this one and cannot see
§8.2.  Here they can be: the level is `2 · exp` of the lower group, and all three conditions are
theorems.  So the two field values of `SourceDataN` hold over `Γ_R` with no arithmetic hypothesis
about the counting target at all — what a branch supplies is `rho`/`theta` and their
compatibilities, surjectivity, and the `StokesDuality` payload, and nothing else.

⚠ The two run at **different** levels, and that is not an oversight: the `T`-side target is
`WordLift (Additive ↥D.T) (Bg ⧸ D.M)` and the `V`-side one is `WordLift DD.Vmod E`, so the lower
groups are `Bg ⧸ D.M` and `E` respectively.  Only the lift factor `2` is common, and it is common
for the same reason both times — the coefficient module is `2`-torsion (`radT_add_self`,
`vmod_add_self`).  This is the pair `twoMulExponent_ne_zero_and_even` exists to serve. -/

section PilotSplit

open GQ2.FoxH GQ2.SectionEight GQ2.SectionEight.AffineTLift GQ2.SectionEight.CentralObstruction
open GQ2.Dyadic.Certificates

variable {Bg : Type} [Group Bg] [TopologicalSpace Bg] [DiscreteTopology Bg] [Finite Bg]
  {D : RadicalCoverData Bg}

/-- **The `√−2` pilot's `tcocycle_card` field value at the count lane's own target.**
`Count.sqrtNegTwo_tcocycle_card_gammaR_nCompact` at `N = 2 · exp(Bg ⧸ D.M)`, with its three level
hypotheses discharged: `hN` and `hv` by `splitLevel_ne_zero_and_even`, `hord` by
`orderOf_wordLift_radT_dvd_exponent`.

This is where the `orderOf x ∣ 6` that §6 reduced and §8.1 refuted finally goes away without
being replaced by anything. -/
theorem sqrtNegTwo_tcocycle_card_gammaR_nCompact_split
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
    (hsurj : Function.Surjective rho)
    (hd : StokesDuality (⇑t)
      (nCompactFam 2 0 2 (omega2Exp (2 * Monoid.exponent (Bg ⧸ D.M)))) (Additive ↥D.T)) :
    Nat.card (TCocycle D rho)
      = (standardNumerics 2).tMult (Nat.card (Additive ↥D.T))
        * Nat.card (fixedPts (Bg ⧸ D.M) (ElemDual (Additive ↥D.T))) :=
  sqrtNegTwo_tcocycle_card_gammaR_nCompact rho hcomp hc (splitLevel_ne_zero_and_even D).1
    (splitLevel_ne_zero_and_even D).2 (orderOf_wordLift_radT_dvd_exponent D) hsurj hd

/-- **The `√−2` pilot's `hZcard` field value at the count lane's own target** — the `V`-side twin,
at `N = 2 · exp E`, with `hN`/`hv` from `twoMulExponent_ne_zero_and_even` and `hord` from
`orderOf_wordLift_vmod_dvd_exponent`. -/
theorem sqrtNegTwo_hZcard_gammaR_nCompact_vmod_split {DD : DescData D}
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
    (hact : ∀ (γ : ((GammaR 2 2 (Words.nCompactW 2 0)) : Type)) (v : DD.Vmod), γ • v = theta γ • v)
    (hc : ∀ g, theta (gammaGen 2 2 (Words.nCompactW 2 0) g) = t g)
    (hsurj : Function.Surjective theta)
    (hd : StokesDuality (⇑t) (nCompactFam 2 0 2 (omega2Exp (2 * Monoid.exponent E))) DD.Vmod)
    (hsimple : IsSimpleModTwo E DD.Vmod) (hnt : ∃ (g : E) (v : DD.Vmod), g • v ≠ v) :
    Nat.card (VCocycle DD rho)
      = Nat.card DD.Vmod * (standardNumerics 2).h1Mult (Nat.card DD.Vmod) :=
  sqrtNegTwo_hZcard_gammaR_nCompact theta hround hact hc (twoMulExponent_ne_zero_and_even E).1
    (twoMulExponent_ne_zero_and_even E).2 (orderOf_wordLift_vmod_dvd_exponent DD) hsurj hd
    hsimple hnt

end PilotSplit

end Count

end GQ2.Dyadic
