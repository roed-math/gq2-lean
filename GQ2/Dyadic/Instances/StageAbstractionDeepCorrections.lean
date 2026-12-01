/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using Claude Opus-5
-/
module

public import GQ2.Dyadic.Instances.StageAbstractionEvenRowSupply
public import GQ2.Dyadic.SqCore.PivotLemma

@[expose] public section

/-!
# The deep correction layer  (W51-EV4A, follow-on)

`GQ2/Dyadic/Instances/StageAbstractionEvenRowSupply.lean` showed that the committed sharp
seam `RowExactLevelFibreLiftSupply` is false in even degree for `α ≥ 3`, and that the repair
is to carry `s = α - 1` fresh digits instead of one (`EvenRowDeepFibreLiftSupply s`).  This
file makes that repair usable **without editing** `StageAbstraction.lean`: it builds the
depth-`s` correction structures alongside the committed ones and lands their output in the
committed `Tuple.DefectReachable`, which is the narrow waist the stage induction consumes.
Everything downstream of `DefectReachable` therefore runs unchanged, and the LSq pins stay
byte-identical because nothing committed is touched.

## The dictionary EV-3f uses

Read the left column in the L template, write the right column in the even clone.  `s` is
the depth; the even lane takes `s = α - 1`.

| committed (L template) | deep replacement | rows correct modulo |
|---|---|---|
| `Tuple.TruncatedAdmissibleCorrection T` | `DeepSharpAdmissibleCorrection 0 T` | `2^(k+1)` |
| `Tuple.SharpAdmissibleCorrection T hk` | `DeepSharpAdmissibleCorrection 1 T` | `2^(k+2)` |
| — (no committed analogue) | `DeepSharpAdmissibleCorrection s T` | `2^(k+1+s)` |
| `Tuple.SharpAdmissibleCorrection.toTruncated` | `DeepSharpAdmissibleCorrection.toTruncated` | any `s` |
| `Tuple.SharpAdmissibleCorrection.toAdmissible Hlift` | `DeepSharpAdmissibleCorrection.toAdmissible Hlift hk` | `Hlift : EvenRowDeepFibreLiftSupply s v G chi` |
| `Tuple.FreshDigitStrictificationSupply T hk` | `DeepFreshDigitStrictificationSupply s T` | must deliver `s` digits, not one |
| `Tuple.TruncatedDefectReachable.toDefectReachable` | `deepTruncatedDefectReachable_toDefectReachable` | output is the **same** `Tuple.DefectReachable` |
| `Tuple.DefectReachable`, `stage_nonempty_all_levels`, … | unchanged | — |

Two indexing warnings, both load-bearing:

* `s` counts digits past the **level index**, not past the committed sharp seam: a depth-`s`
  row is correct modulo `2^(m+s)` at level `m`.  So the committed truncated correction is
  `s = 0`, the committed sharp correction is `s = 1`, and the even lane needs `s = α - 1`.
  At `α = 2` the even lane is the committed seam exactly.
* rows are stated on a **representative**: `∃ g, modified i = levelMk g ∧ chi g ≡ v i`.  This
  avoids carrying the well-definedness side condition of `evenSharpDeepChiLevel` in the
  structure; `DeepSharpAdmissibleCorrection.rows_shadow` and `.of_rows_shadow` translate to
  and from the shadow form when that side condition is available, so either may be used.

## Regression pins

`DeepSharpAdmissibleCorrection.ofSharp`/`.toSharp` convert against the committed sharp
correction at `s = 1`, `.ofTruncated`/`.toTruncated` against the committed truncated one at
`s = 0`, and the `…_correction` pins record that every conversion is the identity on the
correction datum (the remaining fields are `Prop`-valued, hence proof-irrelevant), so the
round trips are literal.

## The seam questions, answered on both branches

* **Is `s = α - 1` enough?**  Yes, unconditionally, on **both** branches and for every
  `α ≥ 2`: `evenRow_deepSupply_imChiM_of_two_le` and `evenRow_deepSupply_imChiN` (§7).  So
  EV-3f needs one depth, not two, and it is the same `α - 1` its `α` already names.  In the
  other direction `evenSharp_not_imageRelLe_imChiM`/`…imChiN` of
  `StageAbstractionEvenRowSupply.lean` refute the committed depth `s = 1` outright; the same
  witnesses have exact depth `m + α - 2` and so defeat every `s ≤ α - 2` by the same count.
  W52-BATCH formalises that count on the `M` branch as §8, which pins the depth **exactly** at
  `s = α - 1`: `evenRow_not_deepSupply_sub_two_imChiM` already fails at `α - 2`.  The `N`
  analogue is the same argument with `nUnit α ^ 2` in place of `mUnit α`, and is not
  formalised.
* **What happens at `α = 2`?**  The depth is then `s = 1`, which is the committed seam, so
  the committed `RowExactLevelFibreLiftSupply` is *true* at `α = 2` on both branches:
  `evenRow_rowSupply_imChiM_two` (because `imChiM 2 = ⊤`, so the character is surjective) and
  `evenRow_rowSupply_imChiN_two` (where it is **not** surjective, since `-1 ∉ imChiN 2`).
  `α ≥ 3` is precisely the regime that needs this file.

## Numbering

1. the depth-`s` correction and its precision calculus;
2. conversion to the committed correction interface;
3. the `s = 0` and `s = 1` regressions against the committed structures;
4. the defect-reachability chain landing in `Tuple.DefectReachable`;
5. sufficiency of the depth `s = α - 1`, reduced to iterated deep square roots;
6. the image identification discharging that reduction on the `M` branch, and the `α = 2`
   `M` verdict;
7. the `N` branch through powers of the generator, giving the uniform depth verdict and the
   `α = 2` `N` verdict;
8. necessity of that depth on the `M` branch: the depth-`s` supply forces the depth-`s`
   filtration containment, and `mUnit α` refutes it for every `s ≤ α - 2`.
-/

namespace GQ2.Dyadic.EvenRowSupply

noncomputable section

open GQ2
open GQ2.Roe.Labute
open GQ2.Dyadic.StageGeneric
open GQ2.Dyadic.LSquare.SqCyclotomicStageTuple (sharpChiLevel sharpChiLevel_levelMk)

/-! ## §1 The depth-`s` sharp correction -/

section DeepCorrection

variable {n : ℕ} {W : StageWord n} {v : Fin n → ℤ_[2]ˣ}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {chi : ContinuousMonoidHom G ℤ_[2]ˣ}

/-- Reduction mod `2^j` detects differences up to `2^j`.  W52-BATCH: the hoist request recorded
here is discharged — the canonical form is `GQ2.toZModPow_eq_iff_two_pow_dvd`
(`GQ2/ZtwoPowering.lean`, beside the rest of the `toZModPow` level arithmetic, which is the
lowest committed file where it type-checks); this restatement is rewired onto it. -/
private theorem deep_toZModPow_eq_iff_dvd {j : ℕ} {x y : ℤ_[2]} :
    PadicInt.toZModPow j x = PadicInt.toZModPow j y ↔ (2 : ℤ_[2]) ^ j ∣ x - y :=
  GQ2.toZModPow_eq_iff_two_pow_dvd

/-- **Precision is monotone**: a congruence modulo `2^j` survives every coarser modulus.
This is the only arithmetic the correction layer needs. -/
theorem deep_units_congr_of_le {i j : ℕ} (hij : i ≤ j) {u w : ℤ_[2]ˣ}
    (h : Units.map (PadicInt.toZModPow j).toMonoidHom u =
      Units.map (PadicInt.toZModPow j).toMonoidHom w) :
    Units.map (PadicInt.toZModPow i).toMonoidHom u =
      Units.map (PadicInt.toZModPow i).toMonoidHom w := by
  have h' : PadicInt.toZModPow j (u : ℤ_[2]) = PadicInt.toZModPow j (w : ℤ_[2]) := by
    simpa using congrArg Units.val h
  refine Units.ext ?_
  show PadicInt.toZModPow i (u : ℤ_[2]) = PadicInt.toZModPow i (w : ℤ_[2])
  rw [deep_toZModPow_eq_iff_dvd] at h' ⊢
  exact (pow_dvd_pow 2 hij).trans h'

/-- **The depth-`s` sharp correction.**  The `Tuple.SharpAdmissibleCorrection` clone whose
rows are correct modulo `2^(k+1+s)` instead of `2^(k+2)`.  Rows are stated on a
representative, so the structure carries no well-definedness side condition; at `s = 1` it
converts both ways against the committed sharp correction (§3). -/
structure DeepSharpAdmissibleCorrection (s : ℕ) {k : ℕ} (T : Tuple W v G chi k) where
  /-- The coordinatewise correction at level `k+1`. -/
  correction : Fin n → levelQuot G (k + 1)
  /-- The correction has depth `k-1`. -/
  depth : ∀ i, correction i ∈ lambdaImage G (k - 1) (k + 1)
  /-- Every modified row has a representative whose character value matches the table value
  modulo `2^(k+1+s)`. -/
  rows : ∀ i, ∃ g : G,
    stageModified (fun i ↦ canonLift G k (T.generators i)) correction i =
        levelMk G (k + 1) g ∧
      Units.map (PadicInt.toZModPow (k + 1 + s)).toMonoidHom (chi g) =
        Units.map (PadicInt.toZModPow (k + 1 + s)).toMonoidHom (v i)

namespace DeepSharpAdmissibleCorrection

variable {s k : ℕ} {T : Tuple W v G chi k}

/-- Precision may be lowered: a depth-`s` correction is a depth-`s'` correction for `s' ≤ s`.
The correction datum is untouched. -/
def toDepthLe (Wc : DeepSharpAdmissibleCorrection s T) {s' : ℕ} (hs : s' ≤ s) :
    DeepSharpAdmissibleCorrection s' T where
  correction := Wc.correction
  depth := Wc.depth
  rows i := by
    obtain ⟨g, hmod, hcong⟩ := Wc.rows i
    exact ⟨g, hmod, deep_units_congr_of_le (by omega) hcong⟩

@[simp] theorem toDepthLe_correction (Wc : DeepSharpAdmissibleCorrection s T) {s' : ℕ}
    (hs : s' ≤ s) : (Wc.toDepthLe hs).correction = Wc.correction := rfl

/-- The shadow form of the rows, available once the depth-`s` shadow is well defined.  This is
the shape a fresh-digit calculation naturally produces when it works on the quotient. -/
theorem rows_shadow (Wc : DeepSharpAdmissibleCorrection s T)
    (Hdef : (twoCentralSeries G (k + 1)).map chi.toMonoidHom ≤
      (Units.map (PadicInt.toZModPow (k + 1 + s)).toMonoidHom).ker) (i : Fin n) :
    evenSharpDeepChiLevel chi (k + 1) s Hdef
        (stageModified (fun i ↦ canonLift G k (T.generators i)) Wc.correction i) =
      Units.map (PadicInt.toZModPow (k + 1 + s)).toMonoidHom (v i) := by
  obtain ⟨g, hmod, hcong⟩ := Wc.rows i
  rw [hmod, evenSharpDeepChiLevel_levelMk]
  exact hcong

/-- Conversely, the shadow form gives the representative form: pick any representative. -/
def of_rows_shadow
    (Hdef : (twoCentralSeries G (k + 1)).map chi.toMonoidHom ≤
      (Units.map (PadicInt.toZModPow (k + 1 + s)).toMonoidHom).ker)
    (correction : Fin n → levelQuot G (k + 1))
    (depth : ∀ i, correction i ∈ lambdaImage G (k - 1) (k + 1))
    (rows : ∀ i, evenSharpDeepChiLevel chi (k + 1) s Hdef
        (stageModified (fun i ↦ canonLift G k (T.generators i)) correction i) =
      Units.map (PadicInt.toZModPow (k + 1 + s)).toMonoidHom (v i)) :
    DeepSharpAdmissibleCorrection s T where
  correction := correction
  depth := depth
  rows i := by
    obtain ⟨g, hg⟩ := levelMk_surjective G (k + 1)
      (stageModified (fun i ↦ canonLift G k (T.generators i)) correction i)
    refine ⟨g, hg.symm, ?_⟩
    have := rows i
    rw [hg.symm, evenSharpDeepChiLevel_levelMk] at this
    exact this

/-! ### §2 Conversion to the committed correction interface -/

/-- Forgetting every fresh digit: a depth-`s` correction is a committed truncated correction.
The `Tuple.SharpAdmissibleCorrection.toTruncated` clone, valid at every `s`. -/
def toTruncated (Wc : DeepSharpAdmissibleCorrection s T) :
    Tuple.TruncatedAdmissibleCorrection T where
  correction := Wc.correction
  depth := Wc.depth
  rows i := by
    obtain ⟨g, hmod, hcong⟩ := Wc.rows i
    rw [hmod, chiLevel_levelMk]
    exact deep_units_congr_of_le (by omega) hcong

/-- **The seam.**  Depth-`s` rows plus the depth-`s` supply give exact fibres: the
`Tuple.SharpAdmissibleCorrection.toAdmissible` clone, with
`EvenRowDeepFibreLiftSupply s` in place of the committed `RowExactLevelFibreLiftSupply`
(which §5 of `StageAbstractionEvenRowSupply.lean` refutes in even degree). -/
def toAdmissible (Wc : DeepSharpAdmissibleCorrection s T)
    (Hlift : EvenRowDeepFibreLiftSupply s v G chi) (hk : 1 ≤ k) :
    Tuple.AdmissibleCorrection T where
  correction := Wc.correction
  depth := Wc.depth
  rows i := by
    obtain ⟨g, hmod, hcong⟩ := Wc.rows i
    obtain ⟨x, hxchi, hx⟩ := Hlift.lift (k + 1) (by omega) i g hcong
    exact ⟨x, hxchi, by rw [hmod, hx]⟩

@[simp] theorem toTruncated_correction (Wc : DeepSharpAdmissibleCorrection s T) :
    Wc.toTruncated.correction = Wc.correction := rfl

@[simp] theorem toAdmissible_correction (Wc : DeepSharpAdmissibleCorrection s T)
    (Hlift : EvenRowDeepFibreLiftSupply s v G chi) (hk : 1 ≤ k) :
    (Wc.toAdmissible Hlift hk).correction = Wc.correction := rfl

/-! ### §3 The `s = 0` and `s = 1` regressions against the committed structures -/

/-- `s = 1` is the committed sharp correction: forward. -/
def ofSharp {hk : 1 ≤ k} (Wc : Tuple.SharpAdmissibleCorrection T hk) :
    DeepSharpAdmissibleCorrection 1 T where
  correction := Wc.correction
  depth := Wc.depth
  rows i := by
    obtain ⟨g, hg⟩ := levelMk_surjective G (k + 1)
      (stageModified (fun i ↦ canonLift G k (T.generators i)) Wc.correction i)
    refine ⟨g, hg.symm, ?_⟩
    have h := Wc.rows i
    rw [← hg, sharpChiLevel_levelMk] at h
    exact h

/-- `s = 1` is the committed sharp correction: back. -/
def toSharp (Wc : DeepSharpAdmissibleCorrection 1 T) (hk : 1 ≤ k) :
    Tuple.SharpAdmissibleCorrection T hk where
  correction := Wc.correction
  depth := Wc.depth
  rows i := by
    obtain ⟨g, hmod, hcong⟩ := Wc.rows i
    rw [hmod, sharpChiLevel_levelMk]
    exact hcong

/-- `s = 0` is the committed truncated correction: forward (`toTruncated` is the way back). -/
def ofTruncated (Wc : Tuple.TruncatedAdmissibleCorrection T) :
    DeepSharpAdmissibleCorrection 0 T where
  correction := Wc.correction
  depth := Wc.depth
  rows i := by
    obtain ⟨g, hg⟩ := levelMk_surjective G (k + 1)
      (stageModified (fun i ↦ canonLift G k (T.generators i)) Wc.correction i)
    refine ⟨g, hg.symm, ?_⟩
    have h := Wc.rows i
    rw [← hg, chiLevel_levelMk] at h
    exact h

@[simp] theorem ofSharp_correction {hk : 1 ≤ k} (Wc : Tuple.SharpAdmissibleCorrection T hk) :
    (ofSharp Wc).correction = Wc.correction := rfl

@[simp] theorem toSharp_correction (Wc : DeepSharpAdmissibleCorrection 1 T) (hk : 1 ≤ k) :
    (Wc.toSharp hk).correction = Wc.correction := rfl

@[simp] theorem ofTruncated_correction (Wc : Tuple.TruncatedAdmissibleCorrection T) :
    (ofTruncated Wc).correction = Wc.correction := rfl

/-- Round trip at `s = 1`: the committed sharp correction survives the deep detour
unchanged. -/
theorem ofSharp_toSharp_correction {hk : 1 ≤ k}
    (Wc : Tuple.SharpAdmissibleCorrection T hk) :
    ((ofSharp Wc).toSharp hk).correction = Wc.correction := rfl

/-- Round trip at `s = 0`: likewise for the committed truncated correction. -/
theorem ofTruncated_toTruncated_correction (Wc : Tuple.TruncatedAdmissibleCorrection T) :
    (ofTruncated Wc).toTruncated.correction = Wc.correction := rfl

/-- The committed `toTruncated` and the deep one agree at `s = 1`: reading the committed
sharp correction through the deep layer loses nothing. -/
theorem ofSharp_toTruncated_correction {hk : 1 ≤ k}
    (Wc : Tuple.SharpAdmissibleCorrection T hk) :
    (ofSharp Wc).toTruncated.correction = (Wc.toTruncated).correction := rfl

end DeepSharpAdmissibleCorrection

/-! ## §4 The defect-reachability chain

The output is the **committed** `Tuple.DefectReachable`, so the stage induction
(`Tuple.stage_nonempty_all_levels`, `openTuple_nonempty_of_base_and_corrections`) consumes
the even lane's corrections with no change at all. -/

section DefectChain

variable {s k : ℕ} {T : Tuple W v G chi k}

/-- The depth-`s` fresh-digit station: the even lane's `SL1`/`SL2` output must be
strictifiable to `s` fresh digits, not one.  This is the single station EV-3f has to
strengthen relative to the L template. -/
def DeepFreshDigitStrictificationSupply (s : ℕ) {k : ℕ} (T : Tuple W v G chi k) : Prop :=
  ∀ Wc : Tuple.TruncatedAdmissibleCorrection T,
    ∃ Wdeep : DeepSharpAdmissibleCorrection s T,
      stageShift W (fun i ↦ canonLift G k (T.generators i)) Wdeep.correction =
        stageShift W (fun i ↦ canonLift G k (T.generators i)) Wc.correction

/-- **The money lemma.**  Finite-precision reachability plus the depth-`s` fresh digits plus
the depth-`s` supply give the committed `DefectReachable`.  Clone of
`Tuple.TruncatedDefectReachable.toDefectReachable` with the seam replaced. -/
theorem deepTruncatedDefectReachable_toDefectReachable
    (H : Tuple.TruncatedDefectReachable T) (hk : 1 ≤ k)
    (Hfresh : DeepFreshDigitStrictificationSupply s T)
    (Hlift : EvenRowDeepFibreLiftSupply s v G chi) :
    Tuple.DefectReachable T := by
  obtain ⟨Wc, hW⟩ := H
  obtain ⟨Wdeep, hdeep⟩ := Hfresh Wc
  exact ⟨Wdeep.toAdmissible Hlift hk, hdeep.trans hW⟩

/-- Direct form: a depth-`s` correction that already kills the defect is enough. -/
theorem deep_defectReachable_of_kills
    (Hlift : EvenRowDeepFibreLiftSupply s v G chi) (hk : 1 ≤ k)
    (Wc : DeepSharpAdmissibleCorrection s T)
    (hkill : stageShift W (fun i ↦ canonLift G k (T.generators i)) Wc.correction =
      (stageDefect W G k T.generators)⁻¹) :
    Tuple.DefectReachable T :=
  ⟨Wc.toAdmissible Hlift hk, hkill⟩

/-- Regression: at `s = 1` the deep fresh-digit station is the committed one, so the deep
chain specialises to the committed chain. -/
theorem deepFresh_of_freshDigitStrictification (hk : 1 ≤ k)
    (Hfresh : Tuple.FreshDigitStrictificationSupply T hk) :
    DeepFreshDigitStrictificationSupply 1 T := by
  intro Wc
  obtain ⟨Wsharp, hsharp⟩ := Hfresh Wc
  exact ⟨DeepSharpAdmissibleCorrection.ofSharp Wsharp, hsharp⟩

end DefectChain

end DeepCorrection

/-! ## §5 Sufficiency of the depth `s = α - 1`

`StageAbstractionEvenRowSupply.lean` proved `s = α - 1` is *necessary* (no smaller depth
works) and *attainable* (`evenSharp_map_le_deep`).  Here is the other half: `s = α - 1` is
*enough*, reduced through `evenRow_deepSupply_of_powRoots` to a single input.

The 2-adic content is `evenDeep_exists_pow_root`: for `s ≥ 2`, every unit that is `1` modulo
`2^(s+1+t)` is a `2^t`-th power of a unit that is `1` modulo `2^(s+1)`.  That is
`DyadicSquares.exists_deep_unit_sq` iterated `t` times, and it is proved here outright.
With `s = α - 1` the root lands in `1 + 2^αℤ₂` exactly, which is why the depth matches.

The other input is a statement about the character, not about `ℤ₂`: the root must itself be
a character value, i.e. `1 + 2^αℤ₂ ≤ im chi`.  It is carried here as a named hypothesis
(`evenRow_deepSupply_of_deepUnits`) and then **discharged on the `M` branch** in §6, so the
`M` seam is unconditional.
-/

section Sufficiency

variable {n : ℕ} {v : Fin n → ℤ_[2]ˣ}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {chi : ContinuousMonoidHom G ℤ_[2]ˣ}

/-- **Iterated deep square roots.**  For `s ≥ 2`, a unit which is `1` modulo `2^(s+1+t)` is a
`2^t`-th power of a unit which is `1` modulo `2^(s+1)`.  Each step is
`DyadicSquares.exists_deep_unit_sq`, which trades one digit of precision for one square
root; the hypothesis `2 ≤ s` is what keeps every intermediate level in that lemma's range. -/
theorem evenDeep_exists_pow_root {s : ℕ} (hs : 2 ≤ s) (t : ℕ) {y : ℤ_[2]ˣ}
    (hy : PadicInt.toZModPow (s + 1 + t) (y : ℤ_[2]) = 1) :
    ∃ z : ℤ_[2]ˣ, y = z ^ 2 ^ t ∧ PadicInt.toZModPow (s + 1) (z : ℤ_[2]) = 1 := by
  induction t generalizing y with
  | zero => exact ⟨y, by rw [pow_zero, pow_one], hy⟩
  | succ t ih =>
    obtain ⟨w, hyw, hw⟩ := GQ2.DyadicSquares.exists_deep_unit_sq (n := s + t) (by omega)
      (show PadicInt.toZModPow (s + t + 2) (y : ℤ_[2]) = 1 by
        rw [show s + t + 2 = s + 1 + (t + 1) by omega]; exact hy)
    obtain ⟨z, hwz, hz⟩ := ih (show PadicInt.toZModPow (s + 1 + t) (w : ℤ_[2]) = 1 by
      rw [show s + 1 + t = s + t + 1 by omega]; exact hw)
    refine ⟨z, ?_, hz⟩
    rw [hyw, hwz, ← pow_mul, ← pow_succ]

/-- **The sufficiency chain.**  If every unit that is `1` modulo `2^α` is a character value,
then the depth-`(α - 1)` supply holds for every table with values in the image.  §6 discharges
the hypothesis on the `M` branch.  It is *not* available on the `N` branch: `imChiN α` is
procyclic on `nUnit α ≡ -1 mod 2^α`, so (this is an observation, not proved here) its
elements congruent to `1` mod `4` are the even powers and start at level `α + 1`, one deeper
than the hypothesis asks.  The `N` branch therefore needs the roots taken up to sign, i.e.
the exponent-valuation form of procyclic surjectivity rather than the congruence form used
here; that is the one piece this file leaves open.  This is the
positive counterpart of the §5 refutation of `StageAbstractionEvenRowSupply.lean`: at the
corrected depth the seam works, and it works for the same reason the odd-degree seam does. -/
theorem evenRow_deepSupply_of_deepUnits {α : ℕ} (hα : 3 ≤ α)
    (hsub : ∀ z : ℤ_[2]ˣ, PadicInt.toZModPow α (z : ℤ_[2]) = 1 → z ∈ Set.range chi)
    (hv : ∀ i, v i ∈ Set.range chi) :
    EvenRowDeepFibreLiftSupply (α - 1) v G chi := by
  refine evenRow_deepSupply_of_powRoots (fun m hm y hyker ↦ ?_) hv
  have hy : PadicInt.toZModPow (α - 1 + 1 + (m - 1)) (y : ℤ_[2]) = 1 := by
    have h1 : (2 : ℤ_[2]) ^ (m + (α - 1)) ∣ (y : ℤ_[2]) - 1 := evenSharp_mem_ker_iff.mp hyker
    rw [show α - 1 + 1 + (m - 1) = m + (α - 1) by omega]
    have := evenSharp_mem_ker_iff (j := m + (α - 1)) (u := y)
    exact (by simpa using congrArg Units.val (MonoidHom.mem_ker.mp (this.mpr h1)))
  obtain ⟨z, hyz, hz⟩ := evenDeep_exists_pow_root (s := α - 1) (by omega) (m - 1) hy
  obtain ⟨w, hw⟩ := hsub z (by rw [show α = α - 1 + 1 by omega]; exact hz)
  exact ⟨w, by rw [hw, ← hyz]⟩

end Sufficiency

/-! ## §6 Discharging the image hypothesis on the `M` branch

The hypothesis `1 + 2^αℤ₂ ≤ im chi` of §5 is not owed after all on the `M` branch.  The
committed `GQ2.exists_zpowZtwo_eq_of_exact_level` (`GQ2/Dyadic/SqCore/PivotLemma.lean:153`)
is exactly the required procyclic surjectivity, but only at exact level `2`; §6.1 ports it to
exact level `s ≥ 2`, which is mechanical — the only level-specific input is the telescoping
lemma, whose general form `mExists_unit_pow_two_pow_sub_one` is committed.  §6.2 adds the
missing bridge from `zpowZtwo` to `topologicalClosure`, and §6.3 concludes
`1 + 2^αℤ₂ ≤ imChiM α`, since `mUnit α` has exact level `α` (`mUnit_sub_one`).
-/

section ImageIdentification

open GQ2.Dyadic.MarkedCore (mUnit imChiM mUnit_sub_one mExists_unit_pow_two_pow_sub_one)

/-! ### §6.1 The pivot lemma at exact level `s` -/

/-- **The approximation half at exact level `s`.**  Port of `GQ2.exists_nat_pow_sub_dvd` from
`4` to `2^s`: if `η - 1 = 2^s·a` with `a` a unit, every `ξ ≡ 1 mod 2^s` is matched by a
natural power of `η` modulo `2^(s+k)`.  The digit step is
`mExists_unit_pow_two_pow_sub_one`.  W52-BATCH: the canonical general form now lives beside
the level-two original as `GQ2.exists_nat_pow_sub_dvd_of_level`
(`GQ2/Dyadic/SqCore/PivotLemma.lean`); this declaration is proof-rewired onto it, statement
unchanged. -/
theorem pivot_exists_nat_pow_sub_dvd (η a : ℤ_[2]ˣ) (s : ℕ) (hs : 2 ≤ s)
    (hη : ((η : ℤ_[2])) - 1 = 2 ^ s * (a : ℤ_[2]))
    {ξ : ℤ_[2]} (hξ : (2 : ℤ_[2]) ^ s ∣ ξ - 1) (k : ℕ) :
    ∃ n : ℕ, (2 : ℤ_[2]) ^ (s + k) ∣ ((η ^ n : ℤ_[2]ˣ) : ℤ_[2]) - ξ :=
  GQ2.exists_nat_pow_sub_dvd_of_level η a s hs hη hξ k

/-- **Procyclic surjectivity at exact level `s`.**  Port of
`GQ2.exists_zpowZtwo_eq_of_exact_level`: an element of exact level `s ≥ 2` hits every
`ξ ≡ 1 mod 2^s` at some `2`-adic exponent.  The Cantor-intersection argument is
level-agnostic; only the approximation input changed.  W52-BATCH: the canonical general form
now lives beside the level-two original as `GQ2.exists_zpowZtwo_eq_of_level`
(`GQ2/Dyadic/SqCore/PivotLemma.lean`); this declaration is proof-rewired onto it, statement
unchanged. -/
theorem pivot_exists_zpowZtwo_eq (η a : ℤ_[2]ˣ) (s : ℕ) (hs : 2 ≤ s)
    (hη : ((η : ℤ_[2])) - 1 = 2 ^ s * (a : ℤ_[2]))
    {ξ : ℤ_[2]ˣ} (hξ : (2 : ℤ_[2]) ^ s ∣ ((ξ : ℤ_[2])) - 1) :
    ∃ c : ℤ_[2], zpowZtwo isProP_two_unitsPadicInt η c = ξ :=
  GQ2.exists_zpowZtwo_eq_of_level η a s hs hη hξ

/-! ### §6.2 From `zpowZtwo` to the topological closure -/

/-- **The missing bridge.**  A `2`-adic power of `η` lies in the closed subgroup generated by
`η`: the exponent map is continuous and `ℕ` is dense in `ℤ₂`, so every `2`-adic power is a
limit of honest integer powers.  W52-BATCH: the canonical form is stated for an arbitrary
pro-2 group as `GQ2.zpowZtwo_mem_topologicalClosure` (`GQ2/ZtwoPowering.lean`, beside the
`zpowZtwo` calculus it uses); this declaration is its `ℤ₂ˣ` specialization, proof-rewired onto
it, statement unchanged. -/
theorem mem_topologicalClosure_of_zpowZtwo (η : ℤ_[2]ˣ) (c : ℤ_[2]) :
    zpowZtwo isProP_two_unitsPadicInt η c ∈
      (Subgroup.closure ({η} : Set ℤ_[2]ˣ)).topologicalClosure :=
  GQ2.zpowZtwo_mem_topologicalClosure isProP_two_unitsPadicInt η c

/-! ### §6.3 The `M`-branch image contains the principal units at level `α` -/

/-- **The image identification, `M` branch.**  Every unit `≡ 1 mod 2^α` is a character value
whenever the character has the `M` image: `mUnit α` has exact level `α`, so it topologically
generates `1 + 2^αℤ₂`, which is therefore inside `imChiM α`.  This discharges the named
hypothesis of `evenRow_deepSupply_of_deepUnits`. -/
theorem principalUnits_le_imChiM {α : ℕ} (hα : 2 ≤ α) {ξ : ℤ_[2]ˣ}
    (hξ : (2 : ℤ_[2]) ^ α ∣ ((ξ : ℤ_[2])) - 1) : ξ ∈ imChiM α := by
  obtain ⟨c, hc⟩ := pivot_exists_zpowZtwo_eq (mUnit α) (mUnit α) α hα
    (mUnit_sub_one (by omega)) hξ
  have hmem := mem_topologicalClosure_of_zpowZtwo (mUnit α) c
  rw [hc] at hmem
  exact Subgroup.topologicalClosure_mono
    (Subgroup.closure_mono (by simp : ({mUnit α} : Set ℤ_[2]ˣ) ⊆ {-1, mUnit α})) hmem

/-! ### §6.4 The discharge, and the `α = 2` verdict -/

section Branch

variable {n : ℕ} {v : Fin n → ℤ_[2]ˣ}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {chi : ContinuousMonoidHom G ℤ_[2]ˣ}

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Every unit `≡ 1 mod 2^α` is a character value on the `M` branch. -/
theorem evenRow_deepUnits_mem_range_of_imChiM {α : ℕ} (hα : 2 ≤ α)
    (hrange : MonoidHom.range chi.toMonoidHom = imChiM α) (z : ℤ_[2]ˣ)
    (hz : PadicInt.toZModPow α (z : ℤ_[2]) = 1) : z ∈ Set.range chi := by
  rw [← map_one (PadicInt.toZModPow (p := 2) α), deep_toZModPow_eq_iff_dvd] at hz
  exact evenRow_mem_range_of_mem_of_range_eq hrange (principalUnits_le_imChiM hα hz)

omit [CompactSpace G] in
/-- **Sufficiency, discharged on the `M` branch.**  For `α ≥ 3` and a character with the `M`
image, the depth-`(α - 1)` supply *holds* — no hypothesis remains.  Together with
`evenSharp_not_imageRelLe_imChiM`, which rules out every smaller depth, this pins the even
`M` seam exactly at `s = α - 1`. -/
theorem evenRow_deepSupply_imChiM {α : ℕ} (hα : 3 ≤ α)
    (hrange : MonoidHom.range chi.toMonoidHom = imChiM α)
    (hv : ∀ i, v i ∈ Set.range chi) :
    EvenRowDeepFibreLiftSupply (α - 1) v G chi :=
  evenRow_deepSupply_of_deepUnits hα
    (evenRow_deepUnits_mem_range_of_imChiM (by omega) hrange) hv

/-- Every `2`-adic unit is `≡ ±1 mod 4`: `u - 1 = 2t`, and `t` is either even (then
`4 ∣ u - 1`) or a unit (then `2 ∣ t - 1`, hence `2 ∣ t + 1` and `4 ∣ u + 1`). -/
theorem evenSharp_pmOne_two (u : ℤ_[2]ˣ) : EvenSharpPmOne 2 u := by
  obtain ⟨t, ht⟩ := GQ2.two_dvd_val_sub_one u
  by_cases h2 : (2 : ℤ_[2]) ∣ t
  · obtain ⟨e, he⟩ := h2
    exact Or.inl ⟨e, by rw [ht, he]; ring⟩
  · obtain ⟨e, he⟩ := GQ2.two_dvd_sub_one_of_isUnit (GQ2.isUnit_of_not_two_dvd h2)
    refine Or.inr ⟨e + 1, ?_⟩
    have hu : ((u : ℤ_[2]) + 1) = ((u : ℤ_[2]) - 1) + 2 := by ring
    rw [hu, ht]
    linear_combination 2 * he

/-- **The `M` image is everything at `α = 2`.**  `mUnit 2` has exact level `2`, so it
generates `1 + 4ℤ₂`, and `-1 ∈ imChiM 2` supplies the other coset: every unit is `±` a unit
`≡ 1 mod 4`. -/
theorem imChiM_two_eq_top : imChiM 2 = ⊤ := by
  refine Subgroup.eq_top_iff' _ |>.mpr fun u ↦ ?_
  rcases evenSharp_pmOne_two u with h | h
  · exact principalUnits_le_imChiM (le_refl 2) h
  · have hneg : (2 : ℤ_[2]) ^ 2 ∣ ((-u : ℤ_[2]ˣ) : ℤ_[2]) - 1 := by
      obtain ⟨e, he⟩ := h
      refine ⟨-e, ?_⟩
      rw [Units.val_neg]
      linear_combination -he
    have h1 : (-u : ℤ_[2]ˣ) ∈ imChiM 2 := principalUnits_le_imChiM (le_refl 2) hneg
    have h2 : ((-1 : ℤ_[2]ˣ) * (-u : ℤ_[2]ˣ)) ∈ imChiM 2 :=
      mul_mem (GQ2.Dyadic.MarkedCore.neg_one_mem_imChiM 2) h1
    simpa using h2

/-- **The `α = 2` verdict on the `M` branch: the committed seam holds outright.**  At `α = 2`
the `M` image is the whole unit group, so the character is surjective there and the committed
`RowExactLevelFibreLiftSupply` — the very statement refuted for `α ≥ 3` — is true, for every
row table, with no membership hypothesis at all.  The `α = 2` escape is therefore real, and
`α ≥ 3` is exactly the regime that needs the deep seam. -/
theorem evenRow_rowSupply_imChiM_two
    (hrange : MonoidHom.range chi.toMonoidHom = imChiM 2) (v : Fin n → ℤ_[2]ˣ) :
    RowExactLevelFibreLiftSupply v G chi :=
  evenRow_rowSupply_of_surjective v
    (MonoidHom.range_eq_top.mp (by rw [hrange, imChiM_two_eq_top]))

end Branch

end ImageIdentification

/-! ## §7 The `N` branch, and the uniform depth verdict

The `N` image is procyclic on `nUnit α ≡ -1 mod 2^α`, which has no exact level in the sense
`η - 1 = 2^L·(unit)`, so §5's congruence-form roots are unavailable there: the roots wanted on
the `N` branch are taken up to sign.  Tracking that sign through a valuation bookkeeping on
`2`-adic exponents turns out to be avoidable.  Apply the ported pivot lemma not to the
generator but to the **power** `η^(2^t)`, whose exact level the committed telescoping lemma
computes; procyclic surjectivity at that level then produces the `2^t`-th root together with
its base in one step, with no valuation argument at all.

Two consequences.  The `N` branch lands at the *same* depth `s = α - 1` as `M`, and the
`α ≥ 3` restriction of §6 was an artifact of the earlier route: `s = α - 1` suffices on both
branches for every `α ≥ 2`.  At `α = 2` that depth *is* the committed seam, so the committed
`RowExactLevelFibreLiftSupply` is true at `α = 2` on both branches — on `N` without the
character being surjective.  Sufficiency is what §7 proves; the matching necessity is §8.
-/

section NBranch

variable {n : ℕ} {v : Fin n → ℤ_[2]ˣ}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {chi : ContinuousMonoidHom G ℤ_[2]ˣ}

open GQ2.Dyadic.MarkedCore (nUnit imChiN nUnit_sq_sub_one mUnit imChiM mUnit_sub_one)

/-- **Roots from the pivot, one level up.**  If `η` has exact level `L ≥ 2` then every
`ξ ≡ 1 mod 2^(L+t)` is a `2^t`-th power of an element of the procyclic group generated by
`η`: the element `η^(2^t)` has exact level `L + t` by telescoping, so the pivot lemma hits
`ξ` with it, and `(η^(2^t))^c = (η^c)^(2^t)`.  W52-BATCH: the canonical form now lives beside
the pivot lemma as `GQ2.exists_zpowZtwo_pow_eq_of_level`
(`GQ2/Dyadic/SqCore/PivotLemma.lean`); this declaration is proof-rewired onto it, statement
unchanged. -/
theorem pivot_pow_surjective (η b : ℤ_[2]ˣ) (L : ℕ) (hL : 2 ≤ L)
    (hη : ((η : ℤ_[2])) - 1 = 2 ^ L * (b : ℤ_[2])) (t : ℕ) {ξ : ℤ_[2]ˣ}
    (hξ : (2 : ℤ_[2]) ^ (L + t) ∣ ((ξ : ℤ_[2])) - 1) :
    ∃ c : ℤ_[2], (zpowZtwo isProP_two_unitsPadicInt η c) ^ 2 ^ t = ξ :=
  GQ2.exists_zpowZtwo_pow_eq_of_level η b L hL hη t hξ

/-- The `N` generator squared has exact level `α + 1`, so `nUnit α ^ 2^(m-1)` has exact level
`α + m - 1`, and every `ξ ≡ 1 mod 2^(m+α-1)` is a `2^(m-1)`-th power inside `imChiN α`.  The
factor `2` supplied by squaring is exactly what makes the `N` exponent come out at `2^(m-1)`
rather than `2^(m-2)`: that is the sign, accounted for. -/
theorem evenRow_pow_root_imChiN {α m : ℕ} (hα : 2 ≤ α) (hm : 2 ≤ m) {ξ : ℤ_[2]ˣ}
    (hξ : (2 : ℤ_[2]) ^ (m + (α - 1)) ∣ ((ξ : ℤ_[2])) - 1) :
    ∃ z : ℤ_[2]ˣ, z ∈ imChiN α ∧ z ^ 2 ^ (m - 1) = ξ := by
  obtain ⟨b, hb⟩ := nUnit_sq_sub_one (α := α) hα
  obtain ⟨c, hc⟩ := pivot_pow_surjective (nUnit α ^ 2) b (α + 1) (by omega) hb (m - 2)
    (by rw [show α + 1 + (m - 2) = m + (α - 1) by omega]; exact hξ)
  refine ⟨zpowZtwo isProP_two_unitsPadicInt (nUnit α) c,
    mem_topologicalClosure_of_zpowZtwo (nUnit α) c, ?_⟩
  rw [← hc, ← zpowZtwo_natCast isProP_two_unitsPadicInt (nUnit α) 2,
    zpowZtwo_zpowZtwo,
    ← zpowZtwo_natCast isProP_two_unitsPadicInt _ (2 ^ (m - 2)),
    ← zpowZtwo_natCast isProP_two_unitsPadicInt _ (2 ^ (m - 1)),
    zpowZtwo_zpowZtwo, zpowZtwo_zpowZtwo]
  congr 1
  rw [show m - 1 = (m - 2) + 1 by omega]
  push_cast
  ring

/-- **Sufficiency on the `N` branch**, at the same depth `s = α - 1` as the `M` branch, and
for every `α ≥ 2`. -/
theorem evenRow_deepSupply_imChiN {α : ℕ} (hα : 2 ≤ α)
    (hrange : MonoidHom.range chi.toMonoidHom = imChiN α)
    (hv : ∀ i, v i ∈ Set.range chi) :
    EvenRowDeepFibreLiftSupply (α - 1) v G chi := by
  refine evenRow_deepSupply_of_powRoots (fun m hm y hyker ↦ ?_) hv
  obtain ⟨z, hzmem, hzy⟩ := evenRow_pow_root_imChiN hα hm (evenSharp_mem_ker_iff.mp hyker)
  obtain ⟨w, hw⟩ := evenRow_mem_range_of_mem_of_range_eq hrange hzmem
  exact ⟨w, by rw [hw, hzy]⟩

/-- The `M` analogue by the same route: `mUnit α` has exact level `α`, so `mUnit α ^ 2^(m-1)`
has exact level `α + m - 1`. -/
theorem evenRow_pow_root_imChiM {α m : ℕ} (hα : 2 ≤ α) (hm : 2 ≤ m) {ξ : ℤ_[2]ˣ}
    (hξ : (2 : ℤ_[2]) ^ (m + (α - 1)) ∣ ((ξ : ℤ_[2])) - 1) :
    ∃ z : ℤ_[2]ˣ, z ∈ imChiM α ∧ z ^ 2 ^ (m - 1) = ξ := by
  obtain ⟨c, hc⟩ := pivot_pow_surjective (mUnit α) (mUnit α) α hα
    (mUnit_sub_one (by omega)) (m - 1)
    (by rw [show α + (m - 1) = m + (α - 1) by omega]; exact hξ)
  refine ⟨zpowZtwo isProP_two_unitsPadicInt (mUnit α) c, ?_, hc⟩
  exact Subgroup.topologicalClosure_mono
    (Subgroup.closure_mono (by simp : ({mUnit α} : Set ℤ_[2]ˣ) ⊆ {-1, mUnit α}))
    (mem_topologicalClosure_of_zpowZtwo (mUnit α) c)

/-- **Sufficiency on the `M` branch for every `α ≥ 2`**, strengthening
`evenRow_deepSupply_imChiM`, whose `α ≥ 3` came from the iterated-square-root route. -/
theorem evenRow_deepSupply_imChiM_of_two_le {α : ℕ} (hα : 2 ≤ α)
    (hrange : MonoidHom.range chi.toMonoidHom = imChiM α)
    (hv : ∀ i, v i ∈ Set.range chi) :
    EvenRowDeepFibreLiftSupply (α - 1) v G chi := by
  refine evenRow_deepSupply_of_powRoots (fun m hm y hyker ↦ ?_) hv
  obtain ⟨z, hzmem, hzy⟩ := evenRow_pow_root_imChiM hα hm (evenSharp_mem_ker_iff.mp hyker)
  obtain ⟨w, hw⟩ := evenRow_mem_range_of_mem_of_range_eq hrange hzmem
  exact ⟨w, by rw [hw, hzy]⟩

/-- **The `α = 2` verdict on the `N` branch: the committed seam holds.**  At `α = 2` the
depth is `s = 1`, which is the committed `RowExactLevelFibreLiftSupply`, so the statement
refuted for `α ≥ 3` is true at `α = 2` on the `N` branch too.  Unlike the `M` case this is
*not* because the character is surjective — `-1 ∉ imChiN 2` by `neg_one_notMem_imChiN` — so
this is a non-surjective character satisfying the committed seam, which is exactly what the
image-relative formulation of §1 of `StageAbstractionEvenRowSupply.lean` was built to
express. -/
theorem evenRow_rowSupply_imChiN_two
    (hrange : MonoidHom.range chi.toMonoidHom = imChiN 2)
    (hv : ∀ i, v i ∈ Set.range chi) :
    RowExactLevelFibreLiftSupply v G chi :=
  evenRow_rowSupply_of_deepSupply_one (evenRow_deepSupply_imChiN (le_refl 2) hrange hv)

end NBranch

/-! ## §8 Necessity: the depth `s = α - 1` has no slack

§7 proves `s = α - 1` **suffices**, on both branches and for every `α ≥ 2`.  The header note
recorded the matching necessity as unformalised: the witnesses of
`evenSharp_not_imageRelLe_imChiM` have exact depth `m + α - 2`, so by the same count they
defeat every `s ≤ α - 2`, and not merely the committed `s = 1` that §5 of
`StageAbstractionEvenRowSupply.lean` refutes.  This section formalises that count on the `M`
branch, at the first level the seam is used at, `m = 2`.

Two pieces.

* §8.1 is the depth-`s` **converse** of `evenRow_deepSupply_of_imageRelDeep`: the clone of
  `evenRow_imageRel_le_of_rowSupply` at modulus `2^(m+s)` instead of `2^(m+1)`, with the same
  proof.  So the depth-`s` supply *forces* the depth-`s` filtration containment, and a single
  failing element kills it.
* §8.2 exhibits that element.  `mUnit α` is a character value on the `M` branch, it is
  `≡ 1 mod 2^(2+s)` as soon as `s + 2 ≤ α`, and yet `chi(λ₂(G))` is confined to
  `1 + 2^(α+1)ℤ₂` by `evenSharp_map_twoCentralSeries_le`, while `mUnit α - 1 = 2^α·(unit)` has
  depth exactly `α`.  One digit short, which is the whole content of the count.

Together with `evenRow_deepSupply_imChiM_of_two_le` this pins the even `M` seam **exactly** at
`s = α - 1`: it holds there, and `evenRow_not_deepSupply_sub_two_imChiM` says it already fails
at `α - 2`.  The slack is zero, so the `α - 1` the even lane carries is not a safety margin
that a later optimisation could shave. -/

section Necessity

variable {n : ℕ} {v : Fin n → ℤ_[2]ˣ}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {chi : ContinuousMonoidHom G ℤ_[2]ˣ}

open GQ2.Dyadic.MarkedCore (mUnit imChiM mUnit_sub_one)

/-- **§8.1 The depth-`s` supply forces the depth-`s` containment.**  Verbatim
`evenRow_imageRel_le_of_rowSupply` with `2^(m+1)` replaced by `2^(m+s)`: test the supply on a
preimage of `v i · d⁻¹`, whose depth-`s` shadow is that of `v i` exactly when `d` is trivial
modulo `2^(m+s)`, and the returned exact representative differs from it by `d`. -/
theorem evenRow_imageRelDeep_le_of_deepSupply {s : ℕ}
    (H : EvenRowDeepFibreLiftSupply s v G chi)
    (i : Fin n) (hvi : v i ∈ Set.range chi) (m : ℕ) (hm : 2 ≤ m) :
    MonoidHom.range chi.toMonoidHom ⊓
        (Units.map (PadicInt.toZModPow (m + s)).toMonoidHom).ker ≤
      (twoCentralSeries G m).map chi.toMonoidHom := by
  intro d hd
  obtain ⟨hdrange, hdker⟩ := Subgroup.mem_inf.mp hd
  obtain ⟨y, hy⟩ := hvi
  obtain ⟨c, hc⟩ := hdrange
  have hcd : chi c = d := hc
  have hchig : chi (y * c⁻¹) = v i * d⁻¹ := by
    rw [map_mul, map_inv, hy, hcd]
  obtain ⟨x, hxchi, hx⟩ := H.lift m hm i (y * c⁻¹) (by
    rw [hchig, map_mul, map_inv, MonoidHom.mem_ker.mp hdker, inv_one, mul_one])
  have hone : levelMk G m ((y * c⁻¹)⁻¹ * x) = 1 := by
    rw [map_mul, map_inv, ← hx, inv_mul_cancel]
  refine ⟨(y * c⁻¹)⁻¹ * x, (QuotientGroup.eq_one_iff _).mp hone, ?_⟩
  show chi ((y * c⁻¹)⁻¹ * x) = d
  rw [map_mul, map_inv, hchig, hxchi]
  group

/-- **§8.2 Every depth `s ≤ α - 2` fails on the `M` branch.**  The witness is the orientation
unit `mUnit α` itself, tested at level `m = 2`: it is a character value, it is `1` modulo
`2^(2+s)` because `2 + s ≤ α`, and `chi(λ₂(G)) ⊆ 1 + 2^(α+1)ℤ₂` while `mUnit α` sits at depth
exactly `α`.  The table is arbitrary subject only to one of its values being a character value
at all, which the constant row `1` always is. -/
theorem evenRow_not_deepSupply_of_le_sub_two_imChiM {α s : ℕ} (hα3 : 3 ≤ α) (hs : s + 2 ≤ α)
    (hrange : MonoidHom.range chi.toMonoidHom = imChiM α)
    (i : Fin n) (hvi : v i ∈ Set.range chi) :
    ¬ EvenRowDeepFibreLiftSupply s v G chi := by
  intro H
  have hbound : ∀ g : G, EvenSharpPmOne α (chi g) := by
    intro g
    have hg : chi g ∈ MonoidHom.range chi.toMonoidHom := ⟨g, rfl⟩
    rw [hrange] at hg
    exact evenSharp_pmOne_of_mem_imChiM (by omega) hg
  have hb : ((mUnit α : ℤ_[2]ˣ) : ℤ_[2]) - 1 = 2 ^ α * ((mUnit α : ℤ_[2]ˣ) : ℤ_[2]) :=
    mUnit_sub_one (by omega)
  have hmem : mUnit α ∈ (twoCentralSeries G 2).map chi.toMonoidHom := by
    refine evenRow_imageRelDeep_le_of_deepSupply H i hvi 2 (le_refl 2)
      (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
    · obtain ⟨y, hy⟩ := evenRow_mUnit_mem_range_of_imChiM hrange
      exact ⟨y, hy⟩
    · rw [evenSharp_mem_ker_iff, hb]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have hker := evenSharp_map_twoCentralSeries_le (by omega : 1 ≤ α) hbound 0 hmem
  rw [evenSharp_mem_ker_iff, hb, show α + 0 + 1 = α + 1 by omega] at hker
  obtain ⟨c, hc⟩ := hker
  have hval : ((mUnit α : ℤ_[2]ˣ) : ℤ_[2]) = 2 * c := by
    refine mul_left_cancel₀ (pow_ne_zero α (two_ne_zero (α := ℤ_[2]))) ?_
    rw [hc]
    ring
  exact GQ2.not_isUnit_two (isUnit_of_mul_isUnit_left (hval ▸ (mUnit α).isUnit))

/-- **The pin.**  `s = α - 2` is already too shallow: the depth-`(α-2)` supply is false on the
`M` branch for every `α ≥ 3`, while `evenRow_deepSupply_imChiM_of_two_le` gives the
depth-`(α-1)` supply outright.  Zero slack. -/
theorem evenRow_not_deepSupply_sub_two_imChiM {α : ℕ} (hα3 : 3 ≤ α)
    (hrange : MonoidHom.range chi.toMonoidHom = imChiM α)
    (i : Fin n) (hvi : v i ∈ Set.range chi) :
    ¬ EvenRowDeepFibreLiftSupply (α - 2) v G chi :=
  evenRow_not_deepSupply_of_le_sub_two_imChiM hα3 (by omega) hrange i hvi

end Necessity

end

end GQ2.Dyadic.EvenRowSupply

/-! ## Axiom pins -/

#print axioms GQ2.Dyadic.EvenRowSupply.deep_units_congr_of_le
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.toDepthLe
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.toDepthLe_correction
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.rows_shadow
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.of_rows_shadow
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.toTruncated
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.toTruncated_correction
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.toAdmissible
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.toAdmissible_correction
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.ofSharp
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.ofSharp_correction
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.toSharp
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.toSharp_correction
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.ofTruncated
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.ofTruncated_correction
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.ofSharp_toSharp_correction
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.ofTruncated_toTruncated_correction
#print axioms GQ2.Dyadic.EvenRowSupply.DeepSharpAdmissibleCorrection.ofSharp_toTruncated_correction
#print axioms GQ2.Dyadic.EvenRowSupply.DeepFreshDigitStrictificationSupply
#print axioms GQ2.Dyadic.EvenRowSupply.deepTruncatedDefectReachable_toDefectReachable
#print axioms GQ2.Dyadic.EvenRowSupply.deep_defectReachable_of_kills
#print axioms GQ2.Dyadic.EvenRowSupply.deepFresh_of_freshDigitStrictification
#print axioms GQ2.Dyadic.EvenRowSupply.evenDeep_exists_pow_root
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_deepSupply_of_deepUnits
#print axioms GQ2.Dyadic.EvenRowSupply.pivot_exists_nat_pow_sub_dvd
#print axioms GQ2.Dyadic.EvenRowSupply.pivot_exists_zpowZtwo_eq
#print axioms GQ2.Dyadic.EvenRowSupply.mem_topologicalClosure_of_zpowZtwo
#print axioms GQ2.Dyadic.EvenRowSupply.principalUnits_le_imChiM
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_deepUnits_mem_range_of_imChiM
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_deepSupply_imChiM
#print axioms GQ2.Dyadic.EvenRowSupply.evenSharp_pmOne_two
#print axioms GQ2.Dyadic.EvenRowSupply.imChiM_two_eq_top
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_rowSupply_imChiM_two
#print axioms GQ2.Dyadic.EvenRowSupply.pivot_pow_surjective
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_pow_root_imChiN
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_deepSupply_imChiN
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_pow_root_imChiM
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_deepSupply_imChiM_of_two_le
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_rowSupply_imChiN_two
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_imageRelDeep_le_of_deepSupply
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_not_deepSupply_of_le_sub_two_imChiM
#print axioms GQ2.Dyadic.EvenRowSupply.evenRow_not_deepSupply_sub_two_imChiM
