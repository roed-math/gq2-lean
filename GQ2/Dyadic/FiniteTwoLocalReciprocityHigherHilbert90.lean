/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, and OpenAI Codex
-/
module

public import GQ2.Dyadic.FiniteTwoLocalReciprocityHigherKummerExact
public import GQ2.DiscreteModule
public import GQ2.KummerKrullBridge
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

@[expose] public section

/-!
# Finite-factorization Hilbert 90 for higher Kummer theory

Mathlib proves multiplicative Hilbert 90 for a finite Galois extension.  This file packages the
precise descent datum needed to apply it to a cocycle on the absolute Galois group, then restricts
the resulting interface to the finite-valued `MuN n` cocycles used by higher Kummer theory.

There is deliberately no assertion of Hilbert 90 for arbitrary p-adically continuous maps into
`Qbar_2^x`: such maps need not have finite image.  Instead, compactness produces one open normal
subgroup that kills both a `MuN n`-valued cocycle and the coefficient action.  Krull's Galois
correspondence realizes that subgroup as a finite normal layer, where Mathlib's finite Galois
Hilbert 90 applies.
-/

namespace GQ2.Dyadic

open ContCoh
open scoped Classical

noncomputable section

local notation "ℚbar2" => AlgebraicClosure ℚ_[2]

variable {K : IntermediateField ℚ_[2] ℚbar2} [FiniteDimensional ℚ_[2] K]

section FiniteCocycle

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M]

/-- A continuous cocycle into a finite discrete module is killed, together with the coefficient
action, by one open normal subgroup. -/
theorem exists_openNormalSubgroup_cocycle_eq_zero_and_smul_eq_self
    (z : Z1 G M) :
    ∃ U : OpenNormalSubgroup G,
      (∀ u ∈ U, z.1 u = 0) ∧ (∀ u ∈ U, ∀ m : M, u • m = m) := by
  have hzOpen : IsOpen (z.1 ⁻¹' ({0} : Set M)) :=
    (isOpen_discrete {0}).preimage (mem_Z1_iff.mp z.2).1
  have haOpen :
      IsOpen ((⨅ m : M, MulAction.stabilizer G m : Subgroup G) : Set G) :=
    GQ2.isOpen_iInf_stabilizer
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hzOpen.inter haOpen) ⟨by simpa using Z1_apply_one z, Subgroup.one_mem _⟩
  refine ⟨U, ?_, ?_⟩
  · intro u hu
    simpa using (hU hu).1
  · intro u hu m
    exact MulAction.mem_stabilizer_iff.mp (Subgroup.mem_iInf.mp (hU hu).2 m)

end FiniteCocycle

/-- A finite normal layer over `K` whose absolute fixing subgroup is a prescribed open normal
subgroup of `G_K`. -/
structure FiniteGaloisLayerOfOpenNormal
    (K : IntermediateField ℚ_[2] ℚbar2)
    (U : OpenNormalSubgroup ↥(K.fixingSubgroup)) where
  L : IntermediateField (↥K) ℚbar2
  [finiteDimensional : FiniteDimensional (↥K) L]
  [normal : Normal (↥K) L]
  fixingSubgroup_eq :
    L.fixingSubgroup = U.toSubgroup.map (IntermediateField.fixingSubgroupEquiv K).toMonoidHom

/-- Krull's Galois correspondence realizes every open normal subgroup of `G_K` as the fixing
subgroup of a finite normal extension of `K` inside `ℚ̄₂`. -/
theorem finiteGaloisLayerOfOpenNormal
    (K : IntermediateField ℚ_[2] ℚbar2) [FiniteDimensional ℚ_[2] K]
    (U : OpenNormalSubgroup ↥(K.fixingSubgroup)) :
    Nonempty (FiniteGaloisLayerOfOpenNormal K U) := by
  set U' := U.toSubgroup.map K.fixingSubgroup.subtype with hU'
  have hU'leK : U' ≤ K.fixingSubgroup := Subgroup.map_subtype_le U.toSubgroup
  have hKopen : IsOpen (↑(K.fixingSubgroup) : Set (ℚbar2 ≃ₐ[ℚ_[2]] ℚbar2)) :=
    IntermediateField.fixingSubgroup_isOpen K
  have hU'open : IsOpen (↑U' : Set (ℚbar2 ≃ₐ[ℚ_[2]] ℚbar2)) := by
    rw [hU', Subgroup.coe_map, Subgroup.coe_subtype]
    exact hKopen.isOpenMap_subtype_val _ U.isOpen'
  have hU'closed : IsClosed (↑U' : Set (ℚbar2 ≃ₐ[ℚ_[2]] ℚbar2)) :=
    Subgroup.isClosed_of_isOpen U' hU'open
  set L0 := IntermediateField.fixedField U' with hL0
  have hL0fix : L0.fixingSubgroup = U' :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U', hU'closed⟩
  have hKL0 : K ≤ L0 := by
    intro x hx
    rw [hL0, IntermediateField.mem_fixedField_iff]
    intro g hg
    exact (IntermediateField.mem_fixingSubgroup_iff K g).mp (hU'leK hg) x hx
  have hL0fin : FiniteDimensional ℚ_[2] L0 := by
    rw [← InfiniteGalois.isOpen_iff_finite L0, hL0fix]
    exact hU'open
  have hsub : L0.fixingSubgroup.subgroupOf K.fixingSubgroup = U.toSubgroup := by
    rw [hL0fix, hU']
    exact Subgroup.comap_map_eq_self_of_injective K.fixingSubgroup.subtype_injective U.toSubgroup
  let L : IntermediateField (↥K) ℚbar2 := IntermediateField.extendScalars hKL0
  have hmap : U.toSubgroup.map (IntermediateField.fixingSubgroupEquiv K).toMonoidHom =
      L.fixingSubgroup := by
    rw [← hsub]
    ext g
    rw [Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf,
      IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h y hy => h y (IntermediateField.mem_extendScalars hKL0 |>.mp hy),
      fun h y hy => h y (IntermediateField.mem_extendScalars hKL0 |>.mpr hy)⟩
  letI : FiniteDimensional ℚ_[2] L0 := hL0fin
  haveI hLfinQ2 : FiniteDimensional ℚ_[2] L := by
    let e : ↥L0 ≃ₗ[ℚ_[2]] ↥L :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.equiv e
  letI hLfin : FiniteDimensional (↥K) L := Module.Finite.right ℚ_[2] (↥K) L
  have hmapNormal :
      (U.toSubgroup.map (IntermediateField.fixingSubgroupEquiv K).toMonoidHom).Normal :=
    Subgroup.Normal.map (by infer_instance) _ (IntermediateField.fixingSubgroupEquiv K).surjective
  have hfixNormal : L.fixingSubgroup.Normal := hmap ▸ hmapNormal
  letI : L.fixingSubgroup.Normal := hfixNormal
  letI : IsGalois (↥K) L := (InfiniteGalois.normal_iff_isGalois L).mp hfixNormal
  letI hLnormal : Normal (↥K) L := inferInstance
  exact ⟨{ L := L, fixingSubgroup_eq := hmap.symm }⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- Explicit data saying that a multiplicative cocycle on `G_K` is inflated from a cocycle on
one finite Galois layer of `ℚ̄₂/K`. -/
structure FiniteHilbert90Factorization
    (K : IntermediateField ℚ_[2] ℚbar2)
    (f : ↥(K.fixingSubgroup) → ℚbar2ˣ) where
  L : IntermediateField (↥K) ℚbar2
  [finiteDimensional : FiniteDimensional (↥K) L]
  [normal : Normal (↥K) L]
  cocycle : (L ≃ₐ[↥K] L) → Lˣ
  isMulCocycle : groupCohomology.IsMulCocycle₁ cocycle
  inflate : ∀ g : ↥(K.fixingSubgroup),
    Units.map L.val
      (cocycle (AlgEquiv.restrictNormalHom L (IntermediateField.fixingSubgroupEquiv K g))) = f g

namespace FiniteHilbert90Factorization

variable {f : ↥(K.fixingSubgroup) → ℚbar2ˣ}

/-- Restriction of an element of `G_K` to the chosen finite normal layer. -/
noncomputable def restriction (F : FiniteHilbert90Factorization K f) :
    ↥(K.fixingSubgroup) →* (F.L ≃ₐ[↥K] F.L) := by
  letI := F.normal
  exact (AlgEquiv.restrictNormalHom F.L).comp
    (IntermediateField.fixingSubgroupEquiv K).toMonoidHom

/-- Inclusion of the finite layer into `ℚ̄₂`, on units. -/
noncomputable def inclusionUnits (F : FiniteHilbert90Factorization K f) : F.Lˣ →* ℚbar2ˣ :=
  Units.map F.L.val

@[simp] theorem inclusionUnits_cocycle (F : FiniteHilbert90Factorization K f)
    (g : ↥(K.fixingSubgroup)) :
    F.inclusionUnits (F.cocycle (F.restriction g)) = f g := by
  letI := F.normal
  simpa [restriction, inclusionUnits] using F.inflate g

set_option synthInstance.maxHeartbeats 200000 in
/-- Restriction and inclusion respect the Galois action. -/
theorem inclusionUnits_smul (F : FiniteHilbert90Factorization K f)
    (g : ↥(K.fixingSubgroup)) (b : F.Lˣ) :
    F.inclusionUnits (F.restriction g • b) = g • F.inclusionUnits b := by
  letI := F.normal
  apply Units.ext
  simp only [restriction, MonoidHom.comp_apply]
  change ((AlgEquiv.restrictNormalHom F.L (IntermediateField.fixingSubgroupEquiv K g))
    (b : F.L) : ℚbar2) = g.1 (b : ℚbar2)
  rw [AlgEquiv.restrictNormalHom_apply]
  rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- Finite-extension Hilbert 90, embedded back into `ℚ̄₂`, trivializes an explicitly
factored cocycle on `G_K`. -/
theorem exists_coboundary (F : FiniteHilbert90Factorization K f) :
    ∃ beta : ℚbar2ˣ, ∀ g : ↥(K.fixingSubgroup),
      f g = (g • beta) * beta⁻¹ := by
  letI := F.finiteDimensional
  letI := F.normal
  obtain ⟨b, hb⟩ :=
    groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
      F.cocycle F.isMulCocycle
  refine ⟨F.inclusionUnits b, fun g => ?_⟩
  calc
    f g = F.inclusionUnits (F.cocycle (F.restriction g)) :=
      (F.inclusionUnits_cocycle g).symm
    _ = F.inclusionUnits ((F.restriction g • b) / b) := by rw [hb]
    _ = F.inclusionUnits (F.restriction g • b) * (F.inclusionUnits b)⁻¹ := by
      rw [map_div, div_eq_mul_inv]
    _ = (g • F.inclusionUnits b) * (F.inclusionUnits b)⁻¹ := by
      rw [F.inclusionUnits_smul]

end FiniteHilbert90Factorization

/-- The multiplicative `ℚ̄₂ˣ`-valued cocycle underlying a `MuN n`-valued additive
cocycle. -/
def muNCocycleUnits {n : ℕ} [NeZero n]
    (z : Z1 ↥(K.fixingSubgroup) (MuN n)) : ↥(K.fixingSubgroup) → ℚbar2ˣ :=
  fun g ↦ (z.1 g).toMul.1

/-- The underlying units-valued cocycle is continuous because `MuN n` is discrete. -/
theorem continuous_muNCocycleUnits {n : ℕ} [NeZero n]
    (z : Z1 ↥(K.fixingSubgroup) (MuN n)) : Continuous (muNCocycleUnits z) := by
  have hcoe : Continuous (fun x : MuN n => x.toMul.1) := continuous_of_discreteTopology
  change Continuous (fun g => (z.1 g).toMul.1)
  exact hcoe.comp (mem_Z1_iff.mp z.2).1

/-- The additive `Z1` identity becomes the usual multiplicative crossed-homomorphism law after
coercion from roots of unity to `ℚ̄₂ˣ`. -/
theorem muNCocycleUnits_mul {n : ℕ} [NeZero n]
    (z : Z1 ↥(K.fixingSubgroup) (MuN n)) (g h : ↥(K.fixingSubgroup)) :
    muNCocycleUnits z (g * h) =
      muNCocycleUnits z g * (g • muNCocycleUnits z h) := by
  have hz := (mem_Z1_iff.mp z.2).2 g h
  have hu := congrArg (fun x : MuN n => x.toMul.1) hz
  change muNCocycleUnits z (g * h) =
    muNCocycleUnits z g * (g • muNCocycleUnits z h) at hu
  exact hu

/-- Every value of the coerced cocycle still has `n`-th power one. -/
theorem muNCocycleUnits_pow {n : ℕ} [NeZero n]
    (z : Z1 ↥(K.fixingSubgroup) (MuN n)) (g : ↥(K.fixingSubgroup)) :
    muNCocycleUnits z g ^ n = 1 := by
  exact (mem_rootsOfUnity n ((z.1 g).toMul : ℚbar2ˣ)).mp (z.1 g).toMul.2

/-- Descent data for a `MuN n`-valued cocycle: an open normal subgroup killing the cocycle and
the coefficient action, together with its finite normal fixed field. -/
structure MuNFiniteDescentData {n : ℕ} [NeZero n]
    (K : IntermediateField ℚ_[2] ℚbar2)
    (z : Z1 ↥(K.fixingSubgroup) (MuN n)) where
  U : OpenNormalSubgroup ↥(K.fixingSubgroup)
  z_eq_zero : ∀ u ∈ U, z.1 u = 0
  smul_eq_self : ∀ u ∈ U, ∀ m : MuN n, u • m = m
  layer : FiniteGaloisLayerOfOpenNormal K U

/-- Every finite-valued continuous cocycle has finite descent data. -/
theorem exists_muNFiniteDescentData {n : ℕ} [NeZero n]
    (K : IntermediateField ℚ_[2] ℚbar2) [FiniteDimensional ℚ_[2] K]
    (z : Z1 ↥(K.fixingSubgroup) (MuN n)) :
    Nonempty (MuNFiniteDescentData K z) := by
  letI : CompactSpace ↥(K.fixingSubgroup) :=
    isCompact_iff_compactSpace.mp (IntermediateField.fixingSubgroup_isClosed K).isCompact
  obtain ⟨U, hz, hsmul⟩ :=
    exists_openNormalSubgroup_cocycle_eq_zero_and_smul_eq_self z
  obtain ⟨layer⟩ := finiteGaloisLayerOfOpenNormal K U
  exact ⟨{ U := U, z_eq_zero := hz, smul_eq_self := hsmul, layer := layer }⟩

namespace MuNFiniteDescentData

variable {n : ℕ} [NeZero n] {z : Z1 ↥(K.fixingSubgroup) (MuN n)}

/-- Restriction from the absolute Galois group over `K` to the finite layer. -/
noncomputable def restriction (D : MuNFiniteDescentData K z) :
    (ℚbar2 ≃ₐ[↥K] ℚbar2) →* (D.layer.L ≃ₐ[↥K] D.layer.L) := by
  letI := D.layer.normal
  exact AlgEquiv.restrictNormalHom D.layer.L

/-- Normality of the finite layer makes restriction surjective. -/
theorem restriction_surjective (D : MuNFiniteDescentData K z) :
    Function.Surjective D.restriction := by
  letI := D.layer.normal
  exact AlgEquiv.restrictNormalHom_surjective
    (F := ↥K) (K₁ := D.layer.L) (E := ℚbar2)

/-- A chosen absolute-Galois lift of an automorphism of the finite layer. -/
noncomputable def galoisLift (D : MuNFiniteDescentData K z)
    (σ : D.layer.L ≃ₐ[↥K] D.layer.L) : ℚbar2 ≃ₐ[↥K] ℚbar2 :=
  Classical.choose (D.restriction_surjective σ)

@[simp] theorem restriction_galoisLift (D : MuNFiniteDescentData K z)
    (σ : D.layer.L ≃ₐ[↥K] D.layer.L) :
    D.restriction (D.galoisLift σ) = σ :=
  Classical.choose_spec (D.restriction_surjective σ)

/-- The chosen lift, written in the repository's `G_K = K.fixingSubgroup` model. -/
noncomputable def ambientLift (D : MuNFiniteDescentData K z)
    (σ : D.layer.L ≃ₐ[↥K] D.layer.L) : ↥(K.fixingSubgroup) :=
  (IntermediateField.fixingSubgroupEquiv K).symm (D.galoisLift σ)

@[simp] theorem fixingSubgroupEquiv_ambientLift (D : MuNFiniteDescentData K z)
    (σ : D.layer.L ≃ₐ[↥K] D.layer.L) :
    IntermediateField.fixingSubgroupEquiv K (D.ambientLift σ) = D.galoisLift σ :=
  (IntermediateField.fixingSubgroupEquiv K).apply_symm_apply _

/-- An absolute automorphism fixing the finite layer corresponds to an element of the chosen
open normal subgroup of `G_K`. -/
theorem ambient_mem_U_of_mem_fixingSubgroup (D : MuNFiniteDescentData K z)
    {u : ℚbar2 ≃ₐ[↥K] ℚbar2} (hu : u ∈ D.layer.L.fixingSubgroup) :
    (IntermediateField.fixingSubgroupEquiv K).symm u ∈ D.U := by
  rw [D.layer.fixingSubgroup_eq, Subgroup.mem_map_equiv] at hu
  exact hu

/-- Every cocycle value belongs to the finite layer because its fixing subgroup acts trivially
on all of `MuN n`. -/
theorem cocycleValue_mem (D : MuNFiniteDescentData K z)
    (σ : D.layer.L ≃ₐ[↥K] D.layer.L) :
    (((z.1 (D.ambientLift σ)).toMul.1 : ℚbar2ˣ) : ℚbar2) ∈ D.layer.L := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup D.layer.L,
    IntermediateField.mem_fixedField_iff]
  intro u hu
  have huU := D.ambient_mem_U_of_mem_fixingSubgroup hu
  have hs := D.smul_eq_self _ huU (z.1 (D.ambientLift σ))
  have hv := congrArg (fun x : MuN n => ((x.toMul.1 : ℚbar2ˣ) : ℚbar2)) hs
  change ((IntermediateField.fixingSubgroupEquiv K).symm u).1
      (((z.1 (D.ambientLift σ)).toMul.1 : ℚbar2ˣ) : ℚbar2) =
    (((z.1 (D.ambientLift σ)).toMul.1 : ℚbar2ˣ) : ℚbar2) at hv
  exact hv

/-- The chosen cocycle value, now regarded as a unit of the finite layer. -/
noncomputable def cocycleValue (D : MuNFiniteDescentData K z)
    (σ : D.layer.L ≃ₐ[↥K] D.layer.L) : D.layer.Lˣ :=
  Units.mk0
    ⟨(((z.1 (D.ambientLift σ)).toMul.1 : ℚbar2ˣ) : ℚbar2), D.cocycleValue_mem σ⟩
    (by
      intro h
      exact Units.ne_zero ((z.1 (D.ambientLift σ)).toMul.1)
        (by simpa using congrArg Subtype.val h))

/-- Inclusion of units from the finite layer into `ℚ̄₂`. -/
noncomputable def inclusionUnits (D : MuNFiniteDescentData K z) : D.layer.Lˣ →* ℚbar2ˣ :=
  Units.map D.layer.L.val

/-- Inclusion of finite-layer units is injective. -/
theorem inclusionUnits_injective (D : MuNFiniteDescentData K z) :
    Function.Injective D.inclusionUnits :=
  Units.map_injective D.layer.L.val.injective

/-- Inclusion of the finite-layer value recovers the original `ℚ̄₂ˣ`-valued cocycle. -/
@[simp] theorem inclusion_cocycleValue (D : MuNFiniteDescentData K z)
    (σ : D.layer.L ≃ₐ[↥K] D.layer.L) :
    D.inclusionUnits (D.cocycleValue σ) =
      muNCocycleUnits z (D.ambientLift σ) := by
  apply Units.ext
  rfl

/-- The original cocycle has the same value on two absolute automorphisms with the same
restriction to the finite layer. -/
theorem z_eq_of_restriction_eq (D : MuNFiniteDescentData K z)
    {g h : ↥(K.fixingSubgroup)}
    (hres : D.restriction (IntermediateField.fixingSubgroupEquiv K g) =
      D.restriction (IntermediateField.fixingSubgroupEquiv K h)) :
    z.1 g = z.1 h := by
  have hker : IntermediateField.fixingSubgroupEquiv K (g⁻¹ * h) ∈ D.restriction.ker := by
    rw [MonoidHom.mem_ker]
    simp only [map_mul, map_inv, hres, inv_mul_cancel]
  have hfix : IntermediateField.fixingSubgroupEquiv K (g⁻¹ * h) ∈
      D.layer.L.fixingSubgroup := by
    letI := D.layer.normal
    rw [← D.layer.L.restrictNormalHom_ker]
    exact hker
  have hU : g⁻¹ * h ∈ D.U := by
    simpa using D.ambient_mem_U_of_mem_fixingSubgroup hfix
  have hcross := (mem_Z1_iff.mp z.2).2 g (g⁻¹ * h)
  have hmul : g * (g⁻¹ * h) = h := by group
  rw [hmul, D.z_eq_zero _ hU, smul_zero, add_zero] at hcross
  exact hcross.symm

set_option synthInstance.maxHeartbeats 200000 in
/-- Inclusion of finite-layer units intertwines the finite Galois action with the chosen
absolute lift. -/
theorem inclusion_smul (D : MuNFiniteDescentData K z)
    (σ : D.layer.L ≃ₐ[↥K] D.layer.L) (b : D.layer.Lˣ) :
    D.inclusionUnits (σ • b) = D.ambientLift σ • D.inclusionUnits b := by
  letI := D.layer.normal
  apply Units.ext
  change ((σ (b : D.layer.L) : D.layer.L) : ℚbar2) =
    (D.ambientLift σ).1 (b : ℚbar2)
  calc
    ((σ (b : D.layer.L) : D.layer.L) : ℚbar2) =
        ((D.restriction (D.galoisLift σ) (b : D.layer.L) : D.layer.L) : ℚbar2) := by
          rw [D.restriction_galoisLift]
    _ = (D.galoisLift σ) (b : ℚbar2) := by
      simp only [restriction, AlgEquiv.restrictNormalHom_apply]
    _ = (D.ambientLift σ).1 (b : ℚbar2) := rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- The descended finite-layer function satisfies Mathlib's multiplicative cocycle law. -/
theorem cocycleValue_isMulCocycle (D : MuNFiniteDescentData K z) :
    groupCohomology.IsMulCocycle₁ D.cocycleValue := by
  intro σ τ
  apply D.inclusionUnits_injective
  rw [map_mul, D.inclusion_cocycleValue, D.inclusion_smul,
    D.inclusion_cocycleValue, D.inclusion_cocycleValue]
  have hz : z.1 (D.ambientLift (σ * τ)) =
      z.1 (D.ambientLift σ * D.ambientLift τ) := by
    apply D.z_eq_of_restriction_eq
    simp only [map_mul, D.fixingSubgroupEquiv_ambientLift, D.restriction_galoisLift]
  have hu := congrArg (fun x : MuN n => x.toMul.1) hz
  change muNCocycleUnits z (D.ambientLift (σ * τ)) =
    muNCocycleUnits z (D.ambientLift σ * D.ambientLift τ) at hu
  rw [hu, muNCocycleUnits_mul, mul_comm]

/-- Inflating the descended cocycle along finite-layer restriction recovers the original
`MuN n`-valued cocycle after coercion to `ℚ̄₂ˣ`. -/
theorem inclusion_cocycleValue_restriction (D : MuNFiniteDescentData K z)
    (g : ↥(K.fixingSubgroup)) :
    D.inclusionUnits
      (D.cocycleValue (D.restriction (IntermediateField.fixingSubgroupEquiv K g))) =
        muNCocycleUnits z g := by
  rw [D.inclusion_cocycleValue]
  have hz : z.1 (D.ambientLift
      (D.restriction (IntermediateField.fixingSubgroupEquiv K g))) = z.1 g := by
    apply D.z_eq_of_restriction_eq
    simp only [D.fixingSubgroupEquiv_ambientLift, D.restriction_galoisLift]
  have hu := congrArg (fun x : MuN n => x.toMul.1) hz
  change muNCocycleUnits z (D.ambientLift
      (D.restriction (IntermediateField.fixingSubgroupEquiv K g))) = muNCocycleUnits z g at hu
  exact hu

set_option synthInstance.maxHeartbeats 200000 in
/-- Concrete finite Hilbert-90 factorization obtained from the descent data. -/
noncomputable def toFiniteHilbert90Factorization (D : MuNFiniteDescentData K z) :
    FiniteHilbert90Factorization K (muNCocycleUnits z) where
  L := D.layer.L
  finiteDimensional := D.layer.finiteDimensional
  normal := D.layer.normal
  cocycle := D.cocycleValue
  isMulCocycle := D.cocycleValue_isMulCocycle
  inflate := fun g => by
    change D.inclusionUnits
      (D.cocycleValue (D.restriction (IntermediateField.fixingSubgroupEquiv K g))) =
        muNCocycleUnits z g
    exact D.inclusion_cocycleValue_restriction g

end MuNFiniteDescentData

/-- Every `MuN n`-valued continuous cocycle factors through one finite normal Galois layer. -/
def MuNFiniteHilbert90FactorizationSupply
    (K : IntermediateField ℚ_[2] ℚbar2) (n : ℕ) [NeZero n] : Prop :=
  ∀ z : Z1 ↥(K.fixingSubgroup) (MuN n),
    Nonempty (FiniteHilbert90Factorization K (muNCocycleUnits z))

/-- A finite-factorization supply, together with Mathlib's finite Galois Hilbert 90, proves the
narrow `MuNContinuousHilbert90` statement required by higher Kummer surjectivity. -/
theorem muNContinuousHilbert90_of_finiteFactorizationSupply
    {n : ℕ} [NeZero n] (S : MuNFiniteHilbert90FactorizationSupply K n) :
    MuNContinuousHilbert90 K n := by
  intro z
  obtain ⟨beta, hbeta⟩ := (Classical.choice (S z)).exists_coboundary
  exact ⟨beta, fun g => by simpa [muNCocycleUnits] using hbeta g⟩

/-- The finite-factorization supply for roots-of-unity cocycles follows from compactness and the
Krull Galois correspondence. -/
theorem muNFiniteHilbert90FactorizationSupply (K : IntermediateField ℚ_[2] ℚbar2)
    [FiniteDimensional ℚ_[2] K] (n : ℕ) [NeZero n] :
    MuNFiniteHilbert90FactorizationSupply K n := by
  intro z
  exact (exists_muNFiniteDescentData K z).map
    MuNFiniteDescentData.toFiniteHilbert90Factorization

/-- Continuous Hilbert 90 for the finite-valued roots-of-unity cocycles used in higher Kummer
theory. -/
theorem muNContinuousHilbert90 (K : IntermediateField ℚ_[2] ℚbar2)
    [FiniteDimensional ℚ_[2] K] (n : ℕ) [NeZero n] :
    MuNContinuousHilbert90 K n :=
  muNContinuousHilbert90_of_finiteFactorizationSupply
    (muNFiniteHilbert90FactorizationSupply K n)

/-- Premise-free surjectivity of the explicit higher Kummer homomorphism. -/
theorem higherKummerClassMonoidHom_surjective
    (K : IntermediateField ℚ_[2] ℚbar2) [FiniteDimensional ℚ_[2] K]
    (n : ℕ) [NeZero n] :
    Function.Surjective (higherKummerClassMonoidHom (K := K) n) :=
  higherKummerClassMonoidHom_surjective_of_muNContinuousHilbert90
    n (muNContinuousHilbert90 K n)

/-- Canonical higher Kummer exact-sequence data, with no Hilbert-90 premise left to supply. -/
noncomputable def canonicalHigherKummerClassData
    (K : IntermediateField ℚ_[2] ℚbar2) [FiniteDimensional ℚ_[2] K]
    (n : ℕ) [NeZero n] : HigherKummerClassData K n :=
  higherKummerClassDataOfMuNContinuousHilbert90 n (muNContinuousHilbert90 K n)

/-- At exponent two, the premise-free higher Kummer package is exactly the repository's existing
mod-two Kummer package. -/
theorem canonicalHigherKummerClassData_two_eq_modTwo
    (K : IntermediateField ℚ_[2] ℚbar2) [FiniteDimensional ℚ_[2] K] :
    canonicalHigherKummerClassData K 2 = modTwoHigherKummerClassData (K := K) :=
  higherKummerClassDataOfMuNContinuousHilbert90_two_eq_modTwo
    (muNContinuousHilbert90 K 2)

/-- With higher Kummer exactness and the canonical B6 bundle now fixed, only the higher
Tate--Kummer--Artin compatibility remains to supply the standard `2^m` character layers. -/
theorem twoPowerReciprocityCharacterSupply_of_canonicalKummer_artin
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] {B : MarkedRecip R K}
    (H : ∀ m : ℕ, HigherTateKummerArtinCompatibilityAt B
      (tateDualityGalKAt K (2 ^ m)) (canonicalHigherKummerClassData K (2 ^ m))) :
    TwoPowerReciprocityCharacterSupply B := by
  apply twoPowerReciprocityCharacterSupply_of_canonical_higherKummer_artin
  intro m
  exact ⟨canonicalHigherKummerClassData K (2 ^ m), H m⟩

/-- Canonical higher Kummer exactness reduces finite local reciprocity to the higher Artin
compatibility alone. -/
theorem finiteTwoLocalReciprocitySupply_of_canonicalKummer_artin
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] {B : MarkedRecip R K}
    (H : ∀ m : ℕ, HigherTateKummerArtinCompatibilityAt B
      (tateDualityGalKAt K (2 ^ m)) (canonicalHigherKummerClassData K (2 ^ m))) :
    FiniteTwoLocalReciprocitySupply B :=
  TwoPowerReciprocityCharacterSupply.iff_finiteTwoLocalReciprocitySupply.mp
    (twoPowerReciprocityCharacterSupply_of_canonicalKummer_artin H)

/-- The same single compatibility hypothesis implies injectivity of completed reciprocity. -/
theorem completed_reciprocity_injective_of_canonicalKummer_artin
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] {B : MarkedRecip R K}
    (H : ∀ m : ℕ, HigherTateKummerArtinCompatibilityAt B
      (tateDualityGalKAt K (2 ^ m)) (canonicalHigherKummerClassData K (2 ^ m))) :
    Function.Injective (proTwoReciprocityToTopAb B) :=
  (twoPowerReciprocityCharacterSupply_of_canonicalKummer_artin H).completed_injective

/-! ## Finite-layer norm reciprocity and abstract Artin compatibility

The conventional finite-layer norm-residue theorem over `K` is not available in Mathlib or in
the repository's arithmetic bundles.  Mathlib supplies field norms and restriction maps, but no
local Artin map.  `LocalReciprocity.norm_reciprocity` is specialized to layers over `ℚ₂`, and
`MarkedRecip.norm_compat` compares `rec_K` with that base map only after applying
`N_{K/ℚ₂}`.  It cannot recover a norm subgroup for a further layer `L/K`.

The existing `ReciprocityFiniteTwoKernelAgreement` is therefore already the narrowest usable
formal landing point for finite-layer norm reciprocity: it states exactly that the finite
reciprocity kernels on `Kˣ` are the kernels defining its pro-`2` completion.  The
literature-facing alias below records that interpretation.

Kernel reciprocity does recover the *existential* higher Artin compatibility needed by the
closure theorem.  It cannot recover the stronger canonical scalar equality below: B6 explicitly
leaves `TateDualityG.inv` unnormalized for `n > 2`, and multiplying that invariant by a unit
preserves perfectness and every norm kernel while changing the pointwise `ZMod n` value. -/

/-- Literature-facing spelling of the exact finite-layer norm-reciprocity kernel input over
`K`.  This is an abbreviation, not a new assumption or axiom. -/
abbrev FiniteLayerNormReciprocity
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] (B : MarkedRecip R K) : Prop :=
  ReciprocityFiniteTwoKernelAgreement B

/-- The multiplicative character of `Kˣ` defined by one row of the Tate pairing and the
higher Kummer homomorphism.  This construction uses no reciprocity theorem. -/
def higherTateKummerUnitCharacter
    {K : IntermediateField ℚ_[2] ℚbar2} [FiniteDimensional ℚ_[2] K]
    {n : ℕ} [NeZero n] (D : TateDualityG ↥(K.fixingSubgroup) n)
    (κ : HigherKummerClassData K n)
    (c : H1 ↥(K.fixingSubgroup) (MuDual n (MuN n))) :
    (↥K)ˣ →* Multiplicative (ZMod n) :=
  (D.inv.toAddMonoidHom.comp
      ((cup11 (muDualPairing n (MuN n))
        (muDualPairing_equivariant n (MuN n))) c)).toMultiplicative.comp κ.kummer

@[simp] theorem higherTateKummerUnitCharacter_apply
    {n : ℕ} [NeZero n] (D : TateDualityG ↥(K.fixingSubgroup) n)
    (κ : HigherKummerClassData K n)
    (c : H1 ↥(K.fixingSubgroup) (MuDual n (MuN n))) (a : (↥K)ˣ) :
    higherTateKummerUnitCharacter D κ c a =
      Multiplicative.ofAdd
        (D.inv (cup11 (muDualPairing n (MuN n))
          (muDualPairing_equivariant n (MuN n)) c (κ.kummer a).toAdd)) :=
  rfl

/-- Standard `2^m` character factorization supplies the existential Artin character for every
Tate row.  The witness need not be the choice-dependent canonical scalar character. -/
theorem higherTateKummerArtinCompatibilityAt_of_twoPowerSupply
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] {B : MarkedRecip R K}
    (S : TwoPowerReciprocityCharacterSupply B) (m : ℕ)
    (D : TateDualityG ↥(K.fixingSubgroup) (2 ^ m))
    (κ : HigherKummerClassData K (2 ^ m)) :
    HigherTateKummerArtinCompatibilityAt B D κ := by
  intro c
  obtain ⟨chi, hchi⟩ := S m (higherTateKummerUnitCharacter D κ c)
  refine ⟨chi, fun a => ?_⟩
  rw [hchi a]
  exact higherTateKummerUnitCharacter_apply D κ c a

/-- Finite-layer norm reciprocity over `K` supplies the canonical-Kummer abstract compatibility
at every `2^m`.  No normalization of the existential character is required. -/
theorem canonicalHigherTateKummerArtinCompatibilityAt_of_finiteLayerNormReciprocity
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] {B : MarkedRecip R K}
    (H : FiniteLayerNormReciprocity B) (m : ℕ) :
    HigherTateKummerArtinCompatibilityAt B
      (tateDualityGalKAt K (2 ^ m))
      (canonicalHigherKummerClassData K (2 ^ m)) := by
  apply higherTateKummerArtinCompatibilityAt_of_twoPowerSupply
  exact TwoPowerReciprocityCharacterSupply.iff_finiteTwoLocalReciprocitySupply.mpr
    (FiniteTwoLocalReciprocitySupply.ofKernelAgreement H)

/-- **Exact regression.**  With canonical higher Kummer exactness and B6 fixed, abstract higher
Artin compatibility at all `2^m` is equivalent to finite-layer norm-reciprocity kernel
agreement.  Thus the existential compatibility interface carries precisely the arithmetic
strength required for completed reciprocity, no more and no less. -/
theorem allCanonicalHigherTateKummerArtinCompatibility_iff_finiteLayerNormReciprocity
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] {B : MarkedRecip R K} :
    (∀ m : ℕ, HigherTateKummerArtinCompatibilityAt B
      (tateDualityGalKAt K (2 ^ m))
      (canonicalHigherKummerClassData K (2 ^ m))) ↔
        FiniteLayerNormReciprocity B := by
  constructor
  · intro H
    have S : TwoPowerReciprocityCharacterSupply B :=
      twoPowerReciprocityCharacterSupply_of_canonicalKummer_artin H
    exact FiniteTwoLocalReciprocitySupply.kernelAgreement
      (TwoPowerReciprocityCharacterSupply.iff_finiteTwoLocalReciprocitySupply.mp S)
  · intro H m
    exact canonicalHigherTateKummerArtinCompatibilityAt_of_finiteLayerNormReciprocity H m

/-! ## The remaining higher Artin formula

The higher Kummer and coefficient campaigns leave no construction hidden in the final local
reciprocity input.  For each `m`, the canonical scalarization turns every class in
`H¹(G_K, Hom(μ_(2^m), μ_(2^m)))` into a continuous `Z/2^m`-valued character of
`G_K(2)^ab`.  We now name that character without any hypothesis and isolate the remaining
theorem as its pointwise equality with the invariant of the Tate cup product.

That equality is the higher Hilbert-symbol/Artin-reciprocity formula.  It does not follow from
the present `MarkedRecip` interface: the bundle deliberately omits finite-layer norm
reciprocity over `K`. -/

/-- The continuous `Z/2^m`-valued character canonically produced from a class in the Tate-dual
coefficient slot.  Its construction uses the trivial conjugation action on
`Hom(μ_(2^m), μ_(2^m))`, scalarization by `Z/2^m`, and the maximal pro-`2` abelian quotient.
No Artin or norm-residue compatibility is used here. -/
noncomputable def canonicalHigherTateDualCharacter
    (K : IntermediateField ℚ_[2] ℚbar2) [FiniteDimensional ℚ_[2] K]
    [CompactSpace (GalK K)] [TotallyDisconnectedSpace (GalK K)] (m : ℕ)
    (c : H1 ↥(K.fixingSubgroup) (MuDual (2 ^ m) (MuN (2 ^ m)))) :
    ContinuousMonoidHom
      (topAbelianization (maxProPQuotient 2 (GalK K)))
        (Multiplicative (ZMod (2 ^ m))) := by
  letI := higherTrivialZModAction ↥(K.fixingSubgroup) m
  letI : ContinuousSMul ↥(K.fixingSubgroup) (ZMod (2 ^ m)) :=
    continuousSMul_higherTrivialZModAction ↥(K.fixingSubgroup) m
  exact higherTateDualCharacter (K := K) m
    (canonicalHigherMuNDualScalarization K m) c

/-- **Canonical higher Tate--Kummer--Artin formula at `2^m`.**

The character on the left is already constructed.  The Kummer class and Tate invariant on the
right are also already constructed.  Thus this proposition contains only the classical local
Artin/Hilbert equality, with no existential coefficient or character data left to choose. -/
def CanonicalHigherTateKummerArtinFormulaAt
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] (B : MarkedRecip R K) (m : ℕ) : Prop :=
  ∀ (c : H1 ↥(K.fixingSubgroup) (MuDual (2 ^ m) (MuN (2 ^ m)))) (a : (↥K)ˣ),
    canonicalHigherTateDualCharacter K m c
        (topAbToTopAbMaxProP (p := 2) (GalK K) (B.recip a)) =
      Multiplicative.ofAdd
        ((tateDualityGalKAt K (2 ^ m)).inv
          (cup11 (muDualPairing (2 ^ m) (MuN (2 ^ m)))
            (muDualPairing_equivariant (2 ^ m) (MuN (2 ^ m))) c
            ((canonicalHigherKummerClassData K (2 ^ m)).kummer a).toAdd))

/-- The exponent-one (`m = 0`) Artin formula is automatic: both sides take values in the
trivial group `ZMod 1`.  Thus the genuine compatibility boundary starts at `m = 1`. -/
theorem canonicalHigherTateKummerArtinFormulaAt_zero
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] (B : MarkedRecip R K) :
    CanonicalHigherTateKummerArtinFormulaAt B 0 := by
  intro c a
  apply Multiplicative.toAdd.injective
  change (_ : ZMod 1) = _
  exact Subsingleton.elim _ _

/-- The canonical pointwise formula supplies the abstract existential compatibility interface.
The witness is the already-defined `canonicalHigherTateDualCharacter`. -/
theorem canonicalHigherTateKummerArtinCompatibilityAt_of_formula
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] {B : MarkedRecip R K} {m : ℕ}
    (H : CanonicalHigherTateKummerArtinFormulaAt B m) :
    HigherTateKummerArtinCompatibilityAt B
      (tateDualityGalKAt K (2 ^ m))
      (canonicalHigherKummerClassData K (2 ^ m)) := by
  intro c
  exact ⟨canonicalHigherTateDualCharacter K m c, H c⟩

/-- Consequently the abstract higher Tate--Kummer--Artin compatibility at exponent one is a
theorem, not an additional local-class-field-theory input. -/
theorem canonicalHigherTateKummerArtinCompatibilityAt_one
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] (B : MarkedRecip R K) :
    HigherTateKummerArtinCompatibilityAt B
      (tateDualityGalKAt K 1) (canonicalHigherKummerClassData K 1) := by
  simpa using canonicalHigherTateKummerArtinCompatibilityAt_of_formula
    (canonicalHigherTateKummerArtinFormulaAt_zero B)

/-- The pointwise formula at every `2^m` supplies every cyclic `2`-power character layer. -/
theorem twoPowerReciprocityCharacterSupply_of_canonicalHigherArtinFormula
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] {B : MarkedRecip R K}
    (H : ∀ m : ℕ, CanonicalHigherTateKummerArtinFormulaAt B m) :
    TwoPowerReciprocityCharacterSupply B :=
  twoPowerReciprocityCharacterSupply_of_canonicalKummer_artin
    (fun m => canonicalHigherTateKummerArtinCompatibilityAt_of_formula (H m))

/-- The pointwise formula at every `2^m` supplies all finite `2`-group reciprocity characters. -/
theorem finiteTwoLocalReciprocitySupply_of_canonicalHigherArtinFormula
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] {B : MarkedRecip R K}
    (H : ∀ m : ℕ, CanonicalHigherTateKummerArtinFormulaAt B m) :
    FiniteTwoLocalReciprocitySupply B :=
  TwoPowerReciprocityCharacterSupply.iff_finiteTwoLocalReciprocitySupply.mp
    (twoPowerReciprocityCharacterSupply_of_canonicalHigherArtinFormula H)

/-- The pointwise formula at every `2^m` implies injectivity of completed pro-`2`
reciprocity. -/
theorem completed_reciprocity_injective_of_canonicalHigherArtinFormula
    {R : LocalReciprocity} {K : IntermediateField ℚ_[2] ℚbar2}
    [FiniteDimensional ℚ_[2] K] [CompactSpace (GalK K)]
    [TotallyDisconnectedSpace (GalK K)] {B : MarkedRecip R K}
    (H : ∀ m : ℕ, CanonicalHigherTateKummerArtinFormulaAt B m) :
    Function.Injective (proTwoReciprocityToTopAb B) :=
  (twoPowerReciprocityCharacterSupply_of_canonicalHigherArtinFormula H).completed_injective

#print axioms FiniteHilbert90Factorization.exists_coboundary
#print axioms exists_openNormalSubgroup_cocycle_eq_zero_and_smul_eq_self
#print axioms finiteGaloisLayerOfOpenNormal
#print axioms continuous_muNCocycleUnits
#print axioms muNCocycleUnits_mul
#print axioms muNCocycleUnits_pow
#print axioms MuNFiniteDescentData.toFiniteHilbert90Factorization
#print axioms muNFiniteHilbert90FactorizationSupply
#print axioms muNContinuousHilbert90_of_finiteFactorizationSupply
#print axioms muNContinuousHilbert90
#print axioms higherKummerClassMonoidHom_surjective
#print axioms canonicalHigherKummerClassData
#print axioms canonicalHigherKummerClassData_two_eq_modTwo
#print axioms twoPowerReciprocityCharacterSupply_of_canonicalKummer_artin
#print axioms finiteTwoLocalReciprocitySupply_of_canonicalKummer_artin
#print axioms completed_reciprocity_injective_of_canonicalKummer_artin
#print axioms higherTateKummerUnitCharacter
#print axioms higherTateKummerArtinCompatibilityAt_of_twoPowerSupply
#print axioms canonicalHigherTateKummerArtinCompatibilityAt_of_finiteLayerNormReciprocity
#print axioms allCanonicalHigherTateKummerArtinCompatibility_iff_finiteLayerNormReciprocity
#print axioms canonicalHigherTateDualCharacter
#print axioms canonicalHigherTateKummerArtinFormulaAt_zero
#print axioms canonicalHigherTateKummerArtinCompatibilityAt_of_formula
#print axioms canonicalHigherTateKummerArtinCompatibilityAt_one
#print axioms twoPowerReciprocityCharacterSupply_of_canonicalHigherArtinFormula
#print axioms finiteTwoLocalReciprocitySupply_of_canonicalHigherArtinFormula
#print axioms completed_reciprocity_injective_of_canonicalHigherArtinFormula

end
end GQ2.Dyadic
