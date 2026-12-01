/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using OpenAI Codex
-/
module

public import GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part2
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part1
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part2

@[expose] public section

/-!
Part 3 of 8 of `GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal`,
which documents the whole.  The parts share their private declarations through `import all`.
-/

namespace GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal

open GQ2 GQ2.Roe.Labute
open GQ2.Dyadic.Instances.MpcC6WeightedChecker
open GQ2.Dyadic.Instances.MpcC6WeightedChecker.CWord
open GQ2.Dyadic.Instances.MpcMk
open GQ2.Dyadic.Instances.MpcMkC6

def canonicalEndpointFactors : List CWord :=
  [ w1507, w8, w34, w39, w8,
    w49, w72, w3148, w2098, w956,
    w2036, w3152, w86, w1127, w1012,
    w93, w97, w102, w72, w102,
    w120, w3055, w136, w2936, w890,
    w627, w556, w486, w140, w144,
    w893, w295, w148, w151, w158,
    w303, w631, w560, w490, w162,
    w2622, w2956, w1504, w167, w2826,
    w2899, w1719, w173, w3249, w3215,
    w183, w3252, w3218, w194, w695,
    w821, w203, w1776, w1834, w207,
    w699, w825, w220, w2480, w2322 ]

def endpointSupport : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012,
    w2098, w2036, w86, w140, w2956,
    w144, w1504, w158, w148, w151,
    w2899, w2826, w1719, w162, w1127,
    w956, w3252, w1776, w695, w627,
    w890, w556, w486, w3218, w1834,
    w821, w34, w183, w203, w3152,
    w194, w1507, w3249, w2936, w3055,
    w3215, w136, w173, w3148 ]

private def endpointPairBases : List CWord :=
  [ w72, w8, w102 ]

private theorem endpointTrace_checked : endpointTrace.check = true := by decide

private theorem endpointTrace_noRel : endpointTrace.noRel = true := by decide

private theorem endpointTrace_sound :
    eval dmModel.val endpointTrace.lhs = eval dmModel.val endpointTrace.rhs :=
  Deriv.sound dmModel endpointTrace endpointTrace_checked

private theorem endpointTrace_lhs :
    endpointTrace.lhs = MpcC6WeightedRelationSupport.endpoint := by decide

private theorem endpointTrace_rhs :
    endpointTrace.rhs =
      MpcC6WeightedTracePrefix.rightProduct canonicalEndpointFactors := by decide

theorem canonicalEndpointFactors_length : canonicalEndpointFactors.length = 65 := by decide

theorem canonicalEndpointFactors_all_depth_five :
    canonicalEndpointFactors.all (fun w => decide (w.depth = 5)) = true := by decide

private theorem canonicalEndpointFactors_all_depth_ge_five :
    canonicalEndpointFactors.all (fun w => decide (5 ≤ w.depth)) = true := by decide

theorem endpointSupport_length : endpointSupport.length = 59 := by decide

theorem endpointSupport_all_depth_five :
    endpointSupport.all (fun w => decide (w.depth = 5)) = true := by decide

private theorem endpointPairBases_all_depth_five :
    endpointPairBases.all (fun w => decide (5 ≤ w.depth)) = true := by decide

private theorem endpoint_perm :
    canonicalEndpointFactors.Perm (endpointSupport ++ pairs endpointPairBases) := by decide

private theorem eval_endpoint_eq_canonical :
    eval dmModel.val MpcC6WeightedRelationSupport.endpoint =
      evalList dmModel canonicalEndpointFactors := by
  calc
    _ = eval dmModel.val endpointTrace.lhs := by rw [endpointTrace_lhs]
    _ = eval dmModel.val endpointTrace.rhs := endpointTrace_sound
    _ = eval dmModel.val
        (MpcC6WeightedTracePrefix.rightProduct canonicalEndpointFactors) := by
      rw [endpointTrace_rhs]
    _ = evalList dmModel canonicalEndpointFactors :=
      eval_rightProduct dmModel canonicalEndpointFactors

private theorem eval_endpoint_eq_canonical_noRel {Q : Type*} [Group Q]
    (M : DeepModel Q) :
    eval M.val MpcC6WeightedRelationSupport.endpoint =
      evalListDeep M canonicalEndpointFactors := by
  calc
    _ = eval M.val endpointTrace.lhs := by rw [endpointTrace_lhs]
    _ = eval M.val endpointTrace.rhs :=
      Deriv.soundNoRel M endpointTrace endpointTrace_checked endpointTrace_noRel
    _ = eval M.val
        (MpcC6WeightedTracePrefix.rightProduct canonicalEndpointFactors) := by
      rw [endpointTrace_rhs]
    _ = evalListDeep M canonicalEndpointFactors :=
      eval_rightProductDeep M canonicalEndpointFactors

private theorem eval_canonicalEndpointFactors_eq_support :
    evalList dmModel canonicalEndpointFactors = evalList dmModel endpointSupport := by
  calc
    _ = evalList dmModel (endpointSupport ++ pairs endpointPairBases) :=
      evalList_perm dmModel
        (depth_of_all canonicalEndpointFactors
          canonicalEndpointFactors_all_depth_ge_five) endpoint_perm
    _ = evalList dmModel endpointSupport * evalList dmModel (pairs endpointPairBases) :=
      evalList_append dmModel endpointSupport (pairs endpointPairBases)
    _ = evalList dmModel endpointSupport * 1 := by
      rw [evalList_pairs dmModel endpointPairBases
        (depth_of_all endpointPairBases endpointPairBases_all_depth_five)]
    _ = evalList dmModel endpointSupport := mul_one _

private theorem eval_canonicalEndpointFactors_eq_support_noRel
    {Q : Type*} [Group Q] (M : DeepModel Q) :
    evalListDeep M canonicalEndpointFactors = evalListDeep M endpointSupport := by
  calc
    _ = evalListDeep M (endpointSupport ++ pairs endpointPairBases) :=
      evalListDeep_perm M
        (depth_of_all canonicalEndpointFactors
          canonicalEndpointFactors_all_depth_ge_five) endpoint_perm
    _ = evalListDeep M endpointSupport * evalListDeep M (pairs endpointPairBases) :=
      evalListDeep_append M endpointSupport (pairs endpointPairBases)
    _ = evalListDeep M endpointSupport * 1 := by
      rw [evalListDeep_pairs M endpointPairBases
        (depth_of_all endpointPairBases endpointPairBases_all_depth_five)]
    _ = evalListDeep M endpointSupport := mul_one _

/-! Each selected relation row below is independently checker-replayed. -/

/- Row 0: source relation 25, shape `jacobi`. -/
def rowTrace0 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.comm
                (.refl w83)
                (.refl w1)
              )
              (.sq
                (.comm
                  (.refl w1)
                  (.refl w83)
                )
              )
            )
            (.comm
              (.comm
                (.refl w1)
                (.sq
                  (.comm
                    (.refl w1)
                    (.refl w83)
                  )
                )
              )
              (.refl w83)
            )
          )
          (.comm
            (.comm
              (.sq
                (.comm
                  (.refl w1)
                  (.refl w83)
                )
              )
              (.refl w83)
            )
            (.refl w1)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w234)
              (.refl w236)
            )
            (.refl w238)
          )
          (.trans
            (.assoc w234 w236 w238)
            (.mul
              (.refl w234)
              (.refl w239)
            )
          )
        )
      )
      (.trans
        (.mul
          (.refl w234)
          (.mul
            (.refl w236)
            (.refl w238)
          )
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.trans
                  (.comm
                    (.refl w83)
                    (.refl w1)
                  )
                  (.symm
                    (.inv_comm w1 w83)
                  )
                )
                (.sq
                  (.comm
                    (.refl w1)
                    (.refl w83)
                  )
                )
              )
              (.comm_inv_left w155 w233)
            )
            (.trans
              (.mul
                (.trans
                  (.inv
                    (.comm
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
                      (.sq
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w241)
                        )
                        (.mul
                        (.refl w241)
                        (.symm
                        (.deep w242)
                        )
                        )
                        )
                        (.mul
                        (.refl w241)
                        (.symm
                        (.mul_self w240)
                        )
                        )
                        )
                        (.symm
                        (.assoc w241 w240 w240)
                        )
                      )
                      (.mul
                        (.inv_mul w240)
                        (.refl w240)
                      )
                    )
                    (.one_mul w240)
                  )
                )
                (.deep w244)
              )
              (.mul_one w240)
            )
          )
          (.mul
            (.comm
              (.comm
                (.refl w1)
                (.sq
                  (.comm
                    (.refl w1)
                    (.refl w83)
                  )
                )
              )
              (.refl w83)
            )
            (.trans
              (.trans
                (.comm
                  (.trans
                    (.comm
                      (.sq
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                      )
                      (.refl w83)
                    )
                    (.symm
                      (.inv_comm w83 w233)
                    )
                  )
                  (.refl w1)
                )
                (.symm
                  (.inv_comm w1 w246)
                )
              )
              (.trans
                (.inv
                  (.trans
                    (.trans
                      (.comm
                        (.refl w1)
                        (.inv
                        (.comm
                        (.refl w83)
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        )
                        )
                      )
                      (.comm_inv_right w1 w245)
                    )
                    (.trans
                      (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w83)
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w245 w1)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.refl w83)
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        )
                        (.refl w1)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w248)
                        )
                        (.mul
                        (.refl w248)
                        (.symm
                        (.deep w249)
                        )
                        )
                        )
                        (.mul
                        (.refl w248)
                        (.symm
                        (.mul_self w247)
                        )
                        )
                        )
                        (.symm
                        (.assoc w248 w247 w247)
                        )
                        )
                        (.mul
                        (.inv_mul w247)
                        (.refl w247)
                        )
                        )
                        (.one_mul w247)
                        )
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w248)
                        )
                        (.mul
                        (.refl w248)
                        (.symm
                        (.deep w249)
                        )
                        )
                        )
                        (.mul
                        (.refl w248)
                        (.symm
                        (.mul_self w247)
                        )
                        )
                        )
                        (.symm
                        (.assoc w248 w247 w247)
                        )
                        )
                        (.mul
                        (.inv_mul w247)
                        (.refl w247)
                        )
                        )
                        (.one_mul w247)
                        )
                        )
                        (.deep w252)
                      )
                      (.mul_one w247)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.mul_one w248)
                        )
                        (.mul
                        (.refl w248)
                        (.symm
                        (.deep w249)
                        )
                        )
                        )
                        (.mul
                        (.refl w248)
                        (.symm
                        (.mul_self w247)
                        )
                        )
                      )
                      (.symm
                        (.assoc w248 w247 w247)
                      )
                    )
                    (.mul
                      (.inv_mul w247)
                      (.refl w247)
                    )
                  )
                  (.one_mul w247)
                )
              )
            )
          )
        )
      )
    )
  )
  (.jacobi w83 w1 w233)
)

private def rowFactors0 : List CWord :=
  [ w240, w236, w247 ]

private theorem rowTrace0_checked : rowTrace0.check = true := by decide

private theorem rowTrace0_sound :
    eval dmModel.val rowTrace0.lhs = eval dmModel.val rowTrace0.rhs :=
  Deriv.sound dmModel rowTrace0 rowTrace0_checked

private theorem rowTrace0_lhs :
    rowTrace0.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors0 := by decide

private theorem rowTrace0_rhs : rowTrace0.rhs = (.one : CWord) := by decide

private theorem rowTrace0_kill : evalList dmModel rowFactors0 = 1 := by
  calc
    evalList dmModel rowFactors0 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors0) :=
      (eval_rightProduct dmModel rowFactors0).symm
    _ = eval dmModel.val rowTrace0.lhs := by rw [rowTrace0_lhs]
    _ = eval dmModel.val rowTrace0.rhs := rowTrace0_sound
    _ = 1 := by rw [rowTrace0_rhs]; rfl

/- Row 1: source relation 46, shape `jacobi`. -/
def rowTrace1 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.comm
                (.refl w83)
                (.refl w1)
              )
              (.comm
                (.comm
                  (.refl w1)
                  (.refl w83)
                )
                (.refl w83)
              )
            )
            (.comm
              (.comm
                (.refl w1)
                (.comm
                  (.comm
                    (.refl w1)
                    (.refl w83)
                  )
                  (.refl w83)
                )
              )
              (.refl w83)
            )
          )
          (.comm
            (.comm
              (.comm
                (.comm
                  (.refl w1)
                  (.refl w83)
                )
                (.refl w83)
              )
              (.refl w83)
            )
            (.refl w1)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w253)
              (.refl w255)
            )
            (.refl w257)
          )
          (.trans
            (.assoc w253 w255 w257)
            (.mul
              (.refl w253)
              (.refl w258)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w253)
              (.mul
                (.refl w255)
                (.refl w257)
              )
            )
            (.mul
              (.trans
                (.trans
                  (.comm
                    (.trans
                      (.comm
                        (.refl w83)
                        (.refl w1)
                      )
                      (.symm
                        (.inv_comm w1 w83)
                      )
                    )
                    (.comm
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
                      (.refl w83)
                    )
                  )
                  (.symm
                    (.inv_comm w165 w243)
                  )
                )
                (.trans
                  (.inv
                    (.trans
                      (.trans
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w83)
                        )
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        )
                        (.comm_inv_right w165 w155)
                      )
                      (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w83)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w260)
                        )
                        (.mul
                        (.refl w260)
                        (.symm
                        (.deep w261)
                        )
                        )
                        )
                        (.mul
                        (.refl w260)
                        (.symm
                        (.mul_self w259)
                        )
                        )
                        )
                        (.symm
                        (.assoc w260 w259 w259)
                        )
                        )
                        (.mul
                        (.inv_mul w259)
                        (.refl w259)
                        )
                        )
                        (.one_mul w259)
                        )
                        )
                        (.deep w262)
                        )
                        (.mul_one w259)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w260)
                        )
                        (.mul
                        (.refl w260)
                        (.symm
                        (.deep w261)
                        )
                        )
                        )
                        (.mul
                        (.refl w260)
                        (.symm
                        (.mul_self w259)
                        )
                        )
                        )
                        (.symm
                        (.assoc w260 w259 w259)
                        )
                      )
                      (.mul
                        (.inv_mul w259)
                        (.refl w259)
                      )
                    )
                    (.one_mul w259)
                  )
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.comm
                      (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w83)
                        )
                        )
                        (.symm
                        (.inv_comm w165 w1)
                        )
                      )
                      (.refl w83)
                    )
                    (.symm
                      (.inv_comm w83 w263)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.refl w83)
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w83)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w83 w166)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w83)
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w83)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w166 w83)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w83)
                        )
                        (.refl w1)
                        )
                        (.refl w83)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w168)
                        )
                        (.mul
                        (.refl w168)
                        (.symm
                        (.deep w169)
                        )
                        )
                        )
                        (.mul
                        (.refl w168)
                        (.symm
                        (.mul_self w167)
                        )
                        )
                        )
                        (.symm
                        (.assoc w168 w167 w167)
                        )
                        )
                        (.mul
                        (.inv_mul w167)
                        (.refl w167)
                        )
                        )
                        (.one_mul w167)
                        )
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w168)
                        )
                        (.mul
                        (.refl w168)
                        (.symm
                        (.deep w169)
                        )
                        )
                        )
                        (.mul
                        (.refl w168)
                        (.symm
                        (.mul_self w167)
                        )
                        )
                        )
                        (.symm
                        (.assoc w168 w167 w167)
                        )
                        )
                        (.mul
                        (.inv_mul w167)
                        (.refl w167)
                        )
                        )
                        (.one_mul w167)
                        )
                        )
                        (.deep w266)
                        )
                        (.mul_one w167)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w168)
                        )
                        (.mul
                        (.refl w168)
                        (.symm
                        (.deep w169)
                        )
                        )
                        )
                        (.mul
                        (.refl w168)
                        (.symm
                        (.mul_self w167)
                        )
                        )
                        )
                        (.symm
                        (.assoc w168 w167 w167)
                        )
                        )
                        (.mul
                        (.inv_mul w167)
                        (.refl w167)
                        )
                      )
                      (.one_mul w167)
                    )
                  )
                )
                (.comm
                  (.comm
                    (.comm
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
                      (.refl w83)
                    )
                    (.refl w83)
                  )
                  (.refl w1)
                )
              )
            )
          )
          (.trans
            (.trans
              (.trans
                (.symm
                  (.assoc w259 w167 w257)
                )
                (.mul
                  (.swap w259 w167)
                  (.refl w257)
                )
              )
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w167)
                      (.refl w259)
                    )
                    (.deep w267)
                  )
                  (.mul_one w268)
                )
                (.refl w257)
              )
            )
            (.assoc w167 w259 w257)
          )
        )
        (.mul
          (.refl w167)
          (.trans
            (.swap w259 w257)
            (.trans
              (.mul
                (.mul
                  (.refl w257)
                  (.refl w259)
                )
                (.deep w269)
              )
              (.mul_one w270)
            )
          )
        )
      )
    )
  )
  (.jacobi w83 w1 w165)
)

private def rowFactors1 : List CWord :=
  [ w167, w257, w259 ]

private theorem rowTrace1_checked : rowTrace1.check = true := by decide

private theorem rowTrace1_sound :
    eval dmModel.val rowTrace1.lhs = eval dmModel.val rowTrace1.rhs :=
  Deriv.sound dmModel rowTrace1 rowTrace1_checked

private theorem rowTrace1_lhs :
    rowTrace1.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors1 := by decide

private theorem rowTrace1_rhs : rowTrace1.rhs = (.one : CWord) := by decide

private theorem rowTrace1_kill : evalList dmModel rowFactors1 = 1 := by
  calc
    evalList dmModel rowFactors1 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors1) :=
      (eval_rightProduct dmModel rowFactors1).symm
    _ = eval dmModel.val rowTrace1.lhs := by rw [rowTrace1_lhs]
    _ = eval dmModel.val rowTrace1.rhs := rowTrace1_sound
    _ = 1 := by rw [rowTrace1_rhs]; rfl

/- Row 2: source relation 250, shape `jacobi`. -/
def rowTrace2 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.comm
                (.refl w1)
                (.refl w0)
              )
              (.sq
                (.sq
                  (.refl w1)
                )
              )
            )
            (.comm
              (.comm
                (.refl w0)
                (.sq
                  (.sq
                    (.refl w1)
                  )
                )
              )
              (.refl w1)
            )
          )
          (.comm
            (.comm
              (.sq
                (.sq
                  (.refl w1)
                )
              )
              (.refl w1)
            )
            (.refl w0)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w272)
              (.refl w274)
            )
            (.refl w276)
          )
          (.trans
            (.assoc w272 w274 w276)
            (.mul
              (.refl w272)
              (.refl w277)
            )
          )
        )
      )
      (.trans
        (.mul
          (.refl w272)
          (.mul
            (.refl w274)
            (.refl w276)
          )
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.trans
                  (.comm
                    (.refl w1)
                    (.refl w0)
                  )
                  (.symm
                    (.inv_comm w0 w1)
                  )
                )
                (.sq
                  (.sq
                    (.refl w1)
                  )
                )
              )
              (.comm_inv_left w30 w38)
            )
            (.trans
              (.mul
                (.trans
                  (.inv
                    (.comm
                      (.comm
                        (.refl w0)
                        (.refl w1)
                      )
                      (.sq
                        (.sq
                        (.refl w1)
                        )
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w279)
                        )
                        (.mul
                        (.refl w279)
                        (.symm
                        (.deep w280)
                        )
                        )
                        )
                        (.mul
                        (.refl w279)
                        (.symm
                        (.mul_self w278)
                        )
                        )
                        )
                        (.symm
                        (.assoc w279 w278 w278)
                        )
                      )
                      (.mul
                        (.inv_mul w278)
                        (.refl w278)
                      )
                    )
                    (.one_mul w278)
                  )
                )
                (.deep w282)
              )
              (.mul_one w278)
            )
          )
          (.mul
            (.comm
              (.comm
                (.refl w0)
                (.sq
                  (.sq
                    (.refl w1)
                  )
                )
              )
              (.refl w1)
            )
            (.trans
              (.trans
                (.comm
                  (.trans
                    (.comm
                      (.sq
                        (.sq
                        (.refl w1)
                        )
                      )
                      (.refl w1)
                    )
                    (.symm
                      (.inv_comm w1 w38)
                    )
                  )
                  (.refl w0)
                )
                (.symm
                  (.inv_comm w0 w284)
                )
              )
              (.trans
                (.inv
                  (.trans
                    (.trans
                      (.comm
                        (.refl w0)
                        (.inv
                        (.comm
                        (.refl w1)
                        (.sq
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        )
                      )
                      (.comm_inv_right w0 w283)
                    )
                    (.trans
                      (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w0)
                        (.comm
                        (.refl w1)
                        (.sq
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w283 w0)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.refl w1)
                        (.sq
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        (.refl w0)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w286)
                        )
                        (.mul
                        (.refl w286)
                        (.symm
                        (.deep w287)
                        )
                        )
                        )
                        (.mul
                        (.refl w286)
                        (.symm
                        (.mul_self w285)
                        )
                        )
                        )
                        (.symm
                        (.assoc w286 w285 w285)
                        )
                        )
                        (.mul
                        (.inv_mul w285)
                        (.refl w285)
                        )
                        )
                        (.one_mul w285)
                        )
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w286)
                        )
                        (.mul
                        (.refl w286)
                        (.symm
                        (.deep w287)
                        )
                        )
                        )
                        (.mul
                        (.refl w286)
                        (.symm
                        (.mul_self w285)
                        )
                        )
                        )
                        (.symm
                        (.assoc w286 w285 w285)
                        )
                        )
                        (.mul
                        (.inv_mul w285)
                        (.refl w285)
                        )
                        )
                        (.one_mul w285)
                        )
                        )
                        (.deep w290)
                      )
                      (.mul_one w285)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.mul_one w286)
                        )
                        (.mul
                        (.refl w286)
                        (.symm
                        (.deep w287)
                        )
                        )
                        )
                        (.mul
                        (.refl w286)
                        (.symm
                        (.mul_self w285)
                        )
                        )
                      )
                      (.symm
                        (.assoc w286 w285 w285)
                      )
                    )
                    (.mul
                      (.inv_mul w285)
                      (.refl w285)
                    )
                  )
                  (.one_mul w285)
                )
              )
            )
          )
        )
      )
    )
  )
  (.jacobi w1 w0 w38)
)

private def rowFactors2 : List CWord :=
  [ w278, w274, w285 ]

private theorem rowTrace2_checked : rowTrace2.check = true := by decide

private theorem rowTrace2_sound :
    eval dmModel.val rowTrace2.lhs = eval dmModel.val rowTrace2.rhs :=
  Deriv.sound dmModel rowTrace2 rowTrace2_checked

private theorem rowTrace2_lhs :
    rowTrace2.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors2 := by decide

private theorem rowTrace2_rhs : rowTrace2.rhs = (.one : CWord) := by decide

private theorem rowTrace2_kill : evalList dmModel rowFactors2 = 1 := by
  calc
    evalList dmModel rowFactors2 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors2) :=
      (eval_rightProduct dmModel rowFactors2).symm
    _ = eval dmModel.val rowTrace2.lhs := by rw [rowTrace2_lhs]
    _ = eval dmModel.val rowTrace2.rhs := rowTrace2_sound
    _ = 1 := by rw [rowTrace2_rhs]; rfl

/- Row 3: source relation 263, shape `jacobi`. -/
def rowTrace3 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.comm
                (.refl w1)
                (.refl w0)
              )
              (.comm
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
                (.refl w1)
              )
            )
            (.comm
              (.comm
                (.refl w0)
                (.comm
                  (.comm
                    (.refl w1)
                    (.refl w2)
                  )
                  (.refl w1)
                )
              )
              (.refl w1)
            )
          )
          (.comm
            (.comm
              (.comm
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
                (.refl w1)
              )
              (.refl w1)
            )
            (.refl w0)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w291)
              (.refl w293)
            )
            (.refl w295)
          )
          (.trans
            (.assoc w291 w293 w295)
            (.mul
              (.refl w291)
              (.refl w296)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w291)
              (.mul
                (.refl w293)
                (.refl w295)
              )
            )
            (.mul
              (.trans
                (.trans
                  (.comm
                    (.trans
                      (.comm
                        (.refl w1)
                        (.refl w0)
                      )
                      (.symm
                        (.inv_comm w0 w1)
                      )
                    )
                    (.comm
                      (.comm
                        (.refl w1)
                        (.refl w2)
                      )
                      (.refl w1)
                    )
                  )
                  (.symm
                    (.inv_comm w46 w281)
                  )
                )
                (.trans
                  (.inv
                    (.trans
                      (.trans
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.inv
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w46 w30)
                      )
                      (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w298)
                        )
                        (.mul
                        (.refl w298)
                        (.symm
                        (.deep w299)
                        )
                        )
                        )
                        (.mul
                        (.refl w298)
                        (.symm
                        (.mul_self w297)
                        )
                        )
                        )
                        (.symm
                        (.assoc w298 w297 w297)
                        )
                        )
                        (.mul
                        (.inv_mul w297)
                        (.refl w297)
                        )
                        )
                        (.one_mul w297)
                        )
                        )
                        (.deep w300)
                        )
                        (.mul_one w297)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w298)
                        )
                        (.mul
                        (.refl w298)
                        (.symm
                        (.deep w299)
                        )
                        )
                        )
                        (.mul
                        (.refl w298)
                        (.symm
                        (.mul_self w297)
                        )
                        )
                        )
                        (.symm
                        (.assoc w298 w297 w297)
                        )
                      )
                      (.mul
                        (.inv_mul w297)
                        (.refl w297)
                      )
                    )
                    (.one_mul w297)
                  )
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.comm
                      (.trans
                        (.comm
                        (.refl w0)
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w46 w0)
                        )
                      )
                      (.refl w1)
                    )
                    (.symm
                      (.inv_comm w1 w302)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w1 w301)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w301 w1)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.refl w0)
                        )
                        (.refl w1)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w304)
                        )
                        (.mul
                        (.refl w304)
                        (.symm
                        (.deep w305)
                        )
                        )
                        )
                        (.mul
                        (.refl w304)
                        (.symm
                        (.mul_self w303)
                        )
                        )
                        )
                        (.symm
                        (.assoc w304 w303 w303)
                        )
                        )
                        (.mul
                        (.inv_mul w303)
                        (.refl w303)
                        )
                        )
                        (.one_mul w303)
                        )
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w304)
                        )
                        (.mul
                        (.refl w304)
                        (.symm
                        (.deep w305)
                        )
                        )
                        )
                        (.mul
                        (.refl w304)
                        (.symm
                        (.mul_self w303)
                        )
                        )
                        )
                        (.symm
                        (.assoc w304 w303 w303)
                        )
                        )
                        (.mul
                        (.inv_mul w303)
                        (.refl w303)
                        )
                        )
                        (.one_mul w303)
                        )
                        )
                        (.deep w308)
                        )
                        (.mul_one w303)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w304)
                        )
                        (.mul
                        (.refl w304)
                        (.symm
                        (.deep w305)
                        )
                        )
                        )
                        (.mul
                        (.refl w304)
                        (.symm
                        (.mul_self w303)
                        )
                        )
                        )
                        (.symm
                        (.assoc w304 w303 w303)
                        )
                        )
                        (.mul
                        (.inv_mul w303)
                        (.refl w303)
                        )
                      )
                      (.one_mul w303)
                    )
                  )
                )
                (.comm
                  (.comm
                    (.comm
                      (.comm
                        (.refl w1)
                        (.refl w2)
                      )
                      (.refl w1)
                    )
                    (.refl w1)
                  )
                  (.refl w0)
                )
              )
            )
          )
          (.trans
            (.trans
              (.trans
                (.symm
                  (.assoc w297 w303 w295)
                )
                (.mul
                  (.swap w297 w303)
                  (.refl w295)
                )
              )
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w303)
                      (.refl w297)
                    )
                    (.deep w309)
                  )
                  (.mul_one w310)
                )
                (.refl w295)
              )
            )
            (.assoc w303 w297 w295)
          )
        )
        (.mul
          (.refl w303)
          (.trans
            (.swap w297 w295)
            (.trans
              (.mul
                (.mul
                  (.refl w295)
                  (.refl w297)
                )
                (.deep w311)
              )
              (.mul_one w312)
            )
          )
        )
      )
    )
  )
  (.jacobi w1 w0 w46)
)

private def rowFactors3 : List CWord :=
  [ w303, w295, w297 ]

private theorem rowTrace3_checked : rowTrace3.check = true := by decide

private theorem rowTrace3_sound :
    eval dmModel.val rowTrace3.lhs = eval dmModel.val rowTrace3.rhs :=
  Deriv.sound dmModel rowTrace3 rowTrace3_checked

private theorem rowTrace3_lhs :
    rowTrace3.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors3 := by decide

private theorem rowTrace3_rhs : rowTrace3.rhs = (.one : CWord) := by decide

private theorem rowTrace3_kill : evalList dmModel rowFactors3 = 1 := by
  calc
    evalList dmModel rowFactors3 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors3) :=
      (eval_rightProduct dmModel rowFactors3).symm
    _ = eval dmModel.val rowTrace3.lhs := by rw [rowTrace3_lhs]
    _ = eval dmModel.val rowTrace3.rhs := rowTrace3_sound
    _ = 1 := by rw [rowTrace3_rhs]; rfl

/- Row 4: source relation 289, shape `jacobi`. -/
def rowTrace4 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.comm
                (.refl w1)
                (.refl w0)
              )
              (.sq
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
              )
            )
            (.comm
              (.comm
                (.refl w0)
                (.sq
                  (.comm
                    (.refl w1)
                    (.refl w2)
                  )
                )
              )
              (.refl w1)
            )
          )
          (.comm
            (.comm
              (.sq
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
              )
              (.refl w1)
            )
            (.refl w0)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w313)
              (.refl w315)
            )
            (.refl w317)
          )
          (.trans
            (.assoc w313 w315 w317)
            (.mul
              (.refl w313)
              (.refl w318)
            )
          )
        )
      )
      (.trans
        (.mul
          (.refl w313)
          (.mul
            (.refl w315)
            (.refl w317)
          )
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.trans
                  (.comm
                    (.refl w1)
                    (.refl w0)
                  )
                  (.symm
                    (.inv_comm w0 w1)
                  )
                )
                (.sq
                  (.comm
                    (.refl w1)
                    (.refl w2)
                  )
                )
              )
              (.comm_inv_left w30 w91)
            )
            (.trans
              (.mul
                (.trans
                  (.inv
                    (.comm
                      (.comm
                        (.refl w0)
                        (.refl w1)
                      )
                      (.sq
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w98)
                        )
                        (.mul
                        (.refl w98)
                        (.symm
                        (.deep w99)
                        )
                        )
                        )
                        (.mul
                        (.refl w98)
                        (.symm
                        (.mul_self w97)
                        )
                        )
                        )
                        (.symm
                        (.assoc w98 w97 w97)
                        )
                      )
                      (.mul
                        (.inv_mul w97)
                        (.refl w97)
                      )
                    )
                    (.one_mul w97)
                  )
                )
                (.deep w319)
              )
              (.mul_one w97)
            )
          )
          (.mul
            (.comm
              (.comm
                (.refl w0)
                (.sq
                  (.comm
                    (.refl w1)
                    (.refl w2)
                  )
                )
              )
              (.refl w1)
            )
            (.trans
              (.trans
                (.comm
                  (.trans
                    (.comm
                      (.sq
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                      )
                      (.refl w1)
                    )
                    (.symm
                      (.inv_comm w1 w91)
                    )
                  )
                  (.refl w0)
                )
                (.symm
                  (.inv_comm w0 w321)
                )
              )
              (.trans
                (.inv
                  (.trans
                    (.trans
                      (.comm
                        (.refl w0)
                        (.inv
                        (.comm
                        (.refl w1)
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                      )
                      (.comm_inv_right w0 w320)
                    )
                    (.trans
                      (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w0)
                        (.comm
                        (.refl w1)
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w320 w0)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.refl w1)
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.refl w0)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w323)
                        )
                        (.mul
                        (.refl w323)
                        (.symm
                        (.deep w324)
                        )
                        )
                        )
                        (.mul
                        (.refl w323)
                        (.symm
                        (.mul_self w322)
                        )
                        )
                        )
                        (.symm
                        (.assoc w323 w322 w322)
                        )
                        )
                        (.mul
                        (.inv_mul w322)
                        (.refl w322)
                        )
                        )
                        (.one_mul w322)
                        )
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w323)
                        )
                        (.mul
                        (.refl w323)
                        (.symm
                        (.deep w324)
                        )
                        )
                        )
                        (.mul
                        (.refl w323)
                        (.symm
                        (.mul_self w322)
                        )
                        )
                        )
                        (.symm
                        (.assoc w323 w322 w322)
                        )
                        )
                        (.mul
                        (.inv_mul w322)
                        (.refl w322)
                        )
                        )
                        (.one_mul w322)
                        )
                        )
                        (.deep w327)
                      )
                      (.mul_one w322)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.mul_one w323)
                        )
                        (.mul
                        (.refl w323)
                        (.symm
                        (.deep w324)
                        )
                        )
                        )
                        (.mul
                        (.refl w323)
                        (.symm
                        (.mul_self w322)
                        )
                        )
                      )
                      (.symm
                        (.assoc w323 w322 w322)
                      )
                    )
                    (.mul
                      (.inv_mul w322)
                      (.refl w322)
                    )
                  )
                  (.one_mul w322)
                )
              )
            )
          )
        )
      )
    )
  )
  (.jacobi w1 w0 w91)
)

private def rowFactors4 : List CWord :=
  [ w97, w315, w322 ]

private theorem rowTrace4_checked : rowTrace4.check = true := by decide

private theorem rowTrace4_sound :
    eval dmModel.val rowTrace4.lhs = eval dmModel.val rowTrace4.rhs :=
  Deriv.sound dmModel rowTrace4 rowTrace4_checked

private theorem rowTrace4_lhs :
    rowTrace4.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors4 := by decide

private theorem rowTrace4_rhs : rowTrace4.rhs = (.one : CWord) := by decide

private theorem rowTrace4_kill : evalList dmModel rowFactors4 = 1 := by
  calc
    evalList dmModel rowFactors4 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors4) :=
      (eval_rightProduct dmModel rowFactors4).symm
    _ = eval dmModel.val rowTrace4.lhs := by rw [rowTrace4_lhs]
    _ = eval dmModel.val rowTrace4.rhs := rowTrace4_sound
    _ = 1 := by rw [rowTrace4_rhs]; rfl

/- Row 5: source relation 715, shape `jacobi`. -/
def rowTrace5 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.comm
                (.refl w1)
                (.sq
                  (.refl w83)
                )
              )
              (.comm
                (.refl w1)
                (.refl w83)
              )
            )
            (.comm
              (.comm
                (.sq
                  (.refl w83)
                )
                (.comm
                  (.refl w1)
                  (.refl w83)
                )
              )
              (.refl w1)
            )
          )
          (.comm
            (.comm
              (.comm
                (.refl w1)
                (.refl w83)
              )
              (.refl w1)
            )
            (.sq
              (.refl w83)
            )
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w330)
              (.refl w332)
            )
            (.refl w333)
          )
          (.trans
            (.assoc w330 w332 w333)
            (.mul
              (.refl w330)
              (.refl w334)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.trans
              (.mul
                (.refl w330)
                (.mul
                  (.refl w332)
                  (.refl w333)
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.comm
                      (.comm
                        (.refl w1)
                        (.sq
                        (.refl w83)
                        )
                      )
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
                    )
                    (.symm
                      (.inv_comm w155 w329)
                    )
                  )
                  (.trans
                    (.inv
                      (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w83)
                        )
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w336)
                        )
                        (.mul
                        (.refl w336)
                        (.symm
                        (.deep w337)
                        )
                        )
                        )
                        (.mul
                        (.refl w336)
                        (.symm
                        (.mul_self w335)
                        )
                        )
                        )
                        (.symm
                        (.assoc w336 w335 w335)
                        )
                        )
                        (.mul
                        (.inv_mul w335)
                        (.refl w335)
                        )
                      )
                      (.one_mul w335)
                    )
                  )
                )
                (.mul
                  (.trans
                    (.trans
                      (.comm
                        (.trans
                        (.comm
                        (.sq
                        (.refl w83)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        (.symm
                        (.inv_comm w155 w328)
                        )
                        )
                        (.refl w1)
                      )
                      (.symm
                        (.inv_comm w1 w339)
                      )
                    )
                    (.trans
                      (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.inv
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.sq
                        (.refl w83)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w1 w338)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.sq
                        (.refl w83)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w338 w1)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.sq
                        (.refl w83)
                        )
                        )
                        (.refl w1)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w341)
                        )
                        (.mul
                        (.refl w341)
                        (.symm
                        (.deep w342)
                        )
                        )
                        )
                        (.mul
                        (.refl w341)
                        (.symm
                        (.mul_self w340)
                        )
                        )
                        )
                        (.symm
                        (.assoc w341 w340 w340)
                        )
                        )
                        (.mul
                        (.inv_mul w340)
                        (.refl w340)
                        )
                        )
                        (.one_mul w340)
                        )
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w341)
                        )
                        (.mul
                        (.refl w341)
                        (.symm
                        (.deep w342)
                        )
                        )
                        )
                        (.mul
                        (.refl w341)
                        (.symm
                        (.mul_self w340)
                        )
                        )
                        )
                        (.symm
                        (.assoc w341 w340 w340)
                        )
                        )
                        (.mul
                        (.inv_mul w340)
                        (.refl w340)
                        )
                        )
                        (.one_mul w340)
                        )
                        )
                        (.deep w345)
                        )
                        (.mul_one w340)
                        )
                        )
                      )
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w341)
                        )
                        (.mul
                        (.refl w341)
                        (.symm
                        (.deep w342)
                        )
                        )
                        )
                        (.mul
                        (.refl w341)
                        (.symm
                        (.mul_self w340)
                        )
                        )
                        )
                        (.symm
                        (.assoc w341 w340 w340)
                        )
                        )
                        (.mul
                        (.inv_mul w340)
                        (.refl w340)
                        )
                        )
                        (.one_mul w340)
                      )
                    )
                  )
                  (.comm
                    (.comm
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
                      (.refl w1)
                    )
                    (.sq
                      (.refl w83)
                    )
                  )
                )
              )
            )
            (.trans
              (.trans
                (.trans
                  (.symm
                    (.assoc w335 w340 w333)
                  )
                  (.mul
                    (.swap w335 w340)
                    (.refl w333)
                  )
                )
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w340)
                        (.refl w335)
                      )
                      (.deep w346)
                    )
                    (.mul_one w347)
                  )
                  (.refl w333)
                )
              )
              (.assoc w340 w335 w333)
            )
          )
          (.mul
            (.refl w340)
            (.trans
              (.swap w335 w333)
              (.trans
                (.mul
                  (.mul
                    (.refl w333)
                    (.refl w335)
                  )
                  (.deep w348)
                )
                (.mul_one w349)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w340 w333 w335)
              )
              (.mul
                (.swap w340 w333)
                (.refl w335)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w333)
                    (.refl w340)
                  )
                  (.deep w350)
                )
                (.mul_one w351)
              )
              (.refl w335)
            )
          )
          (.assoc w333 w340 w335)
        )
      )
    )
  )
  (.jacobi w1 w328 w155)
)

private def rowFactors5 : List CWord :=
  [ w333, w340, w335 ]

private theorem rowTrace5_checked : rowTrace5.check = true := by decide

private theorem rowTrace5_sound :
    eval dmModel.val rowTrace5.lhs = eval dmModel.val rowTrace5.rhs :=
  Deriv.sound dmModel rowTrace5 rowTrace5_checked

private theorem rowTrace5_lhs :
    rowTrace5.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors5 := by decide

private theorem rowTrace5_rhs : rowTrace5.rhs = (.one : CWord) := by decide

private theorem rowTrace5_kill : evalList dmModel rowFactors5 = 1 := by
  calc
    evalList dmModel rowFactors5 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors5) :=
      (eval_rightProduct dmModel rowFactors5).symm
    _ = eval dmModel.val rowTrace5.lhs := by rw [rowTrace5_lhs]
    _ = eval dmModel.val rowTrace5.rhs := rowTrace5_sound
    _ = 1 := by rw [rowTrace5_rhs]; rfl

/- Row 6: source relation 822, shape `jacobi`. -/
def rowTrace6 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.comm
                (.refl w2)
                (.comm
                  (.refl w83)
                  (.refl w2)
                )
              )
              (.sq
                (.refl w1)
              )
            )
            (.comm
              (.comm
                (.comm
                  (.refl w83)
                  (.refl w2)
                )
                (.sq
                  (.refl w1)
                )
              )
              (.refl w2)
            )
          )
          (.comm
            (.comm
              (.sq
                (.refl w1)
              )
              (.refl w2)
            )
            (.comm
              (.refl w83)
              (.refl w2)
            )
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w353)
              (.refl w355)
            )
            (.refl w357)
          )
          (.trans
            (.assoc w353 w355 w357)
            (.mul
              (.refl w353)
              (.refl w358)
            )
          )
        )
      )
      (.trans
        (.mul
          (.refl w353)
          (.mul
            (.refl w355)
            (.refl w357)
          )
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.trans
                  (.comm
                    (.refl w2)
                    (.comm
                      (.refl w83)
                      (.refl w2)
                    )
                  )
                  (.symm
                    (.inv_comm w90 w2)
                  )
                )
                (.sq
                  (.refl w1)
                )
              )
              (.comm_inv_left w359 w37)
            )
            (.trans
              (.mul
                (.trans
                  (.inv
                    (.comm
                      (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        (.refl w2)
                      )
                      (.sq
                        (.refl w1)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w361)
                        )
                        (.mul
                        (.refl w361)
                        (.symm
                        (.deep w362)
                        )
                        )
                        )
                        (.mul
                        (.refl w361)
                        (.symm
                        (.mul_self w360)
                        )
                        )
                        )
                        (.symm
                        (.assoc w361 w360 w360)
                        )
                      )
                      (.mul
                        (.inv_mul w360)
                        (.refl w360)
                      )
                    )
                    (.one_mul w360)
                  )
                )
                (.deep w364)
              )
              (.mul_one w360)
            )
          )
          (.mul
            (.comm
              (.comm
                (.comm
                  (.refl w83)
                  (.refl w2)
                )
                (.sq
                  (.refl w1)
                )
              )
              (.refl w2)
            )
            (.trans
              (.trans
                (.comm
                  (.trans
                    (.comm
                      (.sq
                        (.refl w1)
                      )
                      (.refl w2)
                    )
                    (.symm
                      (.inv_comm w2 w37)
                    )
                  )
                  (.comm
                    (.refl w83)
                    (.refl w2)
                  )
                )
                (.symm
                  (.inv_comm w90 w85)
                )
              )
              (.trans
                (.inv
                  (.trans
                    (.trans
                      (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        (.inv
                        (.comm
                        (.refl w2)
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                      )
                      (.comm_inv_right w90 w84)
                    )
                    (.trans
                      (.mul
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        (.comm
                        (.refl w2)
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w366)
                        )
                        (.mul
                        (.refl w366)
                        (.symm
                        (.deep w367)
                        )
                        )
                        )
                        (.mul
                        (.refl w366)
                        (.symm
                        (.mul_self w365)
                        )
                        )
                        )
                        (.symm
                        (.assoc w366 w365 w365)
                        )
                        )
                        (.mul
                        (.inv_mul w365)
                        (.refl w365)
                        )
                        )
                        (.one_mul w365)
                        )
                        )
                        (.deep w368)
                      )
                      (.mul_one w365)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.mul_one w366)
                        )
                        (.mul
                        (.refl w366)
                        (.symm
                        (.deep w367)
                        )
                        )
                        )
                        (.mul
                        (.refl w366)
                        (.symm
                        (.mul_self w365)
                        )
                        )
                      )
                      (.symm
                        (.assoc w366 w365 w365)
                      )
                    )
                    (.mul
                      (.inv_mul w365)
                      (.refl w365)
                    )
                  )
                  (.one_mul w365)
                )
              )
            )
          )
        )
      )
    )
  )
  (.jacobi w2 w90 w37)
)

private def rowFactors6 : List CWord :=
  [ w360, w355, w365 ]

private theorem rowTrace6_checked : rowTrace6.check = true := by decide

private theorem rowTrace6_sound :
    eval dmModel.val rowTrace6.lhs = eval dmModel.val rowTrace6.rhs :=
  Deriv.sound dmModel rowTrace6 rowTrace6_checked

private theorem rowTrace6_lhs :
    rowTrace6.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors6 := by decide

private theorem rowTrace6_rhs : rowTrace6.rhs = (.one : CWord) := by decide

private theorem rowTrace6_kill : evalList dmModel rowFactors6 = 1 := by
  calc
    evalList dmModel rowFactors6 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors6) :=
      (eval_rightProduct dmModel rowFactors6).symm
    _ = eval dmModel.val rowTrace6.lhs := by rw [rowTrace6_lhs]
    _ = eval dmModel.val rowTrace6.rhs := rowTrace6_sound
    _ = 1 := by rw [rowTrace6_rhs]; rfl

/- Row 7: source relation 831, shape `jacobi`. -/
def rowTrace7 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.comm
                (.refl w2)
                (.sq
                  (.refl w0)
                )
              )
              (.sq
                (.refl w1)
              )
            )
            (.comm
              (.comm
                (.sq
                  (.refl w0)
                )
                (.sq
                  (.refl w1)
                )
              )
              (.refl w2)
            )
          )
          (.comm
            (.comm
              (.sq
                (.refl w1)
              )
              (.refl w2)
            )
            (.sq
              (.refl w0)
            )
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w369)
              (.refl w371)
            )
            (.refl w372)
          )
          (.trans
            (.assoc w369 w371 w372)
            (.mul
              (.refl w369)
              (.refl w373)
            )
          )
        )
      )
      (.trans
        (.trans
          (.mul
            (.refl w369)
            (.mul
              (.refl w371)
              (.refl w372)
            )
          )
          (.mul
            (.comm
              (.comm
                (.refl w2)
                (.sq
                  (.refl w0)
                )
              )
              (.sq
                (.refl w1)
              )
            )
            (.mul
              (.comm
                (.comm
                  (.sq
                    (.refl w0)
                  )
                  (.sq
                    (.refl w1)
                  )
                )
                (.refl w2)
              )
              (.trans
                (.trans
                  (.comm
                    (.trans
                      (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.refl w2)
                      )
                      (.symm
                        (.inv_comm w2 w37)
                      )
                    )
                    (.sq
                      (.refl w0)
                    )
                  )
                  (.comm_inv_left w84 w170)
                )
                (.trans
                  (.mul
                    (.trans
                      (.inv
                        (.comm
                        (.comm
                        (.refl w2)
                        (.sq
                        (.refl w1)
                        )
                        )
                        (.sq
                        (.refl w0)
                        )
                        )
                      )
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w375)
                        )
                        (.mul
                        (.refl w375)
                        (.symm
                        (.deep w376)
                        )
                        )
                        )
                        (.mul
                        (.refl w375)
                        (.symm
                        (.mul_self w374)
                        )
                        )
                        )
                        (.symm
                        (.assoc w375 w374 w374)
                        )
                        )
                        (.mul
                        (.inv_mul w374)
                        (.refl w374)
                        )
                        )
                        (.one_mul w374)
                      )
                    )
                    (.deep w377)
                  )
                  (.mul_one w374)
                )
              )
            )
          )
        )
        (.mul
          (.refl w369)
          (.trans
            (.swap w371 w374)
            (.trans
              (.mul
                (.mul
                  (.refl w374)
                  (.refl w371)
                )
                (.deep w378)
              )
              (.mul_one w379)
            )
          )
        )
      )
    )
  )
  (.jacobi w2 w170 w37)
)

private def rowFactors7 : List CWord :=
  [ w369, w374, w371 ]

private theorem rowTrace7_checked : rowTrace7.check = true := by decide

private theorem rowTrace7_sound :
    eval dmModel.val rowTrace7.lhs = eval dmModel.val rowTrace7.rhs :=
  Deriv.sound dmModel rowTrace7 rowTrace7_checked

private theorem rowTrace7_lhs :
    rowTrace7.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors7 := by decide

private theorem rowTrace7_rhs : rowTrace7.rhs = (.one : CWord) := by decide

private theorem rowTrace7_kill : evalList dmModel rowFactors7 = 1 := by
  calc
    evalList dmModel rowFactors7 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors7) :=
      (eval_rightProduct dmModel rowFactors7).symm
    _ = eval dmModel.val rowTrace7.lhs := by rw [rowTrace7_lhs]
    _ = eval dmModel.val rowTrace7.rhs := rowTrace7_sound
    _ = 1 := by rw [rowTrace7_rhs]; rfl

/- Row 8: source relation 840, shape `jacobi`. -/
def rowTrace8 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.comm
                (.refl w2)
                (.comm
                  (.refl w0)
                  (.refl w1)
                )
              )
              (.sq
                (.refl w1)
              )
            )
            (.comm
              (.comm
                (.comm
                  (.refl w0)
                  (.refl w1)
                )
                (.sq
                  (.refl w1)
                )
              )
              (.refl w2)
            )
          )
          (.comm
            (.comm
              (.sq
                (.refl w1)
              )
              (.refl w2)
            )
            (.comm
              (.refl w0)
              (.refl w1)
            )
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w381)
              (.refl w383)
            )
            (.refl w384)
          )
          (.trans
            (.assoc w381 w383 w384)
            (.mul
              (.refl w381)
              (.refl w385)
            )
          )
        )
      )
      (.trans
        (.mul
          (.refl w381)
          (.mul
            (.refl w383)
            (.refl w384)
          )
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.trans
                  (.comm
                    (.refl w2)
                    (.comm
                      (.refl w0)
                      (.refl w1)
                    )
                  )
                  (.symm
                    (.inv_comm w30 w2)
                  )
                )
                (.sq
                  (.refl w1)
                )
              )
              (.comm_inv_left w386 w37)
            )
            (.trans
              (.mul
                (.trans
                  (.inv
                    (.comm
                      (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w2)
                      )
                      (.sq
                        (.refl w1)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w388)
                        )
                        (.mul
                        (.refl w388)
                        (.symm
                        (.deep w389)
                        )
                        )
                        )
                        (.mul
                        (.refl w388)
                        (.symm
                        (.mul_self w387)
                        )
                        )
                        )
                        (.symm
                        (.assoc w388 w387 w387)
                        )
                      )
                      (.mul
                        (.inv_mul w387)
                        (.refl w387)
                      )
                    )
                    (.one_mul w387)
                  )
                )
                (.deep w391)
              )
              (.mul_one w387)
            )
          )
          (.mul
            (.comm
              (.comm
                (.comm
                  (.refl w0)
                  (.refl w1)
                )
                (.sq
                  (.refl w1)
                )
              )
              (.refl w2)
            )
            (.trans
              (.trans
                (.comm
                  (.trans
                    (.comm
                      (.sq
                        (.refl w1)
                      )
                      (.refl w2)
                    )
                    (.symm
                      (.inv_comm w2 w37)
                    )
                  )
                  (.comm
                    (.refl w0)
                    (.refl w1)
                  )
                )
                (.symm
                  (.inv_comm w30 w85)
                )
              )
              (.trans
                (.inv
                  (.trans
                    (.trans
                      (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.inv
                        (.comm
                        (.refl w2)
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                      )
                      (.comm_inv_right w30 w84)
                    )
                    (.trans
                      (.mul
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.comm
                        (.refl w2)
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w393)
                        )
                        (.mul
                        (.refl w393)
                        (.symm
                        (.deep w394)
                        )
                        )
                        )
                        (.mul
                        (.refl w393)
                        (.symm
                        (.mul_self w392)
                        )
                        )
                        )
                        (.symm
                        (.assoc w393 w392 w392)
                        )
                        )
                        (.mul
                        (.inv_mul w392)
                        (.refl w392)
                        )
                        )
                        (.one_mul w392)
                        )
                        )
                        (.deep w395)
                      )
                      (.mul_one w392)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.mul_one w393)
                        )
                        (.mul
                        (.refl w393)
                        (.symm
                        (.deep w394)
                        )
                        )
                        )
                        (.mul
                        (.refl w393)
                        (.symm
                        (.mul_self w392)
                        )
                        )
                      )
                      (.symm
                        (.assoc w393 w392 w392)
                      )
                    )
                    (.mul
                      (.inv_mul w392)
                      (.refl w392)
                    )
                  )
                  (.one_mul w392)
                )
              )
            )
          )
        )
      )
    )
  )
  (.jacobi w2 w30 w37)
)

private def rowFactors8 : List CWord :=
  [ w387, w383, w392 ]

private theorem rowTrace8_checked : rowTrace8.check = true := by decide

private theorem rowTrace8_sound :
    eval dmModel.val rowTrace8.lhs = eval dmModel.val rowTrace8.rhs :=
  Deriv.sound dmModel rowTrace8 rowTrace8_checked

private theorem rowTrace8_lhs :
    rowTrace8.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors8 := by decide

private theorem rowTrace8_rhs : rowTrace8.rhs = (.one : CWord) := by decide

private theorem rowTrace8_kill : evalList dmModel rowFactors8 = 1 := by
  calc
    evalList dmModel rowFactors8 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors8) :=
      (eval_rightProduct dmModel rowFactors8).symm
    _ = eval dmModel.val rowTrace8.lhs := by rw [rowTrace8_lhs]
    _ = eval dmModel.val rowTrace8.rhs := rowTrace8_sound
    _ = 1 := by rw [rowTrace8_rhs]; rfl

/- Row 9: source relation 851, shape `jacobi`. -/
def rowTrace9 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.comm
                (.refl w2)
                (.sq
                  (.refl w1)
                )
              )
              (.comm
                (.refl w1)
                (.refl w2)
              )
            )
            (.comm
              (.comm
                (.sq
                  (.refl w1)
                )
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
              )
              (.refl w2)
            )
          )
          (.comm
            (.comm
              (.comm
                (.refl w1)
                (.refl w2)
              )
              (.refl w2)
            )
            (.sq
              (.refl w1)
            )
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w396)
              (.refl w398)
            )
            (.refl w400)
          )
          (.trans
            (.assoc w396 w398 w400)
            (.mul
              (.refl w396)
              (.refl w401)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.trans
              (.mul
                (.refl w396)
                (.mul
                  (.refl w398)
                  (.refl w400)
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.comm
                      (.comm
                        (.refl w2)
                        (.sq
                        (.refl w1)
                        )
                      )
                      (.comm
                        (.refl w1)
                        (.refl w2)
                      )
                    )
                    (.symm
                      (.inv_comm w3 w84)
                    )
                  )
                  (.trans
                    (.inv
                      (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.comm
                        (.refl w2)
                        (.sq
                        (.refl w1)
                        )
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w403)
                        )
                        (.mul
                        (.refl w403)
                        (.symm
                        (.deep w404)
                        )
                        )
                        )
                        (.mul
                        (.refl w403)
                        (.symm
                        (.mul_self w402)
                        )
                        )
                        )
                        (.symm
                        (.assoc w403 w402 w402)
                        )
                        )
                        (.mul
                        (.inv_mul w402)
                        (.refl w402)
                        )
                      )
                      (.one_mul w402)
                    )
                  )
                )
                (.mul
                  (.trans
                    (.trans
                      (.comm
                        (.trans
                        (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w3 w37)
                        )
                        )
                        (.refl w2)
                      )
                      (.symm
                        (.inv_comm w2 w406)
                      )
                    )
                    (.trans
                      (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w2)
                        (.inv
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w2 w405)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w2)
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w405 w2)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.sq
                        (.refl w1)
                        )
                        )
                        (.refl w2)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w408)
                        )
                        (.mul
                        (.refl w408)
                        (.symm
                        (.deep w409)
                        )
                        )
                        )
                        (.mul
                        (.refl w408)
                        (.symm
                        (.mul_self w407)
                        )
                        )
                        )
                        (.symm
                        (.assoc w408 w407 w407)
                        )
                        )
                        (.mul
                        (.inv_mul w407)
                        (.refl w407)
                        )
                        )
                        (.one_mul w407)
                        )
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w408)
                        )
                        (.mul
                        (.refl w408)
                        (.symm
                        (.deep w409)
                        )
                        )
                        )
                        (.mul
                        (.refl w408)
                        (.symm
                        (.mul_self w407)
                        )
                        )
                        )
                        (.symm
                        (.assoc w408 w407 w407)
                        )
                        )
                        (.mul
                        (.inv_mul w407)
                        (.refl w407)
                        )
                        )
                        (.one_mul w407)
                        )
                        )
                        (.deep w412)
                        )
                        (.mul_one w407)
                        )
                        )
                      )
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w408)
                        )
                        (.mul
                        (.refl w408)
                        (.symm
                        (.deep w409)
                        )
                        )
                        )
                        (.mul
                        (.refl w408)
                        (.symm
                        (.mul_self w407)
                        )
                        )
                        )
                        (.symm
                        (.assoc w408 w407 w407)
                        )
                        )
                        (.mul
                        (.inv_mul w407)
                        (.refl w407)
                        )
                        )
                        (.one_mul w407)
                      )
                    )
                  )
                  (.comm
                    (.comm
                      (.comm
                        (.refl w1)
                        (.refl w2)
                      )
                      (.refl w2)
                    )
                    (.sq
                      (.refl w1)
                    )
                  )
                )
              )
            )
            (.trans
              (.trans
                (.trans
                  (.symm
                    (.assoc w402 w407 w400)
                  )
                  (.mul
                    (.swap w402 w407)
                    (.refl w400)
                  )
                )
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w407)
                        (.refl w402)
                      )
                      (.deep w413)
                    )
                    (.mul_one w414)
                  )
                  (.refl w400)
                )
              )
              (.assoc w407 w402 w400)
            )
          )
          (.mul
            (.refl w407)
            (.trans
              (.swap w402 w400)
              (.trans
                (.mul
                  (.mul
                    (.refl w400)
                    (.refl w402)
                  )
                  (.deep w415)
                )
                (.mul_one w416)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w407 w400 w402)
              )
              (.mul
                (.swap w407 w400)
                (.refl w402)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w400)
                    (.refl w407)
                  )
                  (.deep w417)
                )
                (.mul_one w418)
              )
              (.refl w402)
            )
          )
          (.assoc w400 w407 w402)
        )
      )
    )
  )
  (.jacobi w2 w37 w3)
)

private def rowFactors9 : List CWord :=
  [ w400, w407, w402 ]

private theorem rowTrace9_checked : rowTrace9.check = true := by decide

private theorem rowTrace9_sound :
    eval dmModel.val rowTrace9.lhs = eval dmModel.val rowTrace9.rhs :=
  Deriv.sound dmModel rowTrace9 rowTrace9_checked

private theorem rowTrace9_lhs :
    rowTrace9.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors9 := by decide

private theorem rowTrace9_rhs : rowTrace9.rhs = (.one : CWord) := by decide

private theorem rowTrace9_kill : evalList dmModel rowFactors9 = 1 := by
  calc
    evalList dmModel rowFactors9 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors9) :=
      (eval_rightProduct dmModel rowFactors9).symm
    _ = eval dmModel.val rowTrace9.lhs := by rw [rowTrace9_lhs]
    _ = eval dmModel.val rowTrace9.rhs := rowTrace9_sound
    _ = 1 := by rw [rowTrace9_rhs]; rfl

/- Row 10: source relation 2905, shape `restrict`. -/
def rowTrace10 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.refl w83)
              )
              (.sq
                (.comm
                  (.refl w1)
                  (.refl w83)
                )
              )
            )
            (.sq
              (.comm
                (.refl w83)
                (.sq
                  (.comm
                    (.refl w1)
                    (.refl w83)
                  )
                )
              )
            )
          )
          (.comm
            (.comm
              (.refl w83)
              (.sq
                (.comm
                  (.refl w1)
                  (.refl w83)
                )
              )
            )
            (.refl w83)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w419)
              (.refl w420)
            )
            (.refl w421)
          )
          (.trans
            (.assoc w419 w420 w421)
            (.mul
              (.refl w419)
              (.refl w422)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w419)
              (.mul
                (.refl w420)
                (.refl w421)
              )
            )
            (.mul
              (.trans
                (.trans
                  (.comm
                    (.sq
                      (.refl w83)
                    )
                    (.sq
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
                    )
                  )
                  (.symm
                    (.inv_comm w233 w328)
                  )
                )
                (.trans
                  (.inv
                    (.comm
                      (.sq
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                      )
                      (.sq
                        (.refl w83)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w424)
                        )
                        (.mul
                        (.refl w424)
                        (.symm
                        (.deep w425)
                        )
                        )
                        )
                        (.mul
                        (.refl w424)
                        (.symm
                        (.mul_self w423)
                        )
                        )
                        )
                        (.symm
                        (.assoc w424 w423 w423)
                        )
                      )
                      (.mul
                        (.inv_mul w423)
                        (.refl w423)
                      )
                    )
                    (.one_mul w423)
                  )
                )
              )
              (.mul
                (.sq
                  (.comm
                    (.refl w83)
                    (.sq
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
                    )
                  )
                )
                (.comm
                  (.comm
                    (.refl w83)
                    (.sq
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
                    )
                  )
                  (.refl w83)
                )
              )
            )
          )
          (.mul
            (.refl w423)
            (.trans
              (.swap w420 w421)
              (.trans
                (.mul
                  (.mul
                    (.refl w421)
                    (.refl w420)
                  )
                  (.deep w426)
                )
                (.mul_one w427)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w423 w421 w420)
              )
              (.mul
                (.swap w423 w421)
                (.refl w420)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w421)
                    (.refl w423)
                  )
                  (.deep w428)
                )
                (.mul_one w429)
              )
              (.refl w420)
            )
          )
          (.assoc w421 w423 w420)
        )
      )
    )
  )
  (.trans
    (.trans
      (.trans
        (.mul
          (.mul
            (.trans
              (.comm
                (.symm
                  (.mul_self w83)
                )
                (.refl w233)
              )
              (.comm_mul_left w83 w83 w233)
            )
            (.symm
              (.mul_self w245)
            )
          )
          (.refl w421)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w245)
                      (.refl w421)
                    )
                    (.refl w245)
                  )
                  (.trans
                    (.assoc w245 w421 w245)
                    (.mul
                      (.refl w245)
                      (.refl w430)
                    )
                  )
                )
                (.mul
                  (.refl w245)
                  (.refl w245)
                )
              )
              (.trans
                (.assoc w245 w430 w431)
                (.mul
                  (.refl w245)
                  (.trans
                    (.assoc w421 w245 w431)
                    (.mul
                      (.refl w421)
                      (.refl w432)
                    )
                  )
                )
              )
            )
            (.refl w421)
          )
          (.trans
            (.assoc w245 w433 w421)
            (.mul
              (.refl w245)
              (.trans
                (.assoc w421 w432 w421)
                (.mul
                  (.refl w421)
                  (.trans
                    (.assoc w245 w431 w421)
                    (.mul
                      (.refl w245)
                      (.trans
                        (.assoc w245 w245 w421)
                        (.mul
                        (.refl w245)
                        (.refl w434)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.trans
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.refl w438)
                        (.mul
                        (.refl w245)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w421 w245 w435)
                        )
                        (.mul
                        (.swap w421 w245)
                        (.refl w435)
                        )
                        )
                        (.assoc w434 w439 w435)
                        )
                        (.assoc w245 w421 w440)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w245 w245 w441)
                        )
                        (.mul
                        (.mul_self w245)
                        (.refl w441)
                        )
                        )
                        )
                        (.mul
                        (.refl w420)
                        (.mul
                        (.refl w421)
                        (.mul
                        (.refl w439)
                        (.mul
                        (.refl w245)
                        (.trans
                        (.swap w245 w421)
                        (.assoc w421 w245 w442)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w420)
                        (.mul
                        (.refl w421)
                        (.mul
                        (.refl w439)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w245 w421 w443)
                        )
                        (.mul
                        (.swap w245 w421)
                        (.refl w443)
                        )
                        )
                        (.assoc w430 w442 w443)
                        )
                        (.assoc w421 w245 w444)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w420)
                        (.mul
                        (.refl w421)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w439 w421 w445)
                        )
                        (.mul
                        (.swap w439 w421)
                        (.refl w445)
                        )
                        )
                        (.assoc w446 w447 w445)
                        )
                        (.assoc w421 w439 w448)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w420)
                        (.trans
                        (.symm
                        (.assoc w421 w421 w449)
                        )
                        (.mul
                        (.mul_self w421)
                        (.refl w449)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w420)
                        (.mul
                        (.refl w450)
                        (.mul
                        (.refl w439)
                        (.mul
                        (.refl w447)
                        (.mul
                        (.refl w245)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w442 w245 w442)
                        )
                        (.mul
                        (.swap w442 w245)
                        (.refl w442)
                        )
                        )
                        (.assoc w443 w451 w442)
                        )
                        (.assoc w245 w442 w452)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w420)
                      (.mul
                        (.refl w450)
                        (.mul
                        (.refl w439)
                        (.mul
                        (.refl w447)
                        (.trans
                        (.symm
                        (.assoc w245 w245 w453)
                        )
                        (.mul
                        (.mul_self w245)
                        (.refl w453)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w420)
                    (.mul
                      (.refl w450)
                      (.mul
                        (.refl w439)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w447 w420 w453)
                        )
                        (.mul
                        (.swap w447 w420)
                        (.refl w453)
                        )
                        )
                        (.assoc w454 w455 w453)
                        )
                        (.assoc w420 w447 w456)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w420)
                  (.mul
                    (.refl w450)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w439 w420 w457)
                        )
                        (.mul
                        (.swap w439 w420)
                        (.refl w457)
                        )
                        )
                        (.assoc w458 w459 w457)
                      )
                      (.assoc w420 w439 w460)
                    )
                  )
                )
              )
              (.mul
                (.refl w420)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w450 w420 w461)
                      )
                      (.mul
                        (.swap w450 w420)
                        (.refl w461)
                      )
                    )
                    (.assoc w462 w463 w461)
                  )
                  (.assoc w420 w450 w464)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w420 w420 w465)
              )
              (.mul
                (.mul_self w420)
                (.refl w465)
              )
            )
          )
          (.mul
            (.refl w466)
            (.mul
              (.refl w450)
              (.mul
                (.refl w463)
                (.mul
                  (.refl w439)
                  (.mul
                    (.refl w459)
                    (.mul
                      (.refl w447)
                      (.mul
                        (.refl w455)
                        (.mul
                        (.refl w442)
                        (.trans
                        (.swap w451 w442)
                        (.assoc w442 w451 w467)
                        )
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
        (.mul
          (.refl w466)
          (.mul
            (.refl w450)
            (.mul
              (.refl w463)
              (.mul
                (.refl w439)
                (.mul
                  (.refl w459)
                  (.mul
                    (.refl w447)
                    (.mul
                      (.refl w455)
                      (.trans
                        (.symm
                        (.assoc w442 w442 w468)
                        )
                        (.mul
                        (.mul_self w442)
                        (.refl w468)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
    (.deep w477)
  )
)

private def rowFactors10 : List CWord :=
  [ w421, w423, w420 ]

private theorem rowTrace10_checked : rowTrace10.check = true := by decide

private theorem rowTrace10_sound :
    eval dmModel.val rowTrace10.lhs = eval dmModel.val rowTrace10.rhs :=
  Deriv.sound dmModel rowTrace10 rowTrace10_checked

private theorem rowTrace10_lhs :
    rowTrace10.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors10 := by decide

private theorem rowTrace10_rhs : rowTrace10.rhs = (.one : CWord) := by decide

private theorem rowTrace10_kill : evalList dmModel rowFactors10 = 1 := by
  calc
    evalList dmModel rowFactors10 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors10) :=
      (eval_rightProduct dmModel rowFactors10).symm
    _ = eval dmModel.val rowTrace10.lhs := by rw [rowTrace10_lhs]
    _ = eval dmModel.val rowTrace10.rhs := rowTrace10_sound
    _ = 1 := by rw [rowTrace10_rhs]; rfl

/- Row 11: source relation 2939, shape `restrict`. -/
def rowTrace11 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.refl w1)
              )
              (.comm
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
                (.refl w2)
              )
            )
            (.sq
              (.comm
                (.refl w1)
                (.comm
                  (.comm
                    (.refl w1)
                    (.refl w2)
                  )
                  (.refl w2)
                )
              )
            )
          )
          (.comm
            (.comm
              (.refl w1)
              (.comm
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
                (.refl w2)
              )
            )
            (.refl w1)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w478)
              (.refl w480)
            )
            (.refl w481)
          )
          (.trans
            (.assoc w478 w480 w481)
            (.mul
              (.refl w478)
              (.refl w482)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w478)
              (.mul
                (.refl w480)
                (.refl w481)
              )
            )
            (.mul
              (.trans
                (.trans
                  (.comm
                    (.sq
                      (.refl w1)
                    )
                    (.comm
                      (.comm
                        (.refl w1)
                        (.refl w2)
                      )
                      (.refl w2)
                    )
                  )
                  (.symm
                    (.inv_comm w399 w37)
                  )
                )
                (.trans
                  (.inv
                    (.comm
                      (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w2)
                      )
                      (.sq
                        (.refl w1)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w483)
                        )
                        (.mul
                        (.refl w483)
                        (.symm
                        (.deep w484)
                        )
                        )
                        )
                        (.mul
                        (.refl w483)
                        (.symm
                        (.mul_self w400)
                        )
                        )
                        )
                        (.symm
                        (.assoc w483 w400 w400)
                        )
                      )
                      (.mul
                        (.inv_mul w400)
                        (.refl w400)
                      )
                    )
                    (.one_mul w400)
                  )
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.sq
                      (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w399 w1)
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w485)
                    )
                  )
                  (.trans
                    (.inv
                      (.sq
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w487)
                        )
                        (.mul
                        (.refl w487)
                        (.symm
                        (.deep w488)
                        )
                        )
                        )
                        (.mul
                        (.refl w487)
                        (.symm
                        (.mul_self w486)
                        )
                        )
                        )
                        (.symm
                        (.assoc w487 w486 w486)
                        )
                        )
                        (.mul
                        (.inv_mul w486)
                        (.refl w486)
                        )
                      )
                      (.one_mul w486)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.comm
                      (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w399 w1)
                        )
                      )
                      (.refl w1)
                    )
                    (.symm
                      (.inv_comm w1 w489)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w1 w485)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w485 w1)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w491)
                        )
                        (.mul
                        (.refl w491)
                        (.symm
                        (.deep w492)
                        )
                        )
                        )
                        (.mul
                        (.refl w491)
                        (.symm
                        (.mul_self w490)
                        )
                        )
                        )
                        (.symm
                        (.assoc w491 w490 w490)
                        )
                        )
                        (.mul
                        (.inv_mul w490)
                        (.refl w490)
                        )
                        )
                        (.one_mul w490)
                        )
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w491)
                        )
                        (.mul
                        (.refl w491)
                        (.symm
                        (.deep w492)
                        )
                        )
                        )
                        (.mul
                        (.refl w491)
                        (.symm
                        (.mul_self w490)
                        )
                        )
                        )
                        (.symm
                        (.assoc w491 w490 w490)
                        )
                        )
                        (.mul
                        (.inv_mul w490)
                        (.refl w490)
                        )
                        )
                        (.one_mul w490)
                        )
                        )
                        (.deep w495)
                        )
                        (.mul_one w490)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w491)
                        )
                        (.mul
                        (.refl w491)
                        (.symm
                        (.deep w492)
                        )
                        )
                        )
                        (.mul
                        (.refl w491)
                        (.symm
                        (.mul_self w490)
                        )
                        )
                        )
                        (.symm
                        (.assoc w491 w490 w490)
                        )
                        )
                        (.mul
                        (.inv_mul w490)
                        (.refl w490)
                        )
                      )
                      (.one_mul w490)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w400)
            (.trans
              (.swap w486 w490)
              (.trans
                (.mul
                  (.mul
                    (.refl w490)
                    (.refl w486)
                  )
                  (.deep w496)
                )
                (.mul_one w497)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w400 w490 w486)
              )
              (.mul
                (.swap w400 w490)
                (.refl w486)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w490)
                    (.refl w400)
                  )
                  (.deep w498)
                )
                (.mul_one w499)
              )
              (.refl w486)
            )
          )
          (.assoc w490 w400 w486)
        )
      )
    )
  )
  (.trans
    (.trans
      (.trans
        (.mul
          (.mul
            (.trans
              (.comm
                (.symm
                  (.mul_self w1)
                )
                (.refl w399)
              )
              (.comm_mul_left w1 w1 w399)
            )
            (.symm
              (.mul_self w479)
            )
          )
          (.refl w481)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w479)
                      (.refl w481)
                    )
                    (.refl w479)
                  )
                  (.trans
                    (.assoc w479 w481 w479)
                    (.mul
                      (.refl w479)
                      (.refl w500)
                    )
                  )
                )
                (.mul
                  (.refl w479)
                  (.refl w479)
                )
              )
              (.trans
                (.assoc w479 w500 w501)
                (.mul
                  (.refl w479)
                  (.trans
                    (.assoc w481 w479 w501)
                    (.mul
                      (.refl w481)
                      (.refl w502)
                    )
                  )
                )
              )
            )
            (.refl w481)
          )
          (.trans
            (.assoc w479 w503 w481)
            (.mul
              (.refl w479)
              (.trans
                (.assoc w481 w502 w481)
                (.mul
                  (.refl w481)
                  (.trans
                    (.assoc w479 w501 w481)
                    (.mul
                      (.refl w479)
                      (.trans
                        (.assoc w479 w479 w481)
                        (.mul
                        (.refl w479)
                        (.refl w504)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.trans
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.refl w508)
                        (.mul
                        (.refl w479)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w481 w479 w505)
                        )
                        (.mul
                        (.swap w481 w479)
                        (.refl w505)
                        )
                        )
                        (.assoc w504 w509 w505)
                        )
                        (.assoc w479 w481 w510)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w479 w479 w511)
                        )
                        (.mul
                        (.mul_self w479)
                        (.refl w511)
                        )
                        )
                        )
                        (.mul
                        (.refl w480)
                        (.mul
                        (.refl w481)
                        (.mul
                        (.refl w509)
                        (.mul
                        (.refl w479)
                        (.trans
                        (.swap w479 w481)
                        (.assoc w481 w479 w512)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w480)
                        (.mul
                        (.refl w481)
                        (.mul
                        (.refl w509)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w479 w481 w513)
                        )
                        (.mul
                        (.swap w479 w481)
                        (.refl w513)
                        )
                        )
                        (.assoc w500 w512 w513)
                        )
                        (.assoc w481 w479 w514)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w480)
                        (.mul
                        (.refl w481)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w509 w481 w515)
                        )
                        (.mul
                        (.swap w509 w481)
                        (.refl w515)
                        )
                        )
                        (.assoc w516 w517 w515)
                        )
                        (.assoc w481 w509 w518)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w480)
                        (.trans
                        (.symm
                        (.assoc w481 w481 w519)
                        )
                        (.mul
                        (.mul_self w481)
                        (.refl w519)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w480)
                        (.mul
                        (.refl w520)
                        (.mul
                        (.refl w509)
                        (.mul
                        (.refl w517)
                        (.mul
                        (.refl w479)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w512 w479 w512)
                        )
                        (.mul
                        (.swap w512 w479)
                        (.refl w512)
                        )
                        )
                        (.assoc w513 w521 w512)
                        )
                        (.assoc w479 w512 w522)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w480)
                      (.mul
                        (.refl w520)
                        (.mul
                        (.refl w509)
                        (.mul
                        (.refl w517)
                        (.trans
                        (.symm
                        (.assoc w479 w479 w523)
                        )
                        (.mul
                        (.mul_self w479)
                        (.refl w523)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w480)
                    (.mul
                      (.refl w520)
                      (.mul
                        (.refl w509)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w517 w480 w523)
                        )
                        (.mul
                        (.swap w517 w480)
                        (.refl w523)
                        )
                        )
                        (.assoc w524 w525 w523)
                        )
                        (.assoc w480 w517 w526)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w480)
                  (.mul
                    (.refl w520)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w509 w480 w527)
                        )
                        (.mul
                        (.swap w509 w480)
                        (.refl w527)
                        )
                        )
                        (.assoc w528 w529 w527)
                      )
                      (.assoc w480 w509 w530)
                    )
                  )
                )
              )
              (.mul
                (.refl w480)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w520 w480 w531)
                      )
                      (.mul
                        (.swap w520 w480)
                        (.refl w531)
                      )
                    )
                    (.assoc w532 w533 w531)
                  )
                  (.assoc w480 w520 w534)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w480 w480 w535)
              )
              (.mul
                (.mul_self w480)
                (.refl w535)
              )
            )
          )
          (.mul
            (.refl w536)
            (.mul
              (.refl w520)
              (.mul
                (.refl w533)
                (.mul
                  (.refl w509)
                  (.mul
                    (.refl w529)
                    (.mul
                      (.refl w517)
                      (.mul
                        (.refl w525)
                        (.mul
                        (.refl w512)
                        (.trans
                        (.swap w521 w512)
                        (.assoc w512 w521 w537)
                        )
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
        (.mul
          (.refl w536)
          (.mul
            (.refl w520)
            (.mul
              (.refl w533)
              (.mul
                (.refl w509)
                (.mul
                  (.refl w529)
                  (.mul
                    (.refl w517)
                    (.mul
                      (.refl w525)
                      (.trans
                        (.symm
                        (.assoc w512 w512 w538)
                        )
                        (.mul
                        (.mul_self w512)
                        (.refl w538)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
    (.deep w547)
  )
)

private def rowFactors11 : List CWord :=
  [ w490, w400, w486 ]

private theorem rowTrace11_checked : rowTrace11.check = true := by decide

private theorem rowTrace11_sound :
    eval dmModel.val rowTrace11.lhs = eval dmModel.val rowTrace11.rhs :=
  Deriv.sound dmModel rowTrace11 rowTrace11_checked

private theorem rowTrace11_lhs :
    rowTrace11.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors11 := by decide

private theorem rowTrace11_rhs : rowTrace11.rhs = (.one : CWord) := by decide

private theorem rowTrace11_kill : evalList dmModel rowFactors11 = 1 := by
  calc
    evalList dmModel rowFactors11 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors11) :=
      (eval_rightProduct dmModel rowFactors11).symm
    _ = eval dmModel.val rowTrace11.lhs := by rw [rowTrace11_lhs]
    _ = eval dmModel.val rowTrace11.rhs := rowTrace11_sound
    _ = 1 := by rw [rowTrace11_rhs]; rfl

/- Row 12: source relation 2943, shape `restrict`. -/
def rowTrace12 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.refl w1)
              )
              (.comm
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
                (.refl w1)
              )
            )
            (.sq
              (.comm
                (.refl w1)
                (.comm
                  (.comm
                    (.refl w1)
                    (.refl w2)
                  )
                  (.refl w1)
                )
              )
            )
          )
          (.comm
            (.comm
              (.refl w1)
              (.comm
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
                (.refl w1)
              )
            )
            (.refl w1)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w548)
              (.refl w550)
            )
            (.refl w551)
          )
          (.trans
            (.assoc w548 w550 w551)
            (.mul
              (.refl w548)
              (.refl w552)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w548)
              (.mul
                (.refl w550)
                (.refl w551)
              )
            )
            (.mul
              (.trans
                (.trans
                  (.comm
                    (.sq
                      (.refl w1)
                    )
                    (.comm
                      (.comm
                        (.refl w1)
                        (.refl w2)
                      )
                      (.refl w1)
                    )
                  )
                  (.symm
                    (.inv_comm w46 w37)
                  )
                )
                (.trans
                  (.inv
                    (.comm
                      (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                      )
                      (.sq
                        (.refl w1)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w554)
                        )
                        (.mul
                        (.refl w554)
                        (.symm
                        (.deep w555)
                        )
                        )
                        )
                        (.mul
                        (.refl w554)
                        (.symm
                        (.mul_self w553)
                        )
                        )
                        )
                        (.symm
                        (.assoc w554 w553 w553)
                        )
                      )
                      (.mul
                        (.inv_mul w553)
                        (.refl w553)
                      )
                    )
                    (.one_mul w553)
                  )
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.sq
                      (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w46 w1)
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w294)
                    )
                  )
                  (.trans
                    (.inv
                      (.sq
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w557)
                        )
                        (.mul
                        (.refl w557)
                        (.symm
                        (.deep w558)
                        )
                        )
                        )
                        (.mul
                        (.refl w557)
                        (.symm
                        (.mul_self w556)
                        )
                        )
                        )
                        (.symm
                        (.assoc w557 w556 w556)
                        )
                        )
                        (.mul
                        (.inv_mul w556)
                        (.refl w556)
                        )
                      )
                      (.one_mul w556)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.comm
                      (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w46 w1)
                        )
                      )
                      (.refl w1)
                    )
                    (.symm
                      (.inv_comm w1 w559)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w1 w294)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w294 w1)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w561)
                        )
                        (.mul
                        (.refl w561)
                        (.symm
                        (.deep w562)
                        )
                        )
                        )
                        (.mul
                        (.refl w561)
                        (.symm
                        (.mul_self w560)
                        )
                        )
                        )
                        (.symm
                        (.assoc w561 w560 w560)
                        )
                        )
                        (.mul
                        (.inv_mul w560)
                        (.refl w560)
                        )
                        )
                        (.one_mul w560)
                        )
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w561)
                        )
                        (.mul
                        (.refl w561)
                        (.symm
                        (.deep w562)
                        )
                        )
                        )
                        (.mul
                        (.refl w561)
                        (.symm
                        (.mul_self w560)
                        )
                        )
                        )
                        (.symm
                        (.assoc w561 w560 w560)
                        )
                        )
                        (.mul
                        (.inv_mul w560)
                        (.refl w560)
                        )
                        )
                        (.one_mul w560)
                        )
                        )
                        (.deep w565)
                        )
                        (.mul_one w560)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w561)
                        )
                        (.mul
                        (.refl w561)
                        (.symm
                        (.deep w562)
                        )
                        )
                        )
                        (.mul
                        (.refl w561)
                        (.symm
                        (.mul_self w560)
                        )
                        )
                        )
                        (.symm
                        (.assoc w561 w560 w560)
                        )
                        )
                        (.mul
                        (.inv_mul w560)
                        (.refl w560)
                        )
                      )
                      (.one_mul w560)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w553)
            (.trans
              (.swap w556 w560)
              (.trans
                (.mul
                  (.mul
                    (.refl w560)
                    (.refl w556)
                  )
                  (.deep w566)
                )
                (.mul_one w567)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w553 w560 w556)
              )
              (.mul
                (.swap w553 w560)
                (.refl w556)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w560)
                    (.refl w553)
                  )
                  (.deep w568)
                )
                (.mul_one w569)
              )
              (.refl w556)
            )
          )
          (.assoc w560 w553 w556)
        )
      )
    )
  )
  (.trans
    (.trans
      (.trans
        (.mul
          (.mul
            (.trans
              (.comm
                (.symm
                  (.mul_self w1)
                )
                (.refl w46)
              )
              (.comm_mul_left w1 w1 w46)
            )
            (.symm
              (.mul_self w549)
            )
          )
          (.refl w551)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w549)
                      (.refl w551)
                    )
                    (.refl w549)
                  )
                  (.trans
                    (.assoc w549 w551 w549)
                    (.mul
                      (.refl w549)
                      (.refl w570)
                    )
                  )
                )
                (.mul
                  (.refl w549)
                  (.refl w549)
                )
              )
              (.trans
                (.assoc w549 w570 w571)
                (.mul
                  (.refl w549)
                  (.trans
                    (.assoc w551 w549 w571)
                    (.mul
                      (.refl w551)
                      (.refl w572)
                    )
                  )
                )
              )
            )
            (.refl w551)
          )
          (.trans
            (.assoc w549 w573 w551)
            (.mul
              (.refl w549)
              (.trans
                (.assoc w551 w572 w551)
                (.mul
                  (.refl w551)
                  (.trans
                    (.assoc w549 w571 w551)
                    (.mul
                      (.refl w549)
                      (.trans
                        (.assoc w549 w549 w551)
                        (.mul
                        (.refl w549)
                        (.refl w574)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.trans
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.refl w578)
                        (.mul
                        (.refl w549)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w551 w549 w575)
                        )
                        (.mul
                        (.swap w551 w549)
                        (.refl w575)
                        )
                        )
                        (.assoc w574 w579 w575)
                        )
                        (.assoc w549 w551 w580)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w549 w549 w581)
                        )
                        (.mul
                        (.mul_self w549)
                        (.refl w581)
                        )
                        )
                        )
                        (.mul
                        (.refl w550)
                        (.mul
                        (.refl w551)
                        (.mul
                        (.refl w579)
                        (.mul
                        (.refl w549)
                        (.trans
                        (.swap w549 w551)
                        (.assoc w551 w549 w582)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w550)
                        (.mul
                        (.refl w551)
                        (.mul
                        (.refl w579)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w549 w551 w583)
                        )
                        (.mul
                        (.swap w549 w551)
                        (.refl w583)
                        )
                        )
                        (.assoc w570 w582 w583)
                        )
                        (.assoc w551 w549 w584)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w550)
                        (.mul
                        (.refl w551)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w579 w551 w585)
                        )
                        (.mul
                        (.swap w579 w551)
                        (.refl w585)
                        )
                        )
                        (.assoc w586 w587 w585)
                        )
                        (.assoc w551 w579 w588)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w550)
                        (.trans
                        (.symm
                        (.assoc w551 w551 w589)
                        )
                        (.mul
                        (.mul_self w551)
                        (.refl w589)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w550)
                        (.mul
                        (.refl w590)
                        (.mul
                        (.refl w579)
                        (.mul
                        (.refl w587)
                        (.mul
                        (.refl w549)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w582 w549 w582)
                        )
                        (.mul
                        (.swap w582 w549)
                        (.refl w582)
                        )
                        )
                        (.assoc w583 w591 w582)
                        )
                        (.assoc w549 w582 w592)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w550)
                      (.mul
                        (.refl w590)
                        (.mul
                        (.refl w579)
                        (.mul
                        (.refl w587)
                        (.trans
                        (.symm
                        (.assoc w549 w549 w593)
                        )
                        (.mul
                        (.mul_self w549)
                        (.refl w593)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w550)
                    (.mul
                      (.refl w590)
                      (.mul
                        (.refl w579)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w587 w550 w593)
                        )
                        (.mul
                        (.swap w587 w550)
                        (.refl w593)
                        )
                        )
                        (.assoc w594 w595 w593)
                        )
                        (.assoc w550 w587 w596)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w550)
                  (.mul
                    (.refl w590)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w579 w550 w597)
                        )
                        (.mul
                        (.swap w579 w550)
                        (.refl w597)
                        )
                        )
                        (.assoc w598 w599 w597)
                      )
                      (.assoc w550 w579 w600)
                    )
                  )
                )
              )
              (.mul
                (.refl w550)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w590 w550 w601)
                      )
                      (.mul
                        (.swap w590 w550)
                        (.refl w601)
                      )
                    )
                    (.assoc w602 w603 w601)
                  )
                  (.assoc w550 w590 w604)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w550 w550 w605)
              )
              (.mul
                (.mul_self w550)
                (.refl w605)
              )
            )
          )
          (.mul
            (.refl w606)
            (.mul
              (.refl w590)
              (.mul
                (.refl w603)
                (.mul
                  (.refl w579)
                  (.mul
                    (.refl w599)
                    (.mul
                      (.refl w587)
                      (.mul
                        (.refl w595)
                        (.mul
                        (.refl w582)
                        (.trans
                        (.swap w591 w582)
                        (.assoc w582 w591 w607)
                        )
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
        (.mul
          (.refl w606)
          (.mul
            (.refl w590)
            (.mul
              (.refl w603)
              (.mul
                (.refl w579)
                (.mul
                  (.refl w599)
                  (.mul
                    (.refl w587)
                    (.mul
                      (.refl w595)
                      (.trans
                        (.symm
                        (.assoc w582 w582 w608)
                        )
                        (.mul
                        (.mul_self w582)
                        (.refl w608)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
    (.deep w617)
  )
)

private def rowFactors12 : List CWord :=
  [ w560, w553, w556 ]

private theorem rowTrace12_checked : rowTrace12.check = true := by decide

private theorem rowTrace12_sound :
    eval dmModel.val rowTrace12.lhs = eval dmModel.val rowTrace12.rhs :=
  Deriv.sound dmModel rowTrace12 rowTrace12_checked

private theorem rowTrace12_lhs :
    rowTrace12.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors12 := by decide

private theorem rowTrace12_rhs : rowTrace12.rhs = (.one : CWord) := by decide

private theorem rowTrace12_kill : evalList dmModel rowFactors12 = 1 := by
  calc
    evalList dmModel rowFactors12 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors12) :=
      (eval_rightProduct dmModel rowFactors12).symm
    _ = eval dmModel.val rowTrace12.lhs := by rw [rowTrace12_lhs]
    _ = eval dmModel.val rowTrace12.rhs := rowTrace12_sound
    _ = 1 := by rw [rowTrace12_rhs]; rfl

/- Row 13: source relation 2947, shape `restrict`. -/
def rowTrace13 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.refl w1)
              )
              (.comm
                (.comm
                  (.refl w1)
                  (.refl w83)
                )
                (.refl w1)
              )
            )
            (.sq
              (.comm
                (.refl w1)
                (.comm
                  (.comm
                    (.refl w1)
                    (.refl w83)
                  )
                  (.refl w1)
                )
              )
            )
          )
          (.comm
            (.comm
              (.refl w1)
              (.comm
                (.comm
                  (.refl w1)
                  (.refl w83)
                )
                (.refl w1)
              )
            )
            (.refl w1)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w618)
              (.refl w620)
            )
            (.refl w621)
          )
          (.trans
            (.assoc w618 w620 w621)
            (.mul
              (.refl w618)
              (.refl w622)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w618)
              (.mul
                (.refl w620)
                (.refl w621)
              )
            )
            (.mul
              (.trans
                (.trans
                  (.comm
                    (.sq
                      (.refl w1)
                    )
                    (.comm
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
                      (.refl w1)
                    )
                  )
                  (.symm
                    (.inv_comm w156 w37)
                  )
                )
                (.trans
                  (.inv
                    (.comm
                      (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w1)
                      )
                      (.sq
                        (.refl w1)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w624)
                        )
                        (.mul
                        (.refl w624)
                        (.symm
                        (.deep w625)
                        )
                        )
                        )
                        (.mul
                        (.refl w624)
                        (.symm
                        (.mul_self w623)
                        )
                        )
                        )
                        (.symm
                        (.assoc w624 w623 w623)
                        )
                      )
                      (.mul
                        (.inv_mul w623)
                        (.refl w623)
                      )
                    )
                    (.one_mul w623)
                  )
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.sq
                      (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w156 w1)
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w626)
                    )
                  )
                  (.trans
                    (.inv
                      (.sq
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w628)
                        )
                        (.mul
                        (.refl w628)
                        (.symm
                        (.deep w629)
                        )
                        )
                        )
                        (.mul
                        (.refl w628)
                        (.symm
                        (.mul_self w627)
                        )
                        )
                        )
                        (.symm
                        (.assoc w628 w627 w627)
                        )
                        )
                        (.mul
                        (.inv_mul w627)
                        (.refl w627)
                        )
                      )
                      (.one_mul w627)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.comm
                      (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w156 w1)
                        )
                      )
                      (.refl w1)
                    )
                    (.symm
                      (.inv_comm w1 w630)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w1 w626)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w626 w1)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w632)
                        )
                        (.mul
                        (.refl w632)
                        (.symm
                        (.deep w633)
                        )
                        )
                        )
                        (.mul
                        (.refl w632)
                        (.symm
                        (.mul_self w631)
                        )
                        )
                        )
                        (.symm
                        (.assoc w632 w631 w631)
                        )
                        )
                        (.mul
                        (.inv_mul w631)
                        (.refl w631)
                        )
                        )
                        (.one_mul w631)
                        )
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w632)
                        )
                        (.mul
                        (.refl w632)
                        (.symm
                        (.deep w633)
                        )
                        )
                        )
                        (.mul
                        (.refl w632)
                        (.symm
                        (.mul_self w631)
                        )
                        )
                        )
                        (.symm
                        (.assoc w632 w631 w631)
                        )
                        )
                        (.mul
                        (.inv_mul w631)
                        (.refl w631)
                        )
                        )
                        (.one_mul w631)
                        )
                        )
                        (.deep w636)
                        )
                        (.mul_one w631)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w632)
                        )
                        (.mul
                        (.refl w632)
                        (.symm
                        (.deep w633)
                        )
                        )
                        )
                        (.mul
                        (.refl w632)
                        (.symm
                        (.mul_self w631)
                        )
                        )
                        )
                        (.symm
                        (.assoc w632 w631 w631)
                        )
                        )
                        (.mul
                        (.inv_mul w631)
                        (.refl w631)
                        )
                      )
                      (.one_mul w631)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w623)
            (.trans
              (.swap w627 w631)
              (.trans
                (.mul
                  (.mul
                    (.refl w631)
                    (.refl w627)
                  )
                  (.deep w637)
                )
                (.mul_one w638)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w623 w631 w627)
              )
              (.mul
                (.swap w623 w631)
                (.refl w627)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w631)
                    (.refl w623)
                  )
                  (.deep w639)
                )
                (.mul_one w640)
              )
              (.refl w627)
            )
          )
          (.assoc w631 w623 w627)
        )
      )
    )
  )
  (.trans
    (.trans
      (.trans
        (.mul
          (.mul
            (.trans
              (.comm
                (.symm
                  (.mul_self w1)
                )
                (.refl w156)
              )
              (.comm_mul_left w1 w1 w156)
            )
            (.symm
              (.mul_self w619)
            )
          )
          (.refl w621)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w619)
                      (.refl w621)
                    )
                    (.refl w619)
                  )
                  (.trans
                    (.assoc w619 w621 w619)
                    (.mul
                      (.refl w619)
                      (.refl w641)
                    )
                  )
                )
                (.mul
                  (.refl w619)
                  (.refl w619)
                )
              )
              (.trans
                (.assoc w619 w641 w642)
                (.mul
                  (.refl w619)
                  (.trans
                    (.assoc w621 w619 w642)
                    (.mul
                      (.refl w621)
                      (.refl w643)
                    )
                  )
                )
              )
            )
            (.refl w621)
          )
          (.trans
            (.assoc w619 w644 w621)
            (.mul
              (.refl w619)
              (.trans
                (.assoc w621 w643 w621)
                (.mul
                  (.refl w621)
                  (.trans
                    (.assoc w619 w642 w621)
                    (.mul
                      (.refl w619)
                      (.trans
                        (.assoc w619 w619 w621)
                        (.mul
                        (.refl w619)
                        (.refl w645)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.trans
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.refl w649)
                        (.mul
                        (.refl w619)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w621 w619 w646)
                        )
                        (.mul
                        (.swap w621 w619)
                        (.refl w646)
                        )
                        )
                        (.assoc w645 w650 w646)
                        )
                        (.assoc w619 w621 w651)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w619 w619 w652)
                        )
                        (.mul
                        (.mul_self w619)
                        (.refl w652)
                        )
                        )
                        )
                        (.mul
                        (.refl w620)
                        (.mul
                        (.refl w621)
                        (.mul
                        (.refl w650)
                        (.mul
                        (.refl w619)
                        (.trans
                        (.swap w619 w621)
                        (.assoc w621 w619 w653)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w620)
                        (.mul
                        (.refl w621)
                        (.mul
                        (.refl w650)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w619 w621 w654)
                        )
                        (.mul
                        (.swap w619 w621)
                        (.refl w654)
                        )
                        )
                        (.assoc w641 w653 w654)
                        )
                        (.assoc w621 w619 w655)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w620)
                        (.mul
                        (.refl w621)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w650 w621 w656)
                        )
                        (.mul
                        (.swap w650 w621)
                        (.refl w656)
                        )
                        )
                        (.assoc w657 w658 w656)
                        )
                        (.assoc w621 w650 w659)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w620)
                        (.trans
                        (.symm
                        (.assoc w621 w621 w660)
                        )
                        (.mul
                        (.mul_self w621)
                        (.refl w660)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w620)
                        (.mul
                        (.refl w661)
                        (.mul
                        (.refl w650)
                        (.mul
                        (.refl w658)
                        (.mul
                        (.refl w619)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w653 w619 w653)
                        )
                        (.mul
                        (.swap w653 w619)
                        (.refl w653)
                        )
                        )
                        (.assoc w654 w662 w653)
                        )
                        (.assoc w619 w653 w663)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w620)
                      (.mul
                        (.refl w661)
                        (.mul
                        (.refl w650)
                        (.mul
                        (.refl w658)
                        (.trans
                        (.symm
                        (.assoc w619 w619 w664)
                        )
                        (.mul
                        (.mul_self w619)
                        (.refl w664)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w620)
                    (.mul
                      (.refl w661)
                      (.mul
                        (.refl w650)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w658 w620 w664)
                        )
                        (.mul
                        (.swap w658 w620)
                        (.refl w664)
                        )
                        )
                        (.assoc w665 w666 w664)
                        )
                        (.assoc w620 w658 w667)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w620)
                  (.mul
                    (.refl w661)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w650 w620 w668)
                        )
                        (.mul
                        (.swap w650 w620)
                        (.refl w668)
                        )
                        )
                        (.assoc w669 w670 w668)
                      )
                      (.assoc w620 w650 w671)
                    )
                  )
                )
              )
              (.mul
                (.refl w620)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w661 w620 w672)
                      )
                      (.mul
                        (.swap w661 w620)
                        (.refl w672)
                      )
                    )
                    (.assoc w673 w674 w672)
                  )
                  (.assoc w620 w661 w675)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w620 w620 w676)
              )
              (.mul
                (.mul_self w620)
                (.refl w676)
              )
            )
          )
          (.mul
            (.refl w677)
            (.mul
              (.refl w661)
              (.mul
                (.refl w674)
                (.mul
                  (.refl w650)
                  (.mul
                    (.refl w670)
                    (.mul
                      (.refl w658)
                      (.mul
                        (.refl w666)
                        (.mul
                        (.refl w653)
                        (.trans
                        (.swap w662 w653)
                        (.assoc w653 w662 w678)
                        )
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
        (.mul
          (.refl w677)
          (.mul
            (.refl w661)
            (.mul
              (.refl w674)
              (.mul
                (.refl w650)
                (.mul
                  (.refl w670)
                  (.mul
                    (.refl w658)
                    (.mul
                      (.refl w666)
                      (.trans
                        (.symm
                        (.assoc w653 w653 w679)
                        )
                        (.mul
                        (.mul_self w653)
                        (.refl w679)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
    (.deep w688)
  )
)

private def rowFactors13 : List CWord :=
  [ w631, w623, w627 ]

private theorem rowTrace13_checked : rowTrace13.check = true := by decide

private theorem rowTrace13_sound :
    eval dmModel.val rowTrace13.lhs = eval dmModel.val rowTrace13.rhs :=
  Deriv.sound dmModel rowTrace13 rowTrace13_checked

private theorem rowTrace13_lhs :
    rowTrace13.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors13 := by decide

private theorem rowTrace13_rhs : rowTrace13.rhs = (.one : CWord) := by decide

private theorem rowTrace13_kill : evalList dmModel rowFactors13 = 1 := by
  calc
    evalList dmModel rowFactors13 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors13) :=
      (eval_rightProduct dmModel rowFactors13).symm
    _ = eval dmModel.val rowTrace13.lhs := by rw [rowTrace13_lhs]
    _ = eval dmModel.val rowTrace13.rhs := rowTrace13_sound
    _ = 1 := by rw [rowTrace13_rhs]; rfl

/- Row 14: source relation 2957, shape `restrict`. -/
def rowTrace14 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.refl w1)
              )
              (.comm
                (.comm
                  (.refl w0)
                  (.refl w1)
                )
                (.refl w2)
              )
            )
            (.sq
              (.comm
                (.refl w1)
                (.comm
                  (.comm
                    (.refl w0)
                    (.refl w1)
                  )
                  (.refl w2)
                )
              )
            )
          )
          (.comm
            (.comm
              (.refl w1)
              (.comm
                (.comm
                  (.refl w0)
                  (.refl w1)
                )
                (.refl w2)
              )
            )
            (.refl w1)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w689)
              (.refl w691)
            )
            (.refl w692)
          )
          (.trans
            (.assoc w689 w691 w692)
            (.mul
              (.refl w689)
              (.refl w693)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w689)
              (.mul
                (.refl w691)
                (.refl w692)
              )
            )
            (.mul
              (.trans
                (.trans
                  (.comm
                    (.sq
                      (.refl w1)
                    )
                    (.comm
                      (.comm
                        (.refl w0)
                        (.refl w1)
                      )
                      (.refl w2)
                    )
                  )
                  (.symm
                    (.inv_comm w386 w37)
                  )
                )
                (.trans
                  (.inv
                    (.comm
                      (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w2)
                      )
                      (.sq
                        (.refl w1)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w388)
                        )
                        (.mul
                        (.refl w388)
                        (.symm
                        (.deep w389)
                        )
                        )
                        )
                        (.mul
                        (.refl w388)
                        (.symm
                        (.mul_self w387)
                        )
                        )
                        )
                        (.symm
                        (.assoc w388 w387 w387)
                        )
                      )
                      (.mul
                        (.inv_mul w387)
                        (.refl w387)
                      )
                    )
                    (.one_mul w387)
                  )
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.sq
                      (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w386 w1)
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w694)
                    )
                  )
                  (.trans
                    (.inv
                      (.sq
                        (.comm
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w696)
                        )
                        (.mul
                        (.refl w696)
                        (.symm
                        (.deep w697)
                        )
                        )
                        )
                        (.mul
                        (.refl w696)
                        (.symm
                        (.mul_self w695)
                        )
                        )
                        )
                        (.symm
                        (.assoc w696 w695 w695)
                        )
                        )
                        (.mul
                        (.inv_mul w695)
                        (.refl w695)
                        )
                      )
                      (.one_mul w695)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.comm
                      (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w386 w1)
                        )
                      )
                      (.refl w1)
                    )
                    (.symm
                      (.inv_comm w1 w698)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w1 w694)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w694 w1)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w700)
                        )
                        (.mul
                        (.refl w700)
                        (.symm
                        (.deep w701)
                        )
                        )
                        )
                        (.mul
                        (.refl w700)
                        (.symm
                        (.mul_self w699)
                        )
                        )
                        )
                        (.symm
                        (.assoc w700 w699 w699)
                        )
                        )
                        (.mul
                        (.inv_mul w699)
                        (.refl w699)
                        )
                        )
                        (.one_mul w699)
                        )
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w700)
                        )
                        (.mul
                        (.refl w700)
                        (.symm
                        (.deep w701)
                        )
                        )
                        )
                        (.mul
                        (.refl w700)
                        (.symm
                        (.mul_self w699)
                        )
                        )
                        )
                        (.symm
                        (.assoc w700 w699 w699)
                        )
                        )
                        (.mul
                        (.inv_mul w699)
                        (.refl w699)
                        )
                        )
                        (.one_mul w699)
                        )
                        )
                        (.deep w704)
                        )
                        (.mul_one w699)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w700)
                        )
                        (.mul
                        (.refl w700)
                        (.symm
                        (.deep w701)
                        )
                        )
                        )
                        (.mul
                        (.refl w700)
                        (.symm
                        (.mul_self w699)
                        )
                        )
                        )
                        (.symm
                        (.assoc w700 w699 w699)
                        )
                        )
                        (.mul
                        (.inv_mul w699)
                        (.refl w699)
                        )
                      )
                      (.one_mul w699)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w387)
            (.trans
              (.swap w695 w699)
              (.trans
                (.mul
                  (.mul
                    (.refl w699)
                    (.refl w695)
                  )
                  (.deep w705)
                )
                (.mul_one w706)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w387 w699 w695)
              )
              (.mul
                (.swap w387 w699)
                (.refl w695)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w699)
                    (.refl w387)
                  )
                  (.deep w707)
                )
                (.mul_one w708)
              )
              (.refl w695)
            )
          )
          (.assoc w699 w387 w695)
        )
      )
    )
  )
  (.trans
    (.trans
      (.trans
        (.mul
          (.mul
            (.trans
              (.comm
                (.symm
                  (.mul_self w1)
                )
                (.refl w386)
              )
              (.comm_mul_left w1 w1 w386)
            )
            (.symm
              (.mul_self w690)
            )
          )
          (.refl w692)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w690)
                      (.refl w692)
                    )
                    (.refl w690)
                  )
                  (.trans
                    (.assoc w690 w692 w690)
                    (.mul
                      (.refl w690)
                      (.refl w709)
                    )
                  )
                )
                (.mul
                  (.refl w690)
                  (.refl w690)
                )
              )
              (.trans
                (.assoc w690 w709 w710)
                (.mul
                  (.refl w690)
                  (.trans
                    (.assoc w692 w690 w710)
                    (.mul
                      (.refl w692)
                      (.refl w711)
                    )
                  )
                )
              )
            )
            (.refl w692)
          )
          (.trans
            (.assoc w690 w712 w692)
            (.mul
              (.refl w690)
              (.trans
                (.assoc w692 w711 w692)
                (.mul
                  (.refl w692)
                  (.trans
                    (.assoc w690 w710 w692)
                    (.mul
                      (.refl w690)
                      (.trans
                        (.assoc w690 w690 w692)
                        (.mul
                        (.refl w690)
                        (.refl w713)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.trans
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.refl w717)
                        (.mul
                        (.refl w690)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w692 w690 w714)
                        )
                        (.mul
                        (.swap w692 w690)
                        (.refl w714)
                        )
                        )
                        (.assoc w713 w718 w714)
                        )
                        (.assoc w690 w692 w719)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w690 w690 w720)
                        )
                        (.mul
                        (.mul_self w690)
                        (.refl w720)
                        )
                        )
                        )
                        (.mul
                        (.refl w691)
                        (.mul
                        (.refl w692)
                        (.mul
                        (.refl w718)
                        (.mul
                        (.refl w690)
                        (.trans
                        (.swap w690 w692)
                        (.assoc w692 w690 w721)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w691)
                        (.mul
                        (.refl w692)
                        (.mul
                        (.refl w718)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w690 w692 w722)
                        )
                        (.mul
                        (.swap w690 w692)
                        (.refl w722)
                        )
                        )
                        (.assoc w709 w721 w722)
                        )
                        (.assoc w692 w690 w723)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w691)
                        (.mul
                        (.refl w692)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w718 w692 w724)
                        )
                        (.mul
                        (.swap w718 w692)
                        (.refl w724)
                        )
                        )
                        (.assoc w725 w726 w724)
                        )
                        (.assoc w692 w718 w727)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w691)
                        (.trans
                        (.symm
                        (.assoc w692 w692 w728)
                        )
                        (.mul
                        (.mul_self w692)
                        (.refl w728)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w691)
                        (.mul
                        (.refl w729)
                        (.mul
                        (.refl w718)
                        (.mul
                        (.refl w726)
                        (.mul
                        (.refl w690)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w721 w690 w721)
                        )
                        (.mul
                        (.swap w721 w690)
                        (.refl w721)
                        )
                        )
                        (.assoc w722 w730 w721)
                        )
                        (.assoc w690 w721 w731)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w691)
                      (.mul
                        (.refl w729)
                        (.mul
                        (.refl w718)
                        (.mul
                        (.refl w726)
                        (.trans
                        (.symm
                        (.assoc w690 w690 w732)
                        )
                        (.mul
                        (.mul_self w690)
                        (.refl w732)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w691)
                    (.mul
                      (.refl w729)
                      (.mul
                        (.refl w718)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w726 w691 w732)
                        )
                        (.mul
                        (.swap w726 w691)
                        (.refl w732)
                        )
                        )
                        (.assoc w733 w734 w732)
                        )
                        (.assoc w691 w726 w735)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w691)
                  (.mul
                    (.refl w729)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w718 w691 w736)
                        )
                        (.mul
                        (.swap w718 w691)
                        (.refl w736)
                        )
                        )
                        (.assoc w737 w738 w736)
                      )
                      (.assoc w691 w718 w739)
                    )
                  )
                )
              )
              (.mul
                (.refl w691)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w729 w691 w740)
                      )
                      (.mul
                        (.swap w729 w691)
                        (.refl w740)
                      )
                    )
                    (.assoc w741 w742 w740)
                  )
                  (.assoc w691 w729 w743)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w691 w691 w744)
              )
              (.mul
                (.mul_self w691)
                (.refl w744)
              )
            )
          )
          (.mul
            (.refl w745)
            (.mul
              (.refl w729)
              (.mul
                (.refl w742)
                (.mul
                  (.refl w718)
                  (.mul
                    (.refl w738)
                    (.mul
                      (.refl w726)
                      (.mul
                        (.refl w734)
                        (.mul
                        (.refl w721)
                        (.trans
                        (.swap w730 w721)
                        (.assoc w721 w730 w746)
                        )
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
        (.mul
          (.refl w745)
          (.mul
            (.refl w729)
            (.mul
              (.refl w742)
              (.mul
                (.refl w718)
                (.mul
                  (.refl w738)
                  (.mul
                    (.refl w726)
                    (.mul
                      (.refl w734)
                      (.trans
                        (.symm
                        (.assoc w721 w721 w747)
                        )
                        (.mul
                        (.mul_self w721)
                        (.refl w747)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
    (.deep w756)
  )
)

private def rowFactors14 : List CWord :=
  [ w699, w387, w695 ]

private theorem rowTrace14_checked : rowTrace14.check = true := by decide

private theorem rowTrace14_sound :
    eval dmModel.val rowTrace14.lhs = eval dmModel.val rowTrace14.rhs :=
  Deriv.sound dmModel rowTrace14 rowTrace14_checked

private theorem rowTrace14_lhs :
    rowTrace14.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors14 := by decide

private theorem rowTrace14_rhs : rowTrace14.rhs = (.one : CWord) := by decide

end GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal
