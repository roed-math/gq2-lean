/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using OpenAI Codex
-/
module

public import GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part7
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part1
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part2
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part3
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part4
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part5
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part6
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part7

@[expose] public section

/-!
# Checked final class-six weighted trace

This module closes the 65-factor depth-five endpoint.  An external generator selected 65
relation rows, but no external equality is trusted: every row is an explicit `Deriv`, its
Boolean check is reduced by the kernel, and `Deriv.sound` supplies its group equality.  The
only global assembly is semantic permutation of commuting depth-five factors followed by
kernel-proved cancellation of duplicate pairs.  Ten rows use the guarded top-layer Jacobi
rule; all remaining rows expand exact restricted-square consequences using existing group
rules and depth deletion.

The resulting public path proves the reflected endpoint, the original concrete class-six
certificate equality, and `MpcMkFullSupply 4 mpcFvW5`.  There is no opaque finite-certificate
axiom and no trusted output from the generator.
-/

namespace GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal

open GQ2 GQ2.Roe.Labute
open GQ2.Dyadic.Instances.MpcC6WeightedChecker
open GQ2.Dyadic.Instances.MpcC6WeightedChecker.CWord
open GQ2.Dyadic.Instances.MpcMk
open GQ2.Dyadic.Instances.MpcMkC6

private theorem rowTrace60_kill : evalList dmModel rowFactors60 = 1 := by
  calc
    evalList dmModel rowFactors60 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors60) :=
      (eval_rightProduct dmModel rowFactors60).symm
    _ = eval dmModel.val rowTrace60.lhs := by rw [rowTrace60_lhs]
    _ = eval dmModel.val rowTrace60.rhs := rowTrace60_sound
    _ = 1 := by rw [rowTrace60_rhs]; rfl

/- Row 61: source relation 6716, shape `sq(restrict)`. -/
def rowTrace61 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.sq_mul w2454 w2455)
          (.trans
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.trans
                      (.sq_mul w1066 w2453)
                      (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.sq
                        (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        )
                        )
                        (.sq
                        (.sq
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        )
                        )
                        )
                        )
                        (.deep w3242)
                        )
                        (.mul_one w3243)
                        )
                        (.deep w3244)
                        )
                        (.mul_one w3243)
                      )
                    )
                    (.sq
                      (.comm
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        )
                        (.refl w1)
                      )
                    )
                  )
                  (.deep w3245)
                )
                (.mul_one w3246)
              )
              (.deep w3247)
            )
            (.mul_one w3246)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w1069)
              (.refl w2532)
            )
            (.refl w2516)
          )
          (.trans
            (.assoc w1069 w2532 w2516)
            (.mul
              (.refl w1069)
              (.refl w3248)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w1069)
              (.mul
                (.refl w2532)
                (.refl w2516)
              )
            )
            (.mul
              (.trans
                (.trans
                  (.sq
                    (.trans
                      (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                      )
                      (.symm
                        (.inv_comm w30 w37)
                      )
                    )
                  )
                  (.symm
                    (.inv_sq w382)
                  )
                )
                (.trans
                  (.inv
                    (.sq
                      (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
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
                        (.mul_one w1072)
                        )
                        (.mul
                        (.refl w1072)
                        (.symm
                        (.deep w1073)
                        )
                        )
                        )
                        (.mul
                        (.refl w1072)
                        (.symm
                        (.mul_self w1071)
                        )
                        )
                        )
                        (.symm
                        (.assoc w1072 w1071 w1071)
                        )
                      )
                      (.mul
                        (.inv_mul w1071)
                        (.refl w1071)
                      )
                    )
                    (.one_mul w1071)
                  )
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.sq
                      (.trans
                        (.sq
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w30 w1)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w1771)
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w1774)
                    )
                  )
                  (.trans
                    (.inv
                      (.sq
                        (.sq
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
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
                        (.mul_one w3250)
                        )
                        (.mul
                        (.refl w3250)
                        (.symm
                        (.deep w3251)
                        )
                        )
                        )
                        (.mul
                        (.refl w3250)
                        (.symm
                        (.mul_self w3249)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3250 w3249 w3249)
                        )
                        )
                        (.mul
                        (.inv_mul w3249)
                        (.refl w3249)
                        )
                      )
                      (.one_mul w3249)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.sq
                      (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w30 w1)
                        )
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w2472)
                        )
                        )
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.inv
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w1 w1771)
                        )
                        (.trans
                        (.mul
                        (.inv
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w1771 w1)
                        )
                        )
                        )
                        (.deep w2475)
                        )
                        (.mul_one w2478)
                        )
                        )
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w2478)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.sq
                        (.inv
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w2477)
                        )
                        )
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.sq
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w2476)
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
                        (.mul_one w3253)
                        )
                        (.mul
                        (.refl w3253)
                        (.symm
                        (.deep w3254)
                        )
                        )
                        )
                        (.mul
                        (.refl w3253)
                        (.symm
                        (.mul_self w3252)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3253 w3252 w3252)
                        )
                        )
                        (.mul
                        (.inv_mul w3252)
                        (.refl w3252)
                        )
                        )
                        (.one_mul w3252)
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
                        (.mul_one w3253)
                        )
                        (.mul
                        (.refl w3253)
                        (.symm
                        (.deep w3254)
                        )
                        )
                        )
                        (.mul
                        (.refl w3253)
                        (.symm
                        (.mul_self w3252)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3253 w3252 w3252)
                        )
                        )
                        (.mul
                        (.inv_mul w3252)
                        (.refl w3252)
                        )
                        )
                        (.one_mul w3252)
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
                        (.mul_one w3253)
                        )
                        (.mul
                        (.refl w3253)
                        (.symm
                        (.deep w3254)
                        )
                        )
                        )
                        (.mul
                        (.refl w3253)
                        (.symm
                        (.mul_self w3252)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3253 w3252 w3252)
                        )
                        )
                        (.mul
                        (.inv_mul w3252)
                        (.refl w3252)
                        )
                      )
                      (.one_mul w3252)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w1071)
            (.trans
              (.swap w3249 w3252)
              (.trans
                (.mul
                  (.mul
                    (.refl w3252)
                    (.refl w3249)
                  )
                  (.deep w3255)
                )
                (.mul_one w3256)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w1071 w3252 w3249)
              )
              (.mul
                (.swap w1071 w3252)
                (.refl w3249)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w3252)
                    (.refl w1071)
                  )
                  (.deep w3257)
                )
                (.mul_one w3258)
              )
              (.refl w3249)
            )
          )
          (.assoc w3252 w1071 w3249)
        )
      )
    )
  )
  (.trans
    (.sq
      (.trans
        (.trans
          (.mul
            (.mul
              (.trans
                (.comm
                  (.symm
                    (.mul_self w1)
                  )
                  (.refl w30)
                )
                (.comm_mul_left w1 w1 w30)
              )
              (.symm
                (.mul_self w2452)
              )
            )
            (.refl w2455)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w2452)
                        (.refl w2455)
                      )
                      (.refl w2452)
                    )
                    (.trans
                      (.assoc w2452 w2455 w2452)
                      (.mul
                        (.refl w2452)
                        (.refl w2496)
                      )
                    )
                  )
                  (.mul
                    (.refl w2452)
                    (.refl w2452)
                  )
                )
                (.trans
                  (.assoc w2452 w2496 w2497)
                  (.mul
                    (.refl w2452)
                    (.trans
                      (.assoc w2455 w2452 w2497)
                      (.mul
                        (.refl w2455)
                        (.refl w2498)
                      )
                    )
                  )
                )
              )
              (.refl w2455)
            )
            (.trans
              (.assoc w2452 w2499 w2455)
              (.mul
                (.refl w2452)
                (.trans
                  (.assoc w2455 w2498 w2455)
                  (.mul
                    (.refl w2455)
                    (.trans
                      (.assoc w2452 w2497 w2455)
                      (.mul
                        (.refl w2452)
                        (.trans
                        (.assoc w2452 w2452 w2455)
                        (.mul
                        (.refl w2452)
                        (.refl w2500)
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
                        (.refl w2504)
                        (.mul
                        (.refl w2452)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2455 w2452 w2501)
                        )
                        (.mul
                        (.swap w2455 w2452)
                        (.refl w2501)
                        )
                        )
                        (.assoc w2500 w2505 w2501)
                        )
                        (.assoc w2452 w2455 w2506)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w2452 w2452 w2507)
                        )
                        (.mul
                        (.mul_self w2452)
                        (.refl w2507)
                        )
                        )
                        )
                        (.mul
                        (.refl w2453)
                        (.mul
                        (.refl w2455)
                        (.mul
                        (.refl w2505)
                        (.mul
                        (.refl w2452)
                        (.trans
                        (.swap w2452 w2455)
                        (.assoc w2455 w2452 w2508)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2453)
                        (.mul
                        (.refl w2455)
                        (.mul
                        (.refl w2505)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2452 w2455 w2509)
                        )
                        (.mul
                        (.swap w2452 w2455)
                        (.refl w2509)
                        )
                        )
                        (.assoc w2496 w2508 w2509)
                        )
                        (.assoc w2455 w2452 w2510)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2453)
                        (.mul
                        (.refl w2455)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2505 w2455 w2511)
                        )
                        (.mul
                        (.swap w2505 w2455)
                        (.refl w2511)
                        )
                        )
                        (.assoc w2512 w2513 w2511)
                        )
                        (.assoc w2455 w2505 w2514)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2453)
                        (.trans
                        (.symm
                        (.assoc w2455 w2455 w2515)
                        )
                        (.mul
                        (.mul_self w2455)
                        (.refl w2515)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2453)
                        (.mul
                        (.refl w2516)
                        (.mul
                        (.refl w2505)
                        (.mul
                        (.refl w2513)
                        (.mul
                        (.refl w2452)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2508 w2452 w2508)
                        )
                        (.mul
                        (.swap w2508 w2452)
                        (.refl w2508)
                        )
                        )
                        (.assoc w2509 w2517 w2508)
                        )
                        (.assoc w2452 w2508 w2518)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w2453)
                        (.mul
                        (.refl w2516)
                        (.mul
                        (.refl w2505)
                        (.mul
                        (.refl w2513)
                        (.trans
                        (.symm
                        (.assoc w2452 w2452 w2519)
                        )
                        (.mul
                        (.mul_self w2452)
                        (.refl w2519)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w2453)
                      (.mul
                        (.refl w2516)
                        (.mul
                        (.refl w2505)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2513 w2453 w2519)
                        )
                        (.mul
                        (.swap w2513 w2453)
                        (.refl w2519)
                        )
                        )
                        (.assoc w2520 w2521 w2519)
                        )
                        (.assoc w2453 w2513 w2522)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w2453)
                    (.mul
                      (.refl w2516)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2505 w2453 w2523)
                        )
                        (.mul
                        (.swap w2505 w2453)
                        (.refl w2523)
                        )
                        )
                        (.assoc w2524 w2525 w2523)
                        )
                        (.assoc w2453 w2505 w2526)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w2453)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w2516 w2453 w2527)
                        )
                        (.mul
                        (.swap w2516 w2453)
                        (.refl w2527)
                        )
                      )
                      (.assoc w2528 w2529 w2527)
                    )
                    (.assoc w2453 w2516 w2530)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w2453 w2453 w2531)
                )
                (.mul
                  (.mul_self w2453)
                  (.refl w2531)
                )
              )
            )
            (.mul
              (.refl w2532)
              (.mul
                (.refl w2516)
                (.mul
                  (.refl w2529)
                  (.mul
                    (.refl w2505)
                    (.mul
                      (.refl w2525)
                      (.mul
                        (.refl w2513)
                        (.mul
                        (.refl w2521)
                        (.mul
                        (.refl w2508)
                        (.trans
                        (.swap w2517 w2508)
                        (.assoc w2508 w2517 w2533)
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
            (.refl w2532)
            (.mul
              (.refl w2516)
              (.mul
                (.refl w2529)
                (.mul
                  (.refl w2505)
                  (.mul
                    (.refl w2525)
                    (.mul
                      (.refl w2513)
                      (.mul
                        (.refl w2521)
                        (.trans
                        (.symm
                        (.assoc w2508 w2508 w2534)
                        )
                        (.mul
                        (.mul_self w2508)
                        (.refl w2534)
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
    )
    (.deep w3259)
  )
)

private def rowFactors61 : List CWord :=
  [ w3252, w1071, w3249 ]

private theorem rowTrace61_checked : rowTrace61.check = true := by decide

private theorem rowTrace61_sound :
    eval dmModel.val rowTrace61.lhs = eval dmModel.val rowTrace61.rhs :=
  Deriv.sound dmModel rowTrace61 rowTrace61_checked

private theorem rowTrace61_lhs :
    rowTrace61.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors61 := by decide

private theorem rowTrace61_rhs : rowTrace61.rhs = (.one : CWord) := by decide

private theorem rowTrace61_kill : evalList dmModel rowFactors61 = 1 := by
  calc
    evalList dmModel rowFactors61 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors61) :=
      (eval_rightProduct dmModel rowFactors61).symm
    _ = eval dmModel.val rowTrace61.lhs := by rw [rowTrace61_lhs]
    _ = eval dmModel.val rowTrace61.rhs := rowTrace61_sound
    _ = 1 := by rw [rowTrace61_rhs]; rfl

/- Row 62: source relation 6718, shape `sq(restrict)`. -/
def rowTrace62 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.sq_mul w3263 w3264)
          (.trans
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.trans
                      (.sq_mul w3260 w3262)
                      (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.sq
                        (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        )
                        (.sq
                        (.sq
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        )
                        )
                        )
                        (.deep w3265)
                        )
                        (.mul_one w3268)
                        )
                        (.deep w3269)
                        )
                        (.mul_one w3268)
                      )
                    )
                    (.sq
                      (.comm
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        (.refl w1)
                      )
                    )
                  )
                  (.deep w3270)
                )
                (.mul_one w3272)
              )
              (.deep w3273)
            )
            (.mul_one w3272)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w3266)
              (.refl w3267)
            )
            (.refl w3271)
          )
          (.trans
            (.assoc w3266 w3267 w3271)
            (.mul
              (.refl w3266)
              (.refl w3274)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w3266)
              (.mul
                (.refl w3267)
                (.refl w3271)
              )
            )
            (.mul
              (.trans
                (.trans
                  (.sq
                    (.trans
                      (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                      )
                      (.symm
                        (.inv_comm w155 w37)
                      )
                    )
                  )
                  (.symm
                    (.inv_sq w1234)
                  )
                )
                (.trans
                  (.inv
                    (.sq
                      (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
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
                        (.mul_one w3275)
                        )
                        (.mul
                        (.refl w3275)
                        (.symm
                        (.deep w1275)
                        )
                        )
                        )
                        (.mul
                        (.refl w3275)
                        (.symm
                        (.mul_self w1237)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3275 w1237 w1237)
                        )
                      )
                      (.mul
                        (.inv_mul w1237)
                        (.refl w1237)
                      )
                    )
                    (.one_mul w1237)
                  )
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.sq
                      (.trans
                        (.sq
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        (.symm
                        (.inv_comm w155 w1)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w156)
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w157)
                    )
                  )
                  (.trans
                    (.inv
                      (.sq
                        (.sq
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
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w3276)
                        )
                        (.mul
                        (.refl w3276)
                        (.symm
                        (.deep w3277)
                        )
                        )
                        )
                        (.mul
                        (.refl w3276)
                        (.symm
                        (.mul_self w2936)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3276 w2936 w2936)
                        )
                        )
                        (.mul
                        (.inv_mul w2936)
                        (.refl w2936)
                        )
                      )
                      (.one_mul w2936)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.sq
                      (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        (.symm
                        (.inv_comm w155 w1)
                        )
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w3278)
                        )
                        )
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
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w1 w156)
                        )
                        (.trans
                        (.mul
                        (.inv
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
                        (.deep w3280)
                        )
                        (.mul_one w3281)
                        )
                        )
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w3281)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.sq
                        (.inv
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
                        )
                        (.symm
                        (.inv_sq w630)
                        )
                        )
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.sq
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
              )
            )
          )
          (.mul
            (.refl w1237)
            (.trans
              (.swap w2936 w627)
              (.trans
                (.mul
                  (.mul
                    (.refl w627)
                    (.refl w2936)
                  )
                  (.deep w3282)
                )
                (.mul_one w3283)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w1237 w627 w2936)
              )
              (.mul
                (.swap w1237 w627)
                (.refl w2936)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w627)
                    (.refl w1237)
                  )
                  (.deep w3284)
                )
                (.mul_one w3285)
              )
              (.refl w2936)
            )
          )
          (.assoc w627 w1237 w2936)
        )
      )
    )
  )
  (.trans
    (.sq
      (.trans
        (.trans
          (.mul
            (.mul
              (.trans
                (.comm
                  (.symm
                    (.mul_self w1)
                  )
                  (.refl w155)
                )
                (.comm_mul_left w1 w1 w155)
              )
              (.symm
                (.mul_self w3261)
              )
            )
            (.refl w3264)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w3261)
                        (.refl w3264)
                      )
                      (.refl w3261)
                    )
                    (.trans
                      (.assoc w3261 w3264 w3261)
                      (.mul
                        (.refl w3261)
                        (.refl w3286)
                      )
                    )
                  )
                  (.mul
                    (.refl w3261)
                    (.refl w3261)
                  )
                )
                (.trans
                  (.assoc w3261 w3286 w3287)
                  (.mul
                    (.refl w3261)
                    (.trans
                      (.assoc w3264 w3261 w3287)
                      (.mul
                        (.refl w3264)
                        (.refl w3288)
                      )
                    )
                  )
                )
              )
              (.refl w3264)
            )
            (.trans
              (.assoc w3261 w3289 w3264)
              (.mul
                (.refl w3261)
                (.trans
                  (.assoc w3264 w3288 w3264)
                  (.mul
                    (.refl w3264)
                    (.trans
                      (.assoc w3261 w3287 w3264)
                      (.mul
                        (.refl w3261)
                        (.trans
                        (.assoc w3261 w3261 w3264)
                        (.mul
                        (.refl w3261)
                        (.refl w3290)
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
                        (.refl w3294)
                        (.mul
                        (.refl w3261)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3264 w3261 w3291)
                        )
                        (.mul
                        (.swap w3264 w3261)
                        (.refl w3291)
                        )
                        )
                        (.assoc w3290 w3295 w3291)
                        )
                        (.assoc w3261 w3264 w3296)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w3261 w3261 w3297)
                        )
                        (.mul
                        (.mul_self w3261)
                        (.refl w3297)
                        )
                        )
                        )
                        (.mul
                        (.refl w3262)
                        (.mul
                        (.refl w3264)
                        (.mul
                        (.refl w3295)
                        (.mul
                        (.refl w3261)
                        (.trans
                        (.swap w3261 w3264)
                        (.assoc w3264 w3261 w3298)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3262)
                        (.mul
                        (.refl w3264)
                        (.mul
                        (.refl w3295)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3261 w3264 w3299)
                        )
                        (.mul
                        (.swap w3261 w3264)
                        (.refl w3299)
                        )
                        )
                        (.assoc w3286 w3298 w3299)
                        )
                        (.assoc w3264 w3261 w3300)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3262)
                        (.mul
                        (.refl w3264)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3295 w3264 w3301)
                        )
                        (.mul
                        (.swap w3295 w3264)
                        (.refl w3301)
                        )
                        )
                        (.assoc w3302 w3303 w3301)
                        )
                        (.assoc w3264 w3295 w3304)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3262)
                        (.trans
                        (.symm
                        (.assoc w3264 w3264 w3305)
                        )
                        (.mul
                        (.mul_self w3264)
                        (.refl w3305)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3262)
                        (.mul
                        (.refl w3271)
                        (.mul
                        (.refl w3295)
                        (.mul
                        (.refl w3303)
                        (.mul
                        (.refl w3261)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3298 w3261 w3298)
                        )
                        (.mul
                        (.swap w3298 w3261)
                        (.refl w3298)
                        )
                        )
                        (.assoc w3299 w3306 w3298)
                        )
                        (.assoc w3261 w3298 w3307)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w3262)
                        (.mul
                        (.refl w3271)
                        (.mul
                        (.refl w3295)
                        (.mul
                        (.refl w3303)
                        (.trans
                        (.symm
                        (.assoc w3261 w3261 w3308)
                        )
                        (.mul
                        (.mul_self w3261)
                        (.refl w3308)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w3262)
                      (.mul
                        (.refl w3271)
                        (.mul
                        (.refl w3295)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3303 w3262 w3308)
                        )
                        (.mul
                        (.swap w3303 w3262)
                        (.refl w3308)
                        )
                        )
                        (.assoc w3309 w3310 w3308)
                        )
                        (.assoc w3262 w3303 w3311)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w3262)
                    (.mul
                      (.refl w3271)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3295 w3262 w3312)
                        )
                        (.mul
                        (.swap w3295 w3262)
                        (.refl w3312)
                        )
                        )
                        (.assoc w3313 w3314 w3312)
                        )
                        (.assoc w3262 w3295 w3315)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w3262)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w3271 w3262 w3316)
                        )
                        (.mul
                        (.swap w3271 w3262)
                        (.refl w3316)
                        )
                      )
                      (.assoc w3317 w3318 w3316)
                    )
                    (.assoc w3262 w3271 w3319)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w3262 w3262 w3320)
                )
                (.mul
                  (.mul_self w3262)
                  (.refl w3320)
                )
              )
            )
            (.mul
              (.refl w3267)
              (.mul
                (.refl w3271)
                (.mul
                  (.refl w3318)
                  (.mul
                    (.refl w3295)
                    (.mul
                      (.refl w3314)
                      (.mul
                        (.refl w3303)
                        (.mul
                        (.refl w3310)
                        (.mul
                        (.refl w3298)
                        (.trans
                        (.swap w3306 w3298)
                        (.assoc w3298 w3306 w3321)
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
            (.refl w3267)
            (.mul
              (.refl w3271)
              (.mul
                (.refl w3318)
                (.mul
                  (.refl w3295)
                  (.mul
                    (.refl w3314)
                    (.mul
                      (.refl w3303)
                      (.mul
                        (.refl w3310)
                        (.trans
                        (.symm
                        (.assoc w3298 w3298 w3322)
                        )
                        (.mul
                        (.mul_self w3298)
                        (.refl w3322)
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
    )
    (.deep w3332)
  )
)

private def rowFactors62 : List CWord :=
  [ w627, w1237, w2936 ]

private theorem rowTrace62_checked : rowTrace62.check = true := by decide

private theorem rowTrace62_sound :
    eval dmModel.val rowTrace62.lhs = eval dmModel.val rowTrace62.rhs :=
  Deriv.sound dmModel rowTrace62 rowTrace62_checked

private theorem rowTrace62_lhs :
    rowTrace62.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors62 := by decide

private theorem rowTrace62_rhs : rowTrace62.rhs = (.one : CWord) := by decide

private theorem rowTrace62_kill : evalList dmModel rowFactors62 = 1 := by
  calc
    evalList dmModel rowFactors62 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors62) :=
      (eval_rightProduct dmModel rowFactors62).symm
    _ = eval dmModel.val rowTrace62.lhs := by rw [rowTrace62_lhs]
    _ = eval dmModel.val rowTrace62.rhs := rowTrace62_sound
    _ = 1 := by rw [rowTrace62_rhs]; rfl

/- Row 63: source relation 6737, shape `sq(restrict)`. -/
def rowTrace63 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.sq_mul w3333 w1611)
          (.trans
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.trans
                      (.sq_mul w370 w135)
                      (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.sq
                        (.comm
                        (.sq
                        (.refl w0)
                        )
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        (.sq
                        (.sq
                        (.comm
                        (.refl w0)
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        )
                        )
                        (.deep w3334)
                        )
                        (.mul_one w3335)
                        )
                        (.deep w3336)
                        )
                        (.mul_one w3335)
                      )
                    )
                    (.sq
                      (.comm
                        (.comm
                        (.refl w0)
                        (.sq
                        (.refl w1)
                        )
                        )
                        (.refl w0)
                      )
                    )
                  )
                  (.deep w3337)
                )
                (.mul_one w3338)
              )
              (.deep w3339)
            )
            (.mul_one w3338)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w3234)
              (.refl w136)
            )
            (.refl w1614)
          )
          (.trans
            (.assoc w3234 w136 w1614)
            (.mul
              (.refl w3234)
              (.refl w3340)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w3234)
              (.mul
                (.refl w136)
                (.refl w1614)
              )
            )
            (.mul
              (.sq
                (.comm
                  (.sq
                    (.refl w0)
                  )
                  (.sq
                    (.refl w1)
                  )
                )
              )
              (.mul
                (.sq
                  (.sq
                    (.comm
                      (.refl w0)
                      (.sq
                        (.refl w1)
                      )
                    )
                  )
                )
                (.sq
                  (.comm
                    (.comm
                      (.refl w0)
                      (.sq
                        (.refl w1)
                      )
                    )
                    (.refl w0)
                  )
                )
              )
            )
          )
          (.mul
            (.refl w3234)
            (.trans
              (.swap w136 w1614)
              (.trans
                (.mul
                  (.mul
                    (.refl w1614)
                    (.refl w136)
                  )
                  (.deep w3341)
                )
                (.mul_one w3342)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w3234 w1614 w136)
              )
              (.mul
                (.swap w3234 w1614)
                (.refl w136)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w1614)
                    (.refl w3234)
                  )
                  (.deep w3343)
                )
                (.mul_one w3344)
              )
              (.refl w136)
            )
          )
          (.assoc w1614 w3234 w136)
        )
      )
    )
  )
  (.trans
    (.sq
      (.trans
        (.trans
          (.mul
            (.mul
              (.trans
                (.comm
                  (.symm
                    (.mul_self w0)
                  )
                  (.refl w37)
                )
                (.comm_mul_left w0 w0 w37)
              )
              (.symm
                (.mul_self w134)
              )
            )
            (.refl w1611)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w134)
                        (.refl w1611)
                      )
                      (.refl w134)
                    )
                    (.trans
                      (.assoc w134 w1611 w134)
                      (.mul
                        (.refl w134)
                        (.refl w3345)
                      )
                    )
                  )
                  (.mul
                    (.refl w134)
                    (.refl w134)
                  )
                )
                (.trans
                  (.assoc w134 w3345 w3346)
                  (.mul
                    (.refl w134)
                    (.trans
                      (.assoc w1611 w134 w3346)
                      (.mul
                        (.refl w1611)
                        (.refl w3347)
                      )
                    )
                  )
                )
              )
              (.refl w1611)
            )
            (.trans
              (.assoc w134 w3348 w1611)
              (.mul
                (.refl w134)
                (.trans
                  (.assoc w1611 w3347 w1611)
                  (.mul
                    (.refl w1611)
                    (.trans
                      (.assoc w134 w3346 w1611)
                      (.mul
                        (.refl w134)
                        (.trans
                        (.assoc w134 w134 w1611)
                        (.mul
                        (.refl w134)
                        (.refl w3349)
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
                        (.refl w3353)
                        (.mul
                        (.refl w134)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1611 w134 w3350)
                        )
                        (.mul
                        (.swap w1611 w134)
                        (.refl w3350)
                        )
                        )
                        (.assoc w3349 w1612 w3350)
                        )
                        (.assoc w134 w1611 w3354)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w134 w134 w3355)
                        )
                        (.mul
                        (.mul_self w134)
                        (.refl w3355)
                        )
                        )
                        )
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w1611)
                        (.mul
                        (.refl w1612)
                        (.mul
                        (.refl w134)
                        (.trans
                        (.swap w134 w1611)
                        (.assoc w1611 w134 w3356)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w1611)
                        (.mul
                        (.refl w1612)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w134 w1611 w3357)
                        )
                        (.mul
                        (.swap w134 w1611)
                        (.refl w3357)
                        )
                        )
                        (.assoc w3345 w3356 w3357)
                        )
                        (.assoc w1611 w134 w3358)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w1611)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1612 w1611 w3359)
                        )
                        (.mul
                        (.swap w1612 w1611)
                        (.refl w3359)
                        )
                        )
                        (.assoc w1620 w1625 w3359)
                        )
                        (.assoc w1611 w1612 w3360)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w135)
                        (.trans
                        (.symm
                        (.assoc w1611 w1611 w3361)
                        )
                        (.mul
                        (.mul_self w1611)
                        (.refl w3361)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w1614)
                        (.mul
                        (.refl w1612)
                        (.mul
                        (.refl w1625)
                        (.mul
                        (.refl w134)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3356 w134 w3356)
                        )
                        (.mul
                        (.swap w3356 w134)
                        (.refl w3356)
                        )
                        )
                        (.assoc w3357 w3362 w3356)
                        )
                        (.assoc w134 w3356 w3363)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w135)
                        (.mul
                        (.refl w1614)
                        (.mul
                        (.refl w1612)
                        (.mul
                        (.refl w1625)
                        (.trans
                        (.symm
                        (.assoc w134 w134 w3364)
                        )
                        (.mul
                        (.mul_self w134)
                        (.refl w3364)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w135)
                      (.mul
                        (.refl w1614)
                        (.mul
                        (.refl w1612)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1625 w135 w3364)
                        )
                        (.mul
                        (.swap w1625 w135)
                        (.refl w3364)
                        )
                        )
                        (.assoc w3365 w3366 w3364)
                        )
                        (.assoc w135 w1625 w3367)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w135)
                    (.mul
                      (.refl w1614)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1612 w135 w3368)
                        )
                        (.mul
                        (.swap w1612 w135)
                        (.refl w3368)
                        )
                        )
                        (.assoc w3369 w3370 w3368)
                        )
                        (.assoc w135 w1612 w3371)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w135)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w1614 w135 w3372)
                        )
                        (.mul
                        (.swap w1614 w135)
                        (.refl w3372)
                        )
                      )
                      (.assoc w3373 w3374 w3372)
                    )
                    (.assoc w135 w1614 w3375)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w135 w135 w3376)
                )
                (.mul
                  (.mul_self w135)
                  (.refl w3376)
                )
              )
            )
            (.mul
              (.refl w136)
              (.mul
                (.refl w1614)
                (.mul
                  (.refl w3374)
                  (.mul
                    (.refl w1612)
                    (.mul
                      (.refl w3370)
                      (.mul
                        (.refl w1625)
                        (.mul
                        (.refl w3366)
                        (.mul
                        (.refl w3356)
                        (.trans
                        (.swap w3362 w3356)
                        (.assoc w3356 w3362 w3377)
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
            (.refl w136)
            (.mul
              (.refl w1614)
              (.mul
                (.refl w3374)
                (.mul
                  (.refl w1612)
                  (.mul
                    (.refl w3370)
                    (.mul
                      (.refl w1625)
                      (.mul
                        (.refl w3366)
                        (.trans
                        (.symm
                        (.assoc w3356 w3356 w3378)
                        )
                        (.mul
                        (.mul_self w3356)
                        (.refl w3378)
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
    )
    (.deep w3388)
  )
)

private def rowFactors63 : List CWord :=
  [ w1614, w3234, w136 ]

private theorem rowTrace63_checked : rowTrace63.check = true := by decide

private theorem rowTrace63_sound :
    eval dmModel.val rowTrace63.lhs = eval dmModel.val rowTrace63.rhs :=
  Deriv.sound dmModel rowTrace63 rowTrace63_checked

private theorem rowTrace63_lhs :
    rowTrace63.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors63 := by decide

private theorem rowTrace63_rhs : rowTrace63.rhs = (.one : CWord) := by decide

private theorem rowTrace63_kill : evalList dmModel rowFactors63 = 1 := by
  calc
    evalList dmModel rowFactors63 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors63) :=
      (eval_rightProduct dmModel rowFactors63).symm
    _ = eval dmModel.val rowTrace63.lhs := by rw [rowTrace63_lhs]
    _ = eval dmModel.val rowTrace63.rhs := rowTrace63_sound
    _ = 1 := by rw [rowTrace63_rhs]; rfl

/- Row 64: source relation 6739, shape `sq(restrict)`. -/
def rowTrace64 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.sq_mul w3392 w3393)
          (.trans
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.trans
                      (.sq_mul w3389 w3391)
                      (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.sq
                        (.comm
                        (.sq
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.sq
                        (.sq
                        (.comm
                        (.refl w0)
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        )
                        (.deep w3394)
                        )
                        (.mul_one w3397)
                        )
                        (.deep w3398)
                        )
                        (.mul_one w3397)
                      )
                    )
                    (.sq
                      (.comm
                        (.comm
                        (.refl w0)
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.refl w0)
                      )
                    )
                  )
                  (.deep w3399)
                )
                (.mul_one w3401)
              )
              (.deep w3402)
            )
            (.mul_one w3401)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w3395)
              (.refl w3396)
            )
            (.refl w3400)
          )
          (.trans
            (.assoc w3395 w3396 w3400)
            (.mul
              (.refl w3395)
              (.refl w3403)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w3395)
              (.mul
                (.refl w3396)
                (.refl w3400)
              )
            )
            (.mul
              (.trans
                (.trans
                  (.sq
                    (.trans
                      (.comm
                        (.sq
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                      )
                      (.symm
                        (.inv_comm w3 w170)
                      )
                    )
                  )
                  (.symm
                    (.inv_sq w1287)
                  )
                )
                (.trans
                  (.inv
                    (.sq
                      (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.sq
                        (.refl w0)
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
                        (.mul_one w3404)
                        )
                        (.mul
                        (.refl w3404)
                        (.symm
                        (.deep w1328)
                        )
                        )
                        )
                        (.mul
                        (.refl w3404)
                        (.symm
                        (.mul_self w1290)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3404 w1290 w1290)
                        )
                      )
                      (.mul
                        (.inv_mul w1290)
                        (.refl w1290)
                      )
                    )
                    (.one_mul w1290)
                  )
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.sq
                      (.trans
                        (.sq
                        (.trans
                        (.comm
                        (.refl w0)
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w3 w0)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w5)
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w139)
                    )
                  )
                  (.trans
                    (.inv
                      (.sq
                        (.sq
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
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
                        (.mul_one w3405)
                        )
                        (.mul
                        (.refl w3405)
                        (.symm
                        (.deep w3406)
                        )
                        )
                        )
                        (.mul
                        (.refl w3405)
                        (.symm
                        (.mul_self w3055)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3405 w3055 w3055)
                        )
                        )
                        (.mul
                        (.inv_mul w3055)
                        (.refl w3055)
                        )
                      )
                      (.one_mul w3055)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.sq
                      (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.comm
                        (.refl w0)
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w3 w0)
                        )
                        )
                        (.refl w0)
                        )
                        (.symm
                        (.inv_comm w0 w6)
                        )
                        )
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w0)
                        (.inv
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w0 w5)
                        )
                        (.trans
                        (.mul
                        (.inv
                        (.trans
                        (.comm
                        (.refl w0)
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w5 w0)
                        )
                        )
                        )
                        (.deep w3409)
                        )
                        (.mul_one w3411)
                        )
                        )
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w3411)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.sq
                        (.inv
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w3410)
                        )
                        )
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.sq
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w1558)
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
                        (.refl w0)
                        )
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
                        (.mul_one w3412)
                        )
                        (.mul
                        (.refl w3412)
                        (.symm
                        (.deep w1599)
                        )
                        )
                        )
                        (.mul
                        (.refl w3412)
                        (.symm
                        (.mul_self w1561)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3412 w1561 w1561)
                        )
                        )
                        (.mul
                        (.inv_mul w1561)
                        (.refl w1561)
                        )
                        )
                        (.one_mul w1561)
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
                        (.mul_one w3412)
                        )
                        (.mul
                        (.refl w3412)
                        (.symm
                        (.deep w1599)
                        )
                        )
                        )
                        (.mul
                        (.refl w3412)
                        (.symm
                        (.mul_self w1561)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3412 w1561 w1561)
                        )
                        )
                        (.mul
                        (.inv_mul w1561)
                        (.refl w1561)
                        )
                        )
                        (.one_mul w1561)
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
                        (.mul_one w3412)
                        )
                        (.mul
                        (.refl w3412)
                        (.symm
                        (.deep w1599)
                        )
                        )
                        )
                        (.mul
                        (.refl w3412)
                        (.symm
                        (.mul_self w1561)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3412 w1561 w1561)
                        )
                        )
                        (.mul
                        (.inv_mul w1561)
                        (.refl w1561)
                        )
                      )
                      (.one_mul w1561)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w1290)
            (.trans
              (.swap w3055 w1561)
              (.trans
                (.mul
                  (.mul
                    (.refl w1561)
                    (.refl w3055)
                  )
                  (.deep w3413)
                )
                (.mul_one w3414)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w1290 w1561 w3055)
              )
              (.mul
                (.swap w1290 w1561)
                (.refl w3055)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w1561)
                    (.refl w1290)
                  )
                  (.deep w3415)
                )
                (.mul_one w3416)
              )
              (.refl w3055)
            )
          )
          (.assoc w1561 w1290 w3055)
        )
      )
    )
  )
  (.trans
    (.sq
      (.trans
        (.trans
          (.mul
            (.mul
              (.trans
                (.comm
                  (.symm
                    (.mul_self w0)
                  )
                  (.refl w3)
                )
                (.comm_mul_left w0 w0 w3)
              )
              (.symm
                (.mul_self w3390)
              )
            )
            (.refl w3393)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w3390)
                        (.refl w3393)
                      )
                      (.refl w3390)
                    )
                    (.trans
                      (.assoc w3390 w3393 w3390)
                      (.mul
                        (.refl w3390)
                        (.refl w3417)
                      )
                    )
                  )
                  (.mul
                    (.refl w3390)
                    (.refl w3390)
                  )
                )
                (.trans
                  (.assoc w3390 w3417 w3418)
                  (.mul
                    (.refl w3390)
                    (.trans
                      (.assoc w3393 w3390 w3418)
                      (.mul
                        (.refl w3393)
                        (.refl w3419)
                      )
                    )
                  )
                )
              )
              (.refl w3393)
            )
            (.trans
              (.assoc w3390 w3420 w3393)
              (.mul
                (.refl w3390)
                (.trans
                  (.assoc w3393 w3419 w3393)
                  (.mul
                    (.refl w3393)
                    (.trans
                      (.assoc w3390 w3418 w3393)
                      (.mul
                        (.refl w3390)
                        (.trans
                        (.assoc w3390 w3390 w3393)
                        (.mul
                        (.refl w3390)
                        (.refl w3421)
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
                        (.refl w3425)
                        (.mul
                        (.refl w3390)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3393 w3390 w3422)
                        )
                        (.mul
                        (.swap w3393 w3390)
                        (.refl w3422)
                        )
                        )
                        (.assoc w3421 w3426 w3422)
                        )
                        (.assoc w3390 w3393 w3427)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w3390 w3390 w3428)
                        )
                        (.mul
                        (.mul_self w3390)
                        (.refl w3428)
                        )
                        )
                        )
                        (.mul
                        (.refl w3391)
                        (.mul
                        (.refl w3393)
                        (.mul
                        (.refl w3426)
                        (.mul
                        (.refl w3390)
                        (.trans
                        (.swap w3390 w3393)
                        (.assoc w3393 w3390 w3429)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3391)
                        (.mul
                        (.refl w3393)
                        (.mul
                        (.refl w3426)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3390 w3393 w3430)
                        )
                        (.mul
                        (.swap w3390 w3393)
                        (.refl w3430)
                        )
                        )
                        (.assoc w3417 w3429 w3430)
                        )
                        (.assoc w3393 w3390 w3431)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3391)
                        (.mul
                        (.refl w3393)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3426 w3393 w3432)
                        )
                        (.mul
                        (.swap w3426 w3393)
                        (.refl w3432)
                        )
                        )
                        (.assoc w3433 w3434 w3432)
                        )
                        (.assoc w3393 w3426 w3435)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3391)
                        (.trans
                        (.symm
                        (.assoc w3393 w3393 w3436)
                        )
                        (.mul
                        (.mul_self w3393)
                        (.refl w3436)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3391)
                        (.mul
                        (.refl w3400)
                        (.mul
                        (.refl w3426)
                        (.mul
                        (.refl w3434)
                        (.mul
                        (.refl w3390)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3429 w3390 w3429)
                        )
                        (.mul
                        (.swap w3429 w3390)
                        (.refl w3429)
                        )
                        )
                        (.assoc w3430 w3437 w3429)
                        )
                        (.assoc w3390 w3429 w3438)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w3391)
                        (.mul
                        (.refl w3400)
                        (.mul
                        (.refl w3426)
                        (.mul
                        (.refl w3434)
                        (.trans
                        (.symm
                        (.assoc w3390 w3390 w3439)
                        )
                        (.mul
                        (.mul_self w3390)
                        (.refl w3439)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w3391)
                      (.mul
                        (.refl w3400)
                        (.mul
                        (.refl w3426)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3434 w3391 w3439)
                        )
                        (.mul
                        (.swap w3434 w3391)
                        (.refl w3439)
                        )
                        )
                        (.assoc w3440 w3441 w3439)
                        )
                        (.assoc w3391 w3434 w3442)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w3391)
                    (.mul
                      (.refl w3400)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3426 w3391 w3443)
                        )
                        (.mul
                        (.swap w3426 w3391)
                        (.refl w3443)
                        )
                        )
                        (.assoc w3444 w3445 w3443)
                        )
                        (.assoc w3391 w3426 w3446)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w3391)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w3400 w3391 w3447)
                        )
                        (.mul
                        (.swap w3400 w3391)
                        (.refl w3447)
                        )
                      )
                      (.assoc w3448 w3449 w3447)
                    )
                    (.assoc w3391 w3400 w3450)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w3391 w3391 w3451)
                )
                (.mul
                  (.mul_self w3391)
                  (.refl w3451)
                )
              )
            )
            (.mul
              (.refl w3396)
              (.mul
                (.refl w3400)
                (.mul
                  (.refl w3449)
                  (.mul
                    (.refl w3426)
                    (.mul
                      (.refl w3445)
                      (.mul
                        (.refl w3434)
                        (.mul
                        (.refl w3441)
                        (.mul
                        (.refl w3429)
                        (.trans
                        (.swap w3437 w3429)
                        (.assoc w3429 w3437 w3452)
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
            (.refl w3396)
            (.mul
              (.refl w3400)
              (.mul
                (.refl w3449)
                (.mul
                  (.refl w3426)
                  (.mul
                    (.refl w3445)
                    (.mul
                      (.refl w3434)
                      (.mul
                        (.refl w3441)
                        (.trans
                        (.symm
                        (.assoc w3429 w3429 w3453)
                        )
                        (.mul
                        (.mul_self w3429)
                        (.refl w3453)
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
    )
    (.deep w3463)
  )
)

private def rowFactors64 : List CWord :=
  [ w1561, w1290, w3055 ]

private theorem rowTrace64_checked : rowTrace64.check = true := by decide

private theorem rowTrace64_sound :
    eval dmModel.val rowTrace64.lhs = eval dmModel.val rowTrace64.rhs :=
  Deriv.sound dmModel rowTrace64 rowTrace64_checked

private theorem rowTrace64_lhs :
    rowTrace64.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors64 := by decide

private theorem rowTrace64_rhs : rowTrace64.rhs = (.one : CWord) := by decide

private theorem rowTrace64_kill : evalList dmModel rowFactors64 = 1 := by
  calc
    evalList dmModel rowFactors64 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors64) :=
      (eval_rightProduct dmModel rowFactors64).symm
    _ = eval dmModel.val rowTrace64.lhs := by rw [rowTrace64_lhs]
    _ = eval dmModel.val rowTrace64.rhs := rowTrace64_sound
    _ = 1 := by rw [rowTrace64_rhs]; rfl

def relationTraces : List Deriv :=
  [ rowTrace0, rowTrace1, rowTrace2, rowTrace3, rowTrace4,
    rowTrace5, rowTrace6, rowTrace7, rowTrace8, rowTrace9,
    rowTrace10, rowTrace11, rowTrace12, rowTrace13, rowTrace14,
    rowTrace15, rowTrace16, rowTrace17, rowTrace18, rowTrace19,
    rowTrace20, rowTrace21, rowTrace22, rowTrace23, rowTrace24,
    rowTrace25, rowTrace26, rowTrace27, rowTrace28, rowTrace29,
    rowTrace30, rowTrace31, rowTrace32, rowTrace33, rowTrace34,
    rowTrace35, rowTrace36, rowTrace37, rowTrace38, rowTrace39,
    rowTrace40, rowTrace41, rowTrace42, rowTrace43, rowTrace44,
    rowTrace45, rowTrace46, rowTrace47, rowTrace48, rowTrace49,
    rowTrace50, rowTrace51, rowTrace52, rowTrace53, rowTrace54,
    rowTrace55, rowTrace56, rowTrace57, rowTrace58, rowTrace59,
    rowTrace60, rowTrace61, rowTrace62, rowTrace63, rowTrace64 ]

theorem relationTraces_length : relationTraces.length = 65 := by decide

theorem relationTraces_all_checked : relationTraces.all Deriv.check = true := by
  simp only [relationTraces, List.all_cons, List.all_nil, Bool.true_and,
    rowTrace0_checked,
    rowTrace1_checked,
    rowTrace2_checked,
    rowTrace3_checked,
    rowTrace4_checked,
    rowTrace5_checked,
    rowTrace6_checked,
    rowTrace7_checked,
    rowTrace8_checked,
    rowTrace9_checked,
    rowTrace10_checked,
    rowTrace11_checked,
    rowTrace12_checked,
    rowTrace13_checked,
    rowTrace14_checked,
    rowTrace15_checked,
    rowTrace16_checked,
    rowTrace17_checked,
    rowTrace18_checked,
    rowTrace19_checked,
    rowTrace20_checked,
    rowTrace21_checked,
    rowTrace22_checked,
    rowTrace23_checked,
    rowTrace24_checked,
    rowTrace25_checked,
    rowTrace26_checked,
    rowTrace27_checked,
    rowTrace28_checked,
    rowTrace29_checked,
    rowTrace30_checked,
    rowTrace31_checked,
    rowTrace32_checked,
    rowTrace33_checked,
    rowTrace34_checked,
    rowTrace35_checked,
    rowTrace36_checked,
    rowTrace37_checked,
    rowTrace38_checked,
    rowTrace39_checked,
    rowTrace40_checked,
    rowTrace41_checked,
    rowTrace42_checked,
    rowTrace43_checked,
    rowTrace44_checked,
    rowTrace45_checked,
    rowTrace46_checked,
    rowTrace47_checked,
    rowTrace48_checked,
    rowTrace49_checked,
    rowTrace50_checked,
    rowTrace51_checked,
    rowTrace52_checked,
    rowTrace53_checked,
    rowTrace54_checked,
    rowTrace55_checked,
    rowTrace56_checked,
    rowTrace57_checked,
    rowTrace58_checked,
    rowTrace59_checked,
    rowTrace60_checked,
    rowTrace61_checked,
    rowTrace62_checked,
    rowTrace63_checked,
    rowTrace64_checked]

structure CheckedRow where
  factors : List CWord
  kill : evalList dmModel factors = 1

private def rowSpecValid (p : Deriv × List CWord) : Bool :=
  p.1.check && p.1.noRel &&
    decide (p.1.lhs = MpcC6WeightedTracePrefix.rightProduct p.2) &&
    decide (p.1.rhs = (.one : CWord))

private def rowSpecsBlock0 : List (Deriv × List CWord) :=
  [ (rowTrace0, rowFactors0), (rowTrace1, rowFactors1),
    (rowTrace2, rowFactors2), (rowTrace3, rowFactors3),
    (rowTrace4, rowFactors4), (rowTrace5, rowFactors5),
    (rowTrace6, rowFactors6), (rowTrace7, rowFactors7) ]

private def rowSpecsBlock1 : List (Deriv × List CWord) :=
  [ (rowTrace8, rowFactors8), (rowTrace9, rowFactors9),
    (rowTrace10, rowFactors10), (rowTrace11, rowFactors11),
    (rowTrace12, rowFactors12), (rowTrace13, rowFactors13),
    (rowTrace14, rowFactors14), (rowTrace15, rowFactors15) ]

private def rowSpecsBlock2 : List (Deriv × List CWord) :=
  [ (rowTrace16, rowFactors16), (rowTrace17, rowFactors17),
    (rowTrace18, rowFactors18), (rowTrace19, rowFactors19),
    (rowTrace20, rowFactors20), (rowTrace21, rowFactors21),
    (rowTrace22, rowFactors22), (rowTrace23, rowFactors23) ]

private def rowSpecsBlock3 : List (Deriv × List CWord) :=
  [ (rowTrace24, rowFactors24), (rowTrace25, rowFactors25),
    (rowTrace26, rowFactors26), (rowTrace27, rowFactors27),
    (rowTrace28, rowFactors28), (rowTrace29, rowFactors29),
    (rowTrace30, rowFactors30), (rowTrace31, rowFactors31) ]

private def rowSpecsBlock4 : List (Deriv × List CWord) :=
  [ (rowTrace32, rowFactors32), (rowTrace33, rowFactors33),
    (rowTrace34, rowFactors34), (rowTrace35, rowFactors35),
    (rowTrace36, rowFactors36), (rowTrace37, rowFactors37),
    (rowTrace38, rowFactors38), (rowTrace39, rowFactors39) ]

private def rowSpecsBlock5 : List (Deriv × List CWord) :=
  [ (rowTrace40, rowFactors40), (rowTrace41, rowFactors41),
    (rowTrace42, rowFactors42), (rowTrace43, rowFactors43),
    (rowTrace44, rowFactors44), (rowTrace45, rowFactors45),
    (rowTrace46, rowFactors46), (rowTrace47, rowFactors47) ]

private def rowSpecsBlock6 : List (Deriv × List CWord) :=
  [ (rowTrace48, rowFactors48), (rowTrace49, rowFactors49),
    (rowTrace50, rowFactors50), (rowTrace51, rowFactors51),
    (rowTrace52, rowFactors52), (rowTrace53, rowFactors53),
    (rowTrace54, rowFactors54), (rowTrace55, rowFactors55) ]

private def rowSpecsBlock7 : List (Deriv × List CWord) :=
  [ (rowTrace56, rowFactors56), (rowTrace57, rowFactors57),
    (rowTrace58, rowFactors58), (rowTrace59, rowFactors59),
    (rowTrace60, rowFactors60), (rowTrace61, rowFactors61),
    (rowTrace62, rowFactors62), (rowTrace63, rowFactors63) ]

private def rowSpecsBlock8 : List (Deriv × List CWord) :=
  [ (rowTrace64, rowFactors64) ]

private theorem rowSpecsBlock0_valid : rowSpecsBlock0.all rowSpecValid = true := by decide
private theorem rowSpecsBlock1_valid : rowSpecsBlock1.all rowSpecValid = true := by decide
private theorem rowSpecsBlock2_valid : rowSpecsBlock2.all rowSpecValid = true := by decide
private theorem rowSpecsBlock3_valid : rowSpecsBlock3.all rowSpecValid = true := by decide
private theorem rowSpecsBlock4_valid : rowSpecsBlock4.all rowSpecValid = true := by decide
private theorem rowSpecsBlock5_valid : rowSpecsBlock5.all rowSpecValid = true := by decide
private theorem rowSpecsBlock6_valid : rowSpecsBlock6.all rowSpecValid = true := by decide
private theorem rowSpecsBlock7_valid : rowSpecsBlock7.all rowSpecValid = true := by decide
private theorem rowSpecsBlock8_valid : rowSpecsBlock8.all rowSpecValid = true := by decide

private def rowSpecs : List (Deriv × List CWord) :=
  rowSpecsBlock0 ++ rowSpecsBlock1 ++ rowSpecsBlock2 ++ rowSpecsBlock3 ++
    rowSpecsBlock4 ++ rowSpecsBlock5 ++ rowSpecsBlock6 ++ rowSpecsBlock7 ++
    rowSpecsBlock8

private theorem rowSpecs_valid : rowSpecs.all rowSpecValid = true := by
  simp only [rowSpecs, List.all_append, rowSpecsBlock0_valid, rowSpecsBlock1_valid,
    rowSpecsBlock2_valid, rowSpecsBlock3_valid, rowSpecsBlock4_valid,
    rowSpecsBlock5_valid, rowSpecsBlock6_valid, rowSpecsBlock7_valid,
    rowSpecsBlock8_valid, Bool.true_and]

private theorem eval_rowSpec {Q : Type*} [Group Q] (M : DeepModel Q)
    (p : Deriv × List CWord) (hp : rowSpecValid p = true) :
    evalListDeep M p.2 = 1 := by
  rcases p with ⟨t, fs⟩
  simp only [rowSpecValid] at hp ⊢
  have h0 := Bool.and_eq_true_iff.mp hp
  have h1 := Bool.and_eq_true_iff.mp h0.1
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have hlhs : t.lhs = MpcC6WeightedTracePrefix.rightProduct fs :=
    of_decide_eq_true h1.2
  have hrhs : t.rhs = (.one : CWord) := of_decide_eq_true h0.2
  calc
    evalListDeep M fs =
        eval M.val (MpcC6WeightedTracePrefix.rightProduct fs) :=
      (eval_rightProductDeep M fs).symm
    _ = eval M.val t.lhs := by rw [hlhs]
    _ = eval M.val t.rhs := Deriv.soundNoRel M t h2.1 h2.2
    _ = 1 := by rw [hrhs]; rfl

private theorem eval_rowSpecs {Q : Type*} [Group Q] (M : DeepModel Q)
    (ps : List (Deriv × List CWord)) (hp : ps.all rowSpecValid = true) :
    evalListDeep M (ps.flatMap Prod.snd) = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      have hs := Bool.and_eq_true_iff.mp hp
      rw [List.flatMap_cons, evalListDeep_append, eval_rowSpec M p hs.1,
        ih hs.2, one_mul]

private def checkedRows : List CheckedRow :=
  [ ⟨rowFactors0, rowTrace0_kill⟩, ⟨rowFactors1, rowTrace1_kill⟩,
    ⟨rowFactors2, rowTrace2_kill⟩, ⟨rowFactors3, rowTrace3_kill⟩,
    ⟨rowFactors4, rowTrace4_kill⟩, ⟨rowFactors5, rowTrace5_kill⟩,
    ⟨rowFactors6, rowTrace6_kill⟩, ⟨rowFactors7, rowTrace7_kill⟩,
    ⟨rowFactors8, rowTrace8_kill⟩, ⟨rowFactors9, rowTrace9_kill⟩,
    ⟨rowFactors10, rowTrace10_kill⟩, ⟨rowFactors11, rowTrace11_kill⟩,
    ⟨rowFactors12, rowTrace12_kill⟩, ⟨rowFactors13, rowTrace13_kill⟩,
    ⟨rowFactors14, rowTrace14_kill⟩, ⟨rowFactors15, rowTrace15_kill⟩,
    ⟨rowFactors16, rowTrace16_kill⟩, ⟨rowFactors17, rowTrace17_kill⟩,
    ⟨rowFactors18, rowTrace18_kill⟩, ⟨rowFactors19, rowTrace19_kill⟩,
    ⟨rowFactors20, rowTrace20_kill⟩, ⟨rowFactors21, rowTrace21_kill⟩,
    ⟨rowFactors22, rowTrace22_kill⟩, ⟨rowFactors23, rowTrace23_kill⟩,
    ⟨rowFactors24, rowTrace24_kill⟩, ⟨rowFactors25, rowTrace25_kill⟩,
    ⟨rowFactors26, rowTrace26_kill⟩, ⟨rowFactors27, rowTrace27_kill⟩,
    ⟨rowFactors28, rowTrace28_kill⟩, ⟨rowFactors29, rowTrace29_kill⟩,
    ⟨rowFactors30, rowTrace30_kill⟩, ⟨rowFactors31, rowTrace31_kill⟩,
    ⟨rowFactors32, rowTrace32_kill⟩, ⟨rowFactors33, rowTrace33_kill⟩,
    ⟨rowFactors34, rowTrace34_kill⟩, ⟨rowFactors35, rowTrace35_kill⟩,
    ⟨rowFactors36, rowTrace36_kill⟩, ⟨rowFactors37, rowTrace37_kill⟩,
    ⟨rowFactors38, rowTrace38_kill⟩, ⟨rowFactors39, rowTrace39_kill⟩,
    ⟨rowFactors40, rowTrace40_kill⟩, ⟨rowFactors41, rowTrace41_kill⟩,
    ⟨rowFactors42, rowTrace42_kill⟩, ⟨rowFactors43, rowTrace43_kill⟩,
    ⟨rowFactors44, rowTrace44_kill⟩, ⟨rowFactors45, rowTrace45_kill⟩,
    ⟨rowFactors46, rowTrace46_kill⟩, ⟨rowFactors47, rowTrace47_kill⟩,
    ⟨rowFactors48, rowTrace48_kill⟩, ⟨rowFactors49, rowTrace49_kill⟩,
    ⟨rowFactors50, rowTrace50_kill⟩, ⟨rowFactors51, rowTrace51_kill⟩,
    ⟨rowFactors52, rowTrace52_kill⟩, ⟨rowFactors53, rowTrace53_kill⟩,
    ⟨rowFactors54, rowTrace54_kill⟩, ⟨rowFactors55, rowTrace55_kill⟩,
    ⟨rowFactors56, rowTrace56_kill⟩, ⟨rowFactors57, rowTrace57_kill⟩,
    ⟨rowFactors58, rowTrace58_kill⟩, ⟨rowFactors59, rowTrace59_kill⟩,
    ⟨rowFactors60, rowTrace60_kill⟩, ⟨rowFactors61, rowTrace61_kill⟩,
    ⟨rowFactors62, rowTrace62_kill⟩, ⟨rowFactors63, rowTrace63_kill⟩,
    ⟨rowFactors64, rowTrace64_kill⟩ ]

def relationOccurrences : List CWord :=
  [ w240, w236, w247, w167, w257,
    w259, w278, w274, w285, w303,
    w295, w297, w97, w315, w322,
    w333, w340, w335, w360, w355,
    w365, w369, w374, w371, w387,
    w383, w392, w400, w407, w402,
    w421, w423, w420, w490, w400,
    w486, w560, w553, w556, w631,
    w623, w627, w699, w387, w695,
    w207, w369, w194, w825, w360,
    w821, w893, w887, w890, w956,
    w954, w1012, w1015, w278, w1071,
    w1127, w39, w1183, w1236, w1237,
    w1289, w1290, w97, w34, w1394,
    w1183, w1446, w1504, w1507, w140,
    w1561, w144, w1614, w158, w627,
    w1719, w420, w1778, w1776, w1836,
    w1834, w1890, w203, w259, w335,
    w240, w333, w2036, w423, w623,
    w2098, w1236, w120, w365, w93,
    w887, w374, w1289, w297, w392,
    w97, w553, w86, w1394, w49,
    w402, w1446, w257, w340, w2220,
    w2322, w355, w1836, w220, w371,
    w1890, w2480, w383, w1778, w2550,
    w2551, w2622, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationPairBases : List CWord :=
  [ w257, w387, w383, w623, w333,
    w259, w340, w297, w887, w553,
    w400, w407, w2550, w360, w355,
    w392, w97, w278, w315, w274,
    w335, w240, w402, w1446, w236,
    w322, w285, w365, w247, w421,
    w369, w374, w371, w2551, w2220,
    w1778, w1836, w1890, w1236, w423,
    w1289, w1394, w627, w1561, w1071,
    w1614, w1237, w1290, w1183, w1015,
    w420, w3234, w954 ]

theorem relationOccurrences_length : relationOccurrences.length = 165 := by rfl

theorem relationOccurrences_all_depth_five :
    relationOccurrences.all (fun w => decide (w.depth = 5)) = true := by decide

private theorem relationOccurrences_all_depth_ge_five :
    relationOccurrences.all (fun w => decide (5 ≤ w.depth)) = true := by decide

private theorem relationPairBases_all_depth_five :
    relationPairBases.all (fun w => decide (5 ≤ w.depth)) = true := by decide

private theorem checkedRows_factors :
    checkedRows.flatMap CheckedRow.factors = relationOccurrences := by decide

private theorem rowSpecs_factors :
    rowSpecs.flatMap Prod.snd = relationOccurrences := by decide

private theorem eval_checkedRows (rs : List CheckedRow) :
    evalList dmModel (rs.flatMap CheckedRow.factors) = 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      rw [List.flatMap_cons, evalList_append, r.kill, ih, one_mul]

theorem eval_relationOccurrences_eq_one : evalList dmModel relationOccurrences = 1 := by
  rw [← checkedRows_factors]
  exact eval_checkedRows checkedRows

theorem eval_relationOccurrences_eq_one_noRel {Q : Type*} [Group Q]
    (M : DeepModel Q) : evalListDeep M relationOccurrences = 1 := by
  rw [← rowSpecs_factors]
  exact eval_rowSpecs M rowSpecs rowSpecs_valid

private def relationOrder0 : List CWord :=
  [ w240, w236, w247, w167, w257,
    w259, w278, w274, w285, w303,
    w295, w297, w97, w315, w322,
    w333, w340, w335, w360, w355,
    w365, w369, w374, w371, w387,
    w383, w392, w400, w407, w402,
    w421, w423, w420, w490, w400,
    w486, w560, w553, w556, w631,
    w623, w627, w699, w387, w695,
    w207, w369, w194, w825, w360,
    w821, w893, w887, w890, w956,
    w954, w1012, w1015, w278, w1071,
    w1127, w39, w1183, w1236, w1237,
    w1289, w1290, w97, w34, w1394,
    w1183, w1446, w1504, w1507, w140,
    w1561, w144, w1614, w158, w627,
    w1719, w420, w1778, w1776, w1836,
    w1834, w1890, w203, w259, w335,
    w240, w333, w2036, w423, w623,
    w2098, w1236, w120, w365, w93,
    w887, w374, w1289, w297, w392,
    w97, w553, w86, w1394, w49,
    w402, w1446, w257, w340, w2220,
    w2322, w355, w1836, w220, w371,
    w1890, w2480, w383, w1778, w2550,
    w2551, w2622, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationOrder1 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w303, w295,
    w297, w97, w315, w322, w333,
    w340, w335, w360, w355, w365,
    w369, w374, w371, w387, w383,
    w392, w400, w407, w402, w421,
    w423, w420, w490, w400, w486,
    w560, w553, w556, w623, w627,
    w387, w695, w207, w369, w194,
    w825, w360, w821, w887, w890,
    w956, w954, w1012, w1015, w278,
    w1071, w1127, w39, w1183, w1236,
    w1237, w1289, w1290, w97, w34,
    w1394, w1183, w1446, w1504, w1507,
    w140, w1561, w144, w1614, w158,
    w627, w1719, w420, w1778, w1776,
    w1836, w1834, w1890, w203, w259,
    w335, w240, w333, w2036, w423,
    w623, w2098, w1236, w120, w365,
    w93, w887, w374, w1289, w297,
    w392, w97, w553, w86, w1394,
    w49, w402, w1446, w257, w340,
    w2220, w2322, w355, w1836, w220,
    w371, w1890, w383, w1778, w2550,
    w2551, w2622, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationOrder2 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w97,
    w315, w322, w333, w340, w335,
    w360, w355, w365, w369, w374,
    w371, w387, w383, w392, w400,
    w407, w402, w421, w423, w420,
    w400, w486, w553, w556, w623,
    w627, w387, w695, w207, w369,
    w194, w825, w360, w821, w887,
    w890, w956, w954, w1012, w1015,
    w278, w1071, w1127, w39, w1183,
    w1236, w1237, w1289, w1290, w97,
    w34, w1394, w1183, w1446, w1504,
    w1507, w140, w1561, w144, w1614,
    w158, w627, w1719, w420, w1778,
    w1776, w1836, w1834, w1890, w203,
    w259, w335, w240, w333, w2036,
    w423, w623, w2098, w1236, w120,
    w365, w93, w887, w374, w1289,
    w297, w392, w97, w553, w86,
    w1394, w49, w402, w1446, w257,
    w340, w2220, w2322, w355, w1836,
    w220, w371, w1890, w383, w1778,
    w2550, w2551, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationOrder3 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w97,
    w315, w322, w333, w340, w335,
    w360, w355, w365, w369, w374,
    w371, w387, w383, w392, w400,
    w407, w402, w421, w423, w420,
    w400, w486, w553, w556, w623,
    w627, w387, w695, w207, w369,
    w194, w360, w821, w887, w890,
    w956, w954, w1012, w1015, w278,
    w1071, w1127, w39, w1183, w1236,
    w1237, w1289, w1290, w97, w34,
    w1394, w1183, w1446, w1504, w1507,
    w140, w1561, w144, w1614, w158,
    w627, w1719, w420, w1778, w1776,
    w1836, w1834, w1890, w203, w259,
    w335, w240, w333, w2036, w423,
    w623, w2098, w1236, w365, w93,
    w887, w374, w1289, w297, w392,
    w97, w553, w86, w1394, w402,
    w1446, w257, w340, w2220, w355,
    w1836, w371, w1890, w383, w1778,
    w2550, w2551, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationOrder4 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w627,
    w387, w695, w369, w194, w360,
    w821, w887, w890, w956, w954,
    w1015, w278, w1071, w1127, w1183,
    w1236, w1237, w1289, w1290, w97,
    w34, w1394, w1183, w1446, w1504,
    w1507, w140, w1561, w144, w1614,
    w158, w627, w1719, w420, w1778,
    w1776, w1836, w1834, w1890, w203,
    w259, w335, w240, w333, w2036,
    w423, w623, w2098, w1236, w365,
    w887, w374, w1289, w297, w392,
    w97, w553, w86, w1394, w402,
    w1446, w257, w340, w2220, w355,
    w1836, w371, w1890, w383, w1778,
    w2550, w2551, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationOrder5 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012,
    w2098, w2036, w86, w140, w2956,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w627,
    w387, w695, w369, w194, w360,
    w821, w887, w890, w956, w954,
    w1015, w278, w1071, w1127, w1183,
    w1236, w1237, w1289, w1290, w97,
    w34, w1394, w1183, w1446, w1504,
    w1507, w1561, w144, w1614, w158,
    w627, w1719, w420, w1778, w1776,
    w1836, w1834, w1890, w203, w259,
    w335, w240, w333, w423, w623,
    w1236, w365, w887, w374, w1289,
    w297, w392, w97, w553, w1394,
    w402, w1446, w257, w340, w2220,
    w355, w1836, w371, w1890, w383,
    w1778, w2550, w2551, w407, w162,
    w285, w2551, w274, w151, w421,
    w2826, w247, w2220, w236, w2899,
    w322, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationOrder6 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012,
    w2098, w2036, w86, w140, w2956,
    w144, w1504, w158, w148, w151,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w627,
    w387, w695, w369, w194, w360,
    w821, w887, w890, w956, w954,
    w1015, w278, w1071, w1127, w1183,
    w1236, w1237, w1289, w1290, w97,
    w34, w1394, w1183, w1446, w1507,
    w1561, w1614, w627, w1719, w420,
    w1778, w1776, w1836, w1834, w1890,
    w203, w259, w335, w240, w333,
    w423, w623, w1236, w365, w887,
    w374, w1289, w297, w392, w97,
    w553, w1394, w402, w1446, w257,
    w340, w2220, w355, w1836, w371,
    w1890, w383, w1778, w2550, w2551,
    w407, w162, w285, w2551, w274,
    w421, w2826, w247, w2220, w236,
    w2899, w322, w315, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationOrder7 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012,
    w2098, w2036, w86, w140, w2956,
    w144, w1504, w158, w148, w151,
    w2899, w2826, w1719, w162, w1127,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w627,
    w387, w695, w369, w194, w360,
    w821, w887, w890, w956, w954,
    w1015, w278, w1071, w1183, w1236,
    w1237, w1289, w1290, w97, w34,
    w1394, w1183, w1446, w1507, w1561,
    w1614, w627, w420, w1778, w1776,
    w1836, w1834, w1890, w203, w259,
    w335, w240, w333, w423, w623,
    w1236, w365, w887, w374, w1289,
    w297, w392, w97, w553, w1394,
    w402, w1446, w257, w340, w2220,
    w355, w1836, w371, w1890, w383,
    w1778, w2550, w2551, w407, w285,
    w2551, w274, w421, w247, w2220,
    w236, w322, w315, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationOrder8 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012,
    w2098, w2036, w86, w140, w2956,
    w144, w1504, w158, w148, w151,
    w2899, w2826, w1719, w162, w1127,
    w956, w3252, w1776, w695, w627,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w387,
    w369, w194, w360, w821, w887,
    w890, w954, w1015, w278, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w97, w34, w1394, w1183, w1446,
    w1507, w1561, w1614, w627, w420,
    w1778, w1836, w1834, w1890, w203,
    w259, w335, w240, w333, w423,
    w623, w1236, w365, w887, w374,
    w1289, w297, w392, w97, w553,
    w1394, w402, w1446, w257, w340,
    w2220, w355, w1836, w371, w1890,
    w383, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w3152, w954, w3148, w3218, w1015,
    w3215, w183, w3234, w173, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationOrder9 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012,
    w2098, w2036, w86, w140, w2956,
    w144, w1504, w158, w148, w151,
    w2899, w2826, w1719, w162, w1127,
    w956, w3252, w1776, w695, w627,
    w890, w556, w486, w3218, w1834,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w553, w623, w387, w369, w194,
    w360, w821, w887, w954, w1015,
    w278, w1071, w1183, w1236, w1237,
    w1289, w1290, w97, w34, w1394,
    w1183, w1446, w1507, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w203, w259, w335, w240, w333,
    w423, w623, w1236, w365, w887,
    w374, w1289, w297, w392, w97,
    w553, w1394, w402, w1446, w257,
    w340, w2220, w355, w1836, w371,
    w1890, w383, w1778, w2550, w2551,
    w407, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w2550, w3152, w954, w3148, w1015,
    w3215, w183, w3234, w173, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationOrder10 : List CWord :=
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
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w553, w623, w387, w369, w194,
    w360, w887, w954, w1015, w278,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w97, w1394, w1183, w1446,
    w1507, w1561, w1614, w627, w420,
    w1778, w1836, w1890, w259, w335,
    w240, w333, w423, w623, w1236,
    w365, w887, w374, w1289, w297,
    w392, w97, w553, w1394, w402,
    w1446, w257, w340, w2220, w355,
    w1836, w371, w1890, w383, w1778,
    w2550, w2551, w407, w285, w2551,
    w274, w421, w247, w2220, w236,
    w322, w315, w2550, w954, w3148,
    w1015, w3215, w3234, w173, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationOrder11 : List CWord :=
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
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w553, w623, w387, w369, w360,
    w887, w954, w1015, w278, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w97, w1394, w1183, w1446, w1561,
    w1614, w627, w420, w1778, w1836,
    w1890, w259, w335, w240, w333,
    w423, w623, w1236, w365, w887,
    w374, w1289, w297, w392, w97,
    w553, w1394, w402, w1446, w257,
    w340, w2220, w355, w1836, w371,
    w1890, w383, w1778, w2550, w2551,
    w407, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w2550, w954, w3148, w1015, w3215,
    w3234, w173, w1071, w627, w1237,
    w1614, w3234, w136, w1561, w1290 ]

private def relationOrder12 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w240, w236, w247, w259, w278,
    w274, w285, w297, w315, w322,
    w333, w340, w335, w360, w355,
    w365, w369, w374, w371, w387,
    w383, w392, w400, w407, w402,
    w421, w423, w420, w400, w553,
    w623, w387, w369, w360, w887,
    w954, w1015, w278, w1071, w1183,
    w1236, w1237, w1289, w1290, w97,
    w1394, w1183, w1446, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w259, w335, w240, w333, w423,
    w623, w1236, w365, w887, w374,
    w1289, w297, w392, w97, w553,
    w1394, w402, w1446, w257, w340,
    w2220, w355, w1836, w371, w1890,
    w383, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder13 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w240, w236, w247, w259, w278,
    w274, w285, w297, w315, w322,
    w333, w340, w335, w360, w355,
    w365, w369, w374, w371, w392,
    w400, w407, w402, w421, w423,
    w420, w400, w553, w623, w369,
    w360, w887, w954, w1015, w278,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w97, w1394, w1183, w1446,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w259, w335, w240,
    w333, w423, w623, w1236, w365,
    w887, w374, w1289, w297, w392,
    w97, w553, w1394, w402, w1446,
    w340, w2220, w355, w1836, w371,
    w1890, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder14 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w240, w236, w247, w278, w274,
    w285, w297, w315, w322, w340,
    w335, w360, w355, w365, w369,
    w374, w371, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w553, w369, w360, w887, w954,
    w1015, w278, w1071, w1183, w1236,
    w1237, w1289, w1290, w97, w1394,
    w1183, w1446, w1561, w1614, w627,
    w420, w1778, w1836, w1890, w259,
    w335, w240, w423, w1236, w365,
    w887, w374, w1289, w297, w392,
    w97, w553, w1394, w402, w1446,
    w340, w2220, w355, w1836, w371,
    w1890, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder15 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w240, w236, w247, w278, w274,
    w285, w315, w322, w335, w360,
    w355, w365, w369, w374, w371,
    w392, w400, w407, w402, w421,
    w423, w420, w400, w553, w369,
    w360, w887, w954, w1015, w278,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w97, w1394, w1183, w1446,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w335, w240, w423,
    w1236, w365, w887, w374, w1289,
    w392, w97, w553, w1394, w402,
    w1446, w2220, w355, w1836, w371,
    w1890, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder16 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w240, w236, w247, w278, w274,
    w285, w315, w322, w335, w360,
    w355, w365, w369, w374, w371,
    w392, w407, w402, w421, w423,
    w420, w400, w369, w360, w954,
    w1015, w278, w1071, w1183, w1236,
    w1237, w1289, w1290, w97, w1394,
    w1183, w1446, w1561, w1614, w627,
    w420, w1778, w1836, w1890, w335,
    w240, w423, w1236, w365, w374,
    w1289, w392, w97, w1394, w402,
    w1446, w2220, w355, w1836, w371,
    w1890, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder17 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w240, w236, w247, w278, w274,
    w285, w315, w322, w335, w360,
    w355, w365, w369, w374, w371,
    w392, w402, w421, w423, w420,
    w369, w360, w954, w1015, w278,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w97, w1394, w1183, w1446,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w335, w240, w423,
    w1236, w365, w374, w1289, w392,
    w97, w1394, w402, w1446, w2220,
    w355, w1836, w371, w1890, w1778,
    w2551, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder18 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w240, w236, w247, w278, w274,
    w285, w315, w322, w335, w365,
    w369, w374, w371, w402, w421,
    w423, w420, w369, w954, w1015,
    w278, w1071, w1183, w1236, w1237,
    w1289, w1290, w97, w1394, w1183,
    w1446, w1561, w1614, w627, w420,
    w1778, w1836, w1890, w335, w240,
    w423, w1236, w365, w374, w1289,
    w392, w97, w1394, w402, w1446,
    w2220, w1836, w371, w1890, w1778,
    w2551, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder19 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w240, w236, w247, w274, w285,
    w315, w322, w335, w365, w369,
    w374, w371, w402, w421, w423,
    w420, w369, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1446, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w335, w240, w423, w1236, w365,
    w374, w1289, w1394, w402, w1446,
    w2220, w1836, w371, w1890, w1778,
    w2551, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder20 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w240, w236, w247, w285, w322,
    w365, w369, w374, w371, w402,
    w421, w423, w420, w369, w954,
    w1015, w1071, w1183, w1236, w1237,
    w1289, w1290, w1394, w1183, w1446,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w335, w240, w423,
    w1236, w365, w374, w1289, w1394,
    w402, w1446, w2220, w1836, w371,
    w1890, w1778, w2551, w285, w2551,
    w421, w247, w2220, w236, w322,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder21 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w236, w247, w285, w322, w365,
    w369, w374, w371, w421, w423,
    w420, w369, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1446, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w423, w1236, w365, w374, w1289,
    w1394, w1446, w2220, w1836, w371,
    w1890, w1778, w2551, w285, w2551,
    w421, w247, w2220, w236, w322,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder22 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w247, w285, w365, w369, w374,
    w371, w421, w423, w420, w369,
    w954, w1015, w1071, w1183, w1236,
    w1237, w1289, w1290, w1394, w1183,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w423, w1236, w365,
    w374, w1289, w1394, w2220, w1836,
    w371, w1890, w1778, w2551, w285,
    w2551, w421, w247, w2220, w322,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder23 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w369, w374, w371, w421,
    w423, w420, w369, w954, w1015,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w1394, w1183, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w423, w1236, w374, w1289, w1394,
    w2220, w1836, w371, w1890, w1778,
    w2551, w2551, w421, w247, w2220,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder24 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w374, w371, w423, w420, w369,
    w954, w1015, w1071, w1183, w1236,
    w1237, w1289, w1290, w1394, w1183,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w423, w1236, w374,
    w1289, w1394, w2220, w1836, w371,
    w1890, w1778, w2551, w2551, w2220,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder25 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w423, w420, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1561, w1614, w627,
    w420, w1778, w1836, w1890, w423,
    w1236, w1289, w1394, w2220, w1836,
    w1890, w1778, w2551, w2551, w2220,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder26 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w423, w420, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1561, w1614, w627,
    w420, w1836, w1890, w423, w1236,
    w1289, w1394, w1836, w1890, w1778,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder27 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w1778, w1836, w1836, w1890, w1890,
    w423, w420, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1561, w1614, w627,
    w420, w423, w1236, w1289, w1394,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder28 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w1778, w1836, w1836, w1890, w1890,
    w1236, w1236, w423, w423, w1289,
    w420, w954, w1015, w1071, w1183,
    w1237, w1290, w1394, w1183, w1561,
    w1614, w627, w420, w1289, w1394,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder29 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w1778, w1836, w1836, w1890, w1890,
    w1236, w1236, w423, w423, w1289,
    w1289, w1394, w1394, w627, w627,
    w420, w954, w1015, w1071, w1183,
    w1237, w1290, w1183, w1561, w1614,
    w420, w954, w1015, w3234, w1071,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationOrder30 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w1778, w1836, w1836, w1890, w1890,
    w1236, w1236, w423, w423, w1289,
    w1289, w1394, w1394, w627, w627,
    w1561, w1561, w1071, w1071, w1614,
    w420, w954, w1015, w1183, w1237,
    w1290, w1183, w420, w954, w1015,
    w3234, w1237, w1614, w3234, w1290 ]

private def relationOrder31 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w1778, w1836, w1836, w1890, w1890,
    w1236, w1236, w423, w423, w1289,
    w1289, w1394, w1394, w627, w627,
    w1561, w1561, w1071, w1071, w1614,
    w1614, w1237, w1237, w1290, w1290,
    w420, w954, w1015, w1183, w1183,
    w420, w954, w1015, w3234, w3234 ]

private def relationOrder32 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w1778, w1836, w1836, w1890, w1890,
    w1236, w1236, w423, w423, w1289,
    w1289, w1394, w1394, w627, w627,
    w1561, w1561, w1071, w1071, w1614,
    w1614, w1237, w1237, w1290, w1290,
    w1183, w1183, w1015, w1015, w420,
    w954, w420, w954, w3234, w3234 ]

private def relationOrder33 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w1778, w1836, w1836, w1890, w1890,
    w1236, w1236, w423, w423, w1289,
    w1289, w1394, w1394, w627, w627,
    w1561, w1561, w1071, w1071, w1614,
    w1614, w1237, w1237, w1290, w1290,
    w1183, w1183, w1015, w1015, w420,
    w420, w3234, w3234, w954, w954 ]

private def relationPrefix0 : List CWord :=
  []

private def relationLeft0 : List CWord :=
  [ w240, w236, w247, w167, w257,
    w259, w278, w274, w285, w303,
    w295, w297, w97, w315, w322,
    w333, w340, w335, w360, w355,
    w365, w369, w374, w371, w387,
    w383, w392, w400, w407, w402,
    w421, w423, w420, w490, w400,
    w486, w560, w553, w556, w631,
    w623, w627, w699, w387, w695,
    w207, w369, w194, w825, w360,
    w821, w893, w887, w890, w956,
    w954, w1012, w1015, w278, w1071,
    w1127, w39, w1183, w1236, w1237,
    w1289, w1290, w97, w34, w1394,
    w1183, w1446, w1504, w1507, w140,
    w1561, w144, w1614, w158, w627,
    w1719, w420, w1778, w1776, w1836,
    w1834, w1890, w203, w259, w335,
    w240, w333, w2036, w423, w623,
    w2098, w1236, w120, w365, w93,
    w887, w374, w1289, w297, w392,
    w97, w553, w86, w1394, w49,
    w402, w1446, w257, w340, w2220,
    w2322, w355, w1836, w220, w371,
    w1890, w2480, w383, w1778, w2550,
    w2551, w2622, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationRight0 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w303, w295,
    w297, w97, w315, w322, w333,
    w340, w335, w360, w355, w365,
    w369, w374, w371, w387, w383,
    w392, w400, w407, w402, w421,
    w423, w420, w490, w400, w486,
    w560, w553, w556, w623, w627,
    w387, w695, w207, w369, w194,
    w825, w360, w821, w887, w890,
    w956, w954, w1012, w1015, w278,
    w1071, w1127, w39, w1183, w1236,
    w1237, w1289, w1290, w97, w34,
    w1394, w1183, w1446, w1504, w1507,
    w140, w1561, w144, w1614, w158,
    w627, w1719, w420, w1778, w1776,
    w1836, w1834, w1890, w203, w259,
    w335, w240, w333, w2036, w423,
    w623, w2098, w1236, w120, w365,
    w93, w887, w374, w1289, w297,
    w392, w97, w553, w86, w1394,
    w49, w402, w1446, w257, w340,
    w2220, w2322, w355, w1836, w220,
    w371, w1890, w383, w1778, w2550,
    w2551, w2622, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationPrefix1 : List CWord :=
  [ w2480, w699, w631, w167, w893 ]

private def relationLeft1 : List CWord :=
  [ w240, w236, w247, w257, w259,
    w278, w274, w285, w303, w295,
    w297, w97, w315, w322, w333,
    w340, w335, w360, w355, w365,
    w369, w374, w371, w387, w383,
    w392, w400, w407, w402, w421,
    w423, w420, w490, w400, w486,
    w560, w553, w556, w623, w627,
    w387, w695, w207, w369, w194,
    w825, w360, w821, w887, w890,
    w956, w954, w1012, w1015, w278,
    w1071, w1127, w39, w1183, w1236,
    w1237, w1289, w1290, w97, w34,
    w1394, w1183, w1446, w1504, w1507,
    w140, w1561, w144, w1614, w158,
    w627, w1719, w420, w1778, w1776,
    w1836, w1834, w1890, w203, w259,
    w335, w240, w333, w2036, w423,
    w623, w2098, w1236, w120, w365,
    w93, w887, w374, w1289, w297,
    w392, w97, w553, w86, w1394,
    w49, w402, w1446, w257, w340,
    w2220, w2322, w355, w1836, w220,
    w371, w1890, w383, w1778, w2550,
    w2551, w2622, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationRight1 : List CWord :=
  [ w303, w295, w560, w2622, w490,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w97,
    w315, w322, w333, w340, w335,
    w360, w355, w365, w369, w374,
    w371, w387, w383, w392, w400,
    w407, w402, w421, w423, w420,
    w400, w486, w553, w556, w623,
    w627, w387, w695, w207, w369,
    w194, w825, w360, w821, w887,
    w890, w956, w954, w1012, w1015,
    w278, w1071, w1127, w39, w1183,
    w1236, w1237, w1289, w1290, w97,
    w34, w1394, w1183, w1446, w1504,
    w1507, w140, w1561, w144, w1614,
    w158, w627, w1719, w420, w1778,
    w1776, w1836, w1834, w1890, w203,
    w259, w335, w240, w333, w2036,
    w423, w623, w2098, w1236, w120,
    w365, w93, w887, w374, w1289,
    w297, w392, w97, w553, w86,
    w1394, w49, w402, w1446, w257,
    w340, w2220, w2322, w355, w1836,
    w220, w371, w1890, w383, w1778,
    w2550, w2551, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationPrefix2 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490 ]

private def relationLeft2 : List CWord :=
  [ w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w97,
    w315, w322, w333, w340, w335,
    w360, w355, w365, w369, w374,
    w371, w387, w383, w392, w400,
    w407, w402, w421, w423, w420,
    w400, w486, w553, w556, w623,
    w627, w387, w695, w207, w369,
    w194, w825, w360, w821, w887,
    w890, w956, w954, w1012, w1015,
    w278, w1071, w1127, w39, w1183,
    w1236, w1237, w1289, w1290, w97,
    w34, w1394, w1183, w1446, w1504,
    w1507, w140, w1561, w144, w1614,
    w158, w627, w1719, w420, w1778,
    w1776, w1836, w1834, w1890, w203,
    w259, w335, w240, w333, w2036,
    w423, w623, w2098, w1236, w120,
    w365, w93, w887, w374, w1289,
    w297, w392, w97, w553, w86,
    w1394, w49, w402, w1446, w257,
    w340, w2220, w2322, w355, w1836,
    w220, w371, w1890, w383, w1778,
    w2550, w2551, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationRight2 : List CWord :=
  [ w2322, w825, w49, w120, w220,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w97,
    w315, w322, w333, w340, w335,
    w360, w355, w365, w369, w374,
    w371, w387, w383, w392, w400,
    w407, w402, w421, w423, w420,
    w400, w486, w553, w556, w623,
    w627, w387, w695, w207, w369,
    w194, w360, w821, w887, w890,
    w956, w954, w1012, w1015, w278,
    w1071, w1127, w39, w1183, w1236,
    w1237, w1289, w1290, w97, w34,
    w1394, w1183, w1446, w1504, w1507,
    w140, w1561, w144, w1614, w158,
    w627, w1719, w420, w1778, w1776,
    w1836, w1834, w1890, w203, w259,
    w335, w240, w333, w2036, w423,
    w623, w2098, w1236, w365, w93,
    w887, w374, w1289, w297, w392,
    w97, w553, w86, w1394, w402,
    w1446, w257, w340, w2220, w355,
    w1836, w371, w1890, w383, w1778,
    w2550, w2551, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationPrefix3 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220 ]

private def relationLeft3 : List CWord :=
  [ w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w97,
    w315, w322, w333, w340, w335,
    w360, w355, w365, w369, w374,
    w371, w387, w383, w392, w400,
    w407, w402, w421, w423, w420,
    w400, w486, w553, w556, w623,
    w627, w387, w695, w207, w369,
    w194, w360, w821, w887, w890,
    w956, w954, w1012, w1015, w278,
    w1071, w1127, w39, w1183, w1236,
    w1237, w1289, w1290, w97, w34,
    w1394, w1183, w1446, w1504, w1507,
    w140, w1561, w144, w1614, w158,
    w627, w1719, w420, w1778, w1776,
    w1836, w1834, w1890, w203, w259,
    w335, w240, w333, w2036, w423,
    w623, w2098, w1236, w365, w93,
    w887, w374, w1289, w297, w392,
    w97, w553, w86, w1394, w402,
    w1446, w257, w340, w2220, w355,
    w1836, w371, w1890, w383, w1778,
    w2550, w2551, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationRight3 : List CWord :=
  [ w207, w97, w39, w93, w1012,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w627,
    w387, w695, w369, w194, w360,
    w821, w887, w890, w956, w954,
    w1015, w278, w1071, w1127, w1183,
    w1236, w1237, w1289, w1290, w97,
    w34, w1394, w1183, w1446, w1504,
    w1507, w140, w1561, w144, w1614,
    w158, w627, w1719, w420, w1778,
    w1776, w1836, w1834, w1890, w203,
    w259, w335, w240, w333, w2036,
    w423, w623, w2098, w1236, w365,
    w887, w374, w1289, w297, w392,
    w97, w553, w86, w1394, w402,
    w1446, w257, w340, w2220, w355,
    w1836, w371, w1890, w383, w1778,
    w2550, w2551, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationPrefix4 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012 ]

private def relationLeft4 : List CWord :=
  [ w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w627,
    w387, w695, w369, w194, w360,
    w821, w887, w890, w956, w954,
    w1015, w278, w1071, w1127, w1183,
    w1236, w1237, w1289, w1290, w97,
    w34, w1394, w1183, w1446, w1504,
    w1507, w140, w1561, w144, w1614,
    w158, w627, w1719, w420, w1778,
    w1776, w1836, w1834, w1890, w203,
    w259, w335, w240, w333, w2036,
    w423, w623, w2098, w1236, w365,
    w887, w374, w1289, w297, w392,
    w97, w553, w86, w1394, w402,
    w1446, w257, w340, w2220, w355,
    w1836, w371, w1890, w383, w1778,
    w2550, w2551, w407, w162, w285,
    w2551, w274, w151, w421, w2826,
    w247, w2220, w236, w2899, w322,
    w2956, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationRight4 : List CWord :=
  [ w2098, w2036, w86, w140, w2956,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w627,
    w387, w695, w369, w194, w360,
    w821, w887, w890, w956, w954,
    w1015, w278, w1071, w1127, w1183,
    w1236, w1237, w1289, w1290, w97,
    w34, w1394, w1183, w1446, w1504,
    w1507, w1561, w144, w1614, w158,
    w627, w1719, w420, w1778, w1776,
    w1836, w1834, w1890, w203, w259,
    w335, w240, w333, w423, w623,
    w1236, w365, w887, w374, w1289,
    w297, w392, w97, w553, w1394,
    w402, w1446, w257, w340, w2220,
    w355, w1836, w371, w1890, w383,
    w1778, w2550, w2551, w407, w162,
    w285, w2551, w274, w151, w421,
    w2826, w247, w2220, w236, w2899,
    w322, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationPrefix5 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012,
    w2098, w2036, w86, w140, w2956 ]

private def relationLeft5 : List CWord :=
  [ w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w627,
    w387, w695, w369, w194, w360,
    w821, w887, w890, w956, w954,
    w1015, w278, w1071, w1127, w1183,
    w1236, w1237, w1289, w1290, w97,
    w34, w1394, w1183, w1446, w1504,
    w1507, w1561, w144, w1614, w158,
    w627, w1719, w420, w1778, w1776,
    w1836, w1834, w1890, w203, w259,
    w335, w240, w333, w423, w623,
    w1236, w365, w887, w374, w1289,
    w297, w392, w97, w553, w1394,
    w402, w1446, w257, w340, w2220,
    w355, w1836, w371, w1890, w383,
    w1778, w2550, w2551, w407, w162,
    w285, w2551, w274, w151, w421,
    w2826, w247, w2220, w236, w2899,
    w322, w315, w148, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationRight5 : List CWord :=
  [ w144, w1504, w158, w148, w151,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w627,
    w387, w695, w369, w194, w360,
    w821, w887, w890, w956, w954,
    w1015, w278, w1071, w1127, w1183,
    w1236, w1237, w1289, w1290, w97,
    w34, w1394, w1183, w1446, w1507,
    w1561, w1614, w627, w1719, w420,
    w1778, w1776, w1836, w1834, w1890,
    w203, w259, w335, w240, w333,
    w423, w623, w1236, w365, w887,
    w374, w1289, w297, w392, w97,
    w553, w1394, w402, w1446, w257,
    w340, w2220, w355, w1836, w371,
    w1890, w383, w1778, w2550, w2551,
    w407, w162, w285, w2551, w274,
    w421, w2826, w247, w2220, w236,
    w2899, w322, w315, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationPrefix6 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012,
    w2098, w2036, w86, w140, w2956,
    w144, w1504, w158, w148, w151 ]

private def relationLeft6 : List CWord :=
  [ w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w627,
    w387, w695, w369, w194, w360,
    w821, w887, w890, w956, w954,
    w1015, w278, w1071, w1127, w1183,
    w1236, w1237, w1289, w1290, w97,
    w34, w1394, w1183, w1446, w1507,
    w1561, w1614, w627, w1719, w420,
    w1778, w1776, w1836, w1834, w1890,
    w203, w259, w335, w240, w333,
    w423, w623, w1236, w365, w887,
    w374, w1289, w297, w392, w97,
    w553, w1394, w402, w1446, w257,
    w340, w2220, w355, w1836, w371,
    w1890, w383, w1778, w2550, w2551,
    w407, w162, w285, w2551, w274,
    w421, w2826, w247, w2220, w236,
    w2899, w322, w315, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationRight6 : List CWord :=
  [ w2899, w2826, w1719, w162, w1127,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w627,
    w387, w695, w369, w194, w360,
    w821, w887, w890, w956, w954,
    w1015, w278, w1071, w1183, w1236,
    w1237, w1289, w1290, w97, w34,
    w1394, w1183, w1446, w1507, w1561,
    w1614, w627, w420, w1778, w1776,
    w1836, w1834, w1890, w203, w259,
    w335, w240, w333, w423, w623,
    w1236, w365, w887, w374, w1289,
    w297, w392, w97, w553, w1394,
    w402, w1446, w257, w340, w2220,
    w355, w1836, w371, w1890, w383,
    w1778, w2550, w2551, w407, w285,
    w2551, w274, w421, w247, w2220,
    w236, w322, w315, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationPrefix7 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012,
    w2098, w2036, w86, w140, w2956,
    w144, w1504, w158, w148, w151,
    w2899, w2826, w1719, w162, w1127 ]

private def relationLeft7 : List CWord :=
  [ w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w627,
    w387, w695, w369, w194, w360,
    w821, w887, w890, w956, w954,
    w1015, w278, w1071, w1183, w1236,
    w1237, w1289, w1290, w97, w34,
    w1394, w1183, w1446, w1507, w1561,
    w1614, w627, w420, w1778, w1776,
    w1836, w1834, w1890, w203, w259,
    w335, w240, w333, w423, w623,
    w1236, w365, w887, w374, w1289,
    w297, w392, w97, w553, w1394,
    w402, w1446, w257, w340, w2220,
    w355, w1836, w371, w1890, w383,
    w1778, w2550, w2551, w407, w285,
    w2551, w274, w421, w247, w2220,
    w236, w322, w315, w2550, w3152,
    w954, w3148, w3218, w1015, w3215,
    w183, w3234, w173, w3252, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationRight7 : List CWord :=
  [ w956, w3252, w1776, w695, w627,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w387,
    w369, w194, w360, w821, w887,
    w890, w954, w1015, w278, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w97, w34, w1394, w1183, w1446,
    w1507, w1561, w1614, w627, w420,
    w1778, w1836, w1834, w1890, w203,
    w259, w335, w240, w333, w423,
    w623, w1236, w365, w887, w374,
    w1289, w297, w392, w97, w553,
    w1394, w402, w1446, w257, w340,
    w2220, w355, w1836, w371, w1890,
    w383, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w3152, w954, w3148, w3218, w1015,
    w3215, w183, w3234, w173, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationPrefix8 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012,
    w2098, w2036, w86, w140, w2956,
    w144, w1504, w158, w148, w151,
    w2899, w2826, w1719, w162, w1127,
    w956, w3252, w1776, w695, w627 ]

private def relationLeft8 : List CWord :=
  [ w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w486, w553, w556, w623, w387,
    w369, w194, w360, w821, w887,
    w890, w954, w1015, w278, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w97, w34, w1394, w1183, w1446,
    w1507, w1561, w1614, w627, w420,
    w1778, w1836, w1834, w1890, w203,
    w259, w335, w240, w333, w423,
    w623, w1236, w365, w887, w374,
    w1289, w297, w392, w97, w553,
    w1394, w402, w1446, w257, w340,
    w2220, w355, w1836, w371, w1890,
    w383, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w3152, w954, w3148, w3218, w1015,
    w3215, w183, w3234, w173, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationRight8 : List CWord :=
  [ w890, w556, w486, w3218, w1834,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w553, w623, w387, w369, w194,
    w360, w821, w887, w954, w1015,
    w278, w1071, w1183, w1236, w1237,
    w1289, w1290, w97, w34, w1394,
    w1183, w1446, w1507, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w203, w259, w335, w240, w333,
    w423, w623, w1236, w365, w887,
    w374, w1289, w297, w392, w97,
    w553, w1394, w402, w1446, w257,
    w340, w2220, w355, w1836, w371,
    w1890, w383, w1778, w2550, w2551,
    w407, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w2550, w3152, w954, w3148, w1015,
    w3215, w183, w3234, w173, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationPrefix9 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012,
    w2098, w2036, w86, w140, w2956,
    w144, w1504, w158, w148, w151,
    w2899, w2826, w1719, w162, w1127,
    w956, w3252, w1776, w695, w627,
    w890, w556, w486, w3218, w1834 ]

private def relationLeft9 : List CWord :=
  [ w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w553, w623, w387, w369, w194,
    w360, w821, w887, w954, w1015,
    w278, w1071, w1183, w1236, w1237,
    w1289, w1290, w97, w34, w1394,
    w1183, w1446, w1507, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w203, w259, w335, w240, w333,
    w423, w623, w1236, w365, w887,
    w374, w1289, w297, w392, w97,
    w553, w1394, w402, w1446, w257,
    w340, w2220, w355, w1836, w371,
    w1890, w383, w1778, w2550, w2551,
    w407, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w2550, w3152, w954, w3148, w1015,
    w3215, w183, w3234, w173, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationRight9 : List CWord :=
  [ w821, w34, w183, w203, w3152,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w553, w623, w387, w369, w194,
    w360, w887, w954, w1015, w278,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w97, w1394, w1183, w1446,
    w1507, w1561, w1614, w627, w420,
    w1778, w1836, w1890, w259, w335,
    w240, w333, w423, w623, w1236,
    w365, w887, w374, w1289, w297,
    w392, w97, w553, w1394, w402,
    w1446, w257, w340, w2220, w355,
    w1836, w371, w1890, w383, w1778,
    w2550, w2551, w407, w285, w2551,
    w274, w421, w247, w2220, w236,
    w322, w315, w2550, w954, w3148,
    w1015, w3215, w3234, w173, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationPrefix10 : List CWord :=
  [ w2480, w699, w631, w167, w893,
    w303, w295, w560, w2622, w490,
    w2322, w825, w49, w120, w220,
    w207, w97, w39, w93, w1012,
    w2098, w2036, w86, w140, w2956,
    w144, w1504, w158, w148, w151,
    w2899, w2826, w1719, w162, w1127,
    w956, w3252, w1776, w695, w627,
    w890, w556, w486, w3218, w1834,
    w821, w34, w183, w203, w3152 ]

private def relationLeft10 : List CWord :=
  [ w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w553, w623, w387, w369, w194,
    w360, w887, w954, w1015, w278,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w97, w1394, w1183, w1446,
    w1507, w1561, w1614, w627, w420,
    w1778, w1836, w1890, w259, w335,
    w240, w333, w423, w623, w1236,
    w365, w887, w374, w1289, w297,
    w392, w97, w553, w1394, w402,
    w1446, w257, w340, w2220, w355,
    w1836, w371, w1890, w383, w1778,
    w2550, w2551, w407, w285, w2551,
    w274, w421, w247, w2220, w236,
    w322, w315, w2550, w954, w3148,
    w1015, w3215, w3234, w173, w1071,
    w3249, w627, w1237, w2936, w1614,
    w3234, w136, w1561, w1290, w3055 ]

private def relationRight10 : List CWord :=
  [ w194, w1507, w3249, w2936, w3055,
    w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w553, w623, w387, w369, w360,
    w887, w954, w1015, w278, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w97, w1394, w1183, w1446, w1561,
    w1614, w627, w420, w1778, w1836,
    w1890, w259, w335, w240, w333,
    w423, w623, w1236, w365, w887,
    w374, w1289, w297, w392, w97,
    w553, w1394, w402, w1446, w257,
    w340, w2220, w355, w1836, w371,
    w1890, w383, w1778, w2550, w2551,
    w407, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w2550, w954, w3148, w1015, w3215,
    w3234, w173, w1071, w627, w1237,
    w1614, w3234, w136, w1561, w1290 ]

private def relationPrefix11 : List CWord :=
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
    w194, w1507, w3249, w2936, w3055 ]

private def relationLeft11 : List CWord :=
  [ w240, w236, w247, w257, w259,
    w278, w274, w285, w297, w315,
    w322, w333, w340, w335, w360,
    w355, w365, w369, w374, w371,
    w387, w383, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w553, w623, w387, w369, w360,
    w887, w954, w1015, w278, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w97, w1394, w1183, w1446, w1561,
    w1614, w627, w420, w1778, w1836,
    w1890, w259, w335, w240, w333,
    w423, w623, w1236, w365, w887,
    w374, w1289, w297, w392, w97,
    w553, w1394, w402, w1446, w257,
    w340, w2220, w355, w1836, w371,
    w1890, w383, w1778, w2550, w2551,
    w407, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w2550, w954, w3148, w1015, w3215,
    w3234, w173, w1071, w627, w1237,
    w1614, w3234, w136, w1561, w1290 ]

private def relationRight11 : List CWord :=
  [ w3215, w136, w173, w3148, w257,
    w240, w236, w247, w259, w278,
    w274, w285, w297, w315, w322,
    w333, w340, w335, w360, w355,
    w365, w369, w374, w371, w387,
    w383, w392, w400, w407, w402,
    w421, w423, w420, w400, w553,
    w623, w387, w369, w360, w887,
    w954, w1015, w278, w1071, w1183,
    w1236, w1237, w1289, w1290, w97,
    w1394, w1183, w1446, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w259, w335, w240, w333, w423,
    w623, w1236, w365, w887, w374,
    w1289, w297, w392, w97, w553,
    w1394, w402, w1446, w257, w340,
    w2220, w355, w1836, w371, w1890,
    w383, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix12 : List CWord :=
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
    w3215, w136, w173, w3148, w257 ]

private def relationLeft12 : List CWord :=
  [ w240, w236, w247, w259, w278,
    w274, w285, w297, w315, w322,
    w333, w340, w335, w360, w355,
    w365, w369, w374, w371, w387,
    w383, w392, w400, w407, w402,
    w421, w423, w420, w400, w553,
    w623, w387, w369, w360, w887,
    w954, w1015, w278, w1071, w1183,
    w1236, w1237, w1289, w1290, w97,
    w1394, w1183, w1446, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w259, w335, w240, w333, w423,
    w623, w1236, w365, w887, w374,
    w1289, w297, w392, w97, w553,
    w1394, w402, w1446, w257, w340,
    w2220, w355, w1836, w371, w1890,
    w383, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight12 : List CWord :=
  [ w257, w387, w387, w383, w383,
    w240, w236, w247, w259, w278,
    w274, w285, w297, w315, w322,
    w333, w340, w335, w360, w355,
    w365, w369, w374, w371, w392,
    w400, w407, w402, w421, w423,
    w420, w400, w553, w623, w369,
    w360, w887, w954, w1015, w278,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w97, w1394, w1183, w1446,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w259, w335, w240,
    w333, w423, w623, w1236, w365,
    w887, w374, w1289, w297, w392,
    w97, w553, w1394, w402, w1446,
    w340, w2220, w355, w1836, w371,
    w1890, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix13 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383 ]

private def relationLeft13 : List CWord :=
  [ w240, w236, w247, w259, w278,
    w274, w285, w297, w315, w322,
    w333, w340, w335, w360, w355,
    w365, w369, w374, w371, w392,
    w400, w407, w402, w421, w423,
    w420, w400, w553, w623, w369,
    w360, w887, w954, w1015, w278,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w97, w1394, w1183, w1446,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w259, w335, w240,
    w333, w423, w623, w1236, w365,
    w887, w374, w1289, w297, w392,
    w97, w553, w1394, w402, w1446,
    w340, w2220, w355, w1836, w371,
    w1890, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight13 : List CWord :=
  [ w623, w623, w333, w333, w259,
    w240, w236, w247, w278, w274,
    w285, w297, w315, w322, w340,
    w335, w360, w355, w365, w369,
    w374, w371, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w553, w369, w360, w887, w954,
    w1015, w278, w1071, w1183, w1236,
    w1237, w1289, w1290, w97, w1394,
    w1183, w1446, w1561, w1614, w627,
    w420, w1778, w1836, w1890, w259,
    w335, w240, w423, w1236, w365,
    w887, w374, w1289, w297, w392,
    w97, w553, w1394, w402, w1446,
    w340, w2220, w355, w1836, w371,
    w1890, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix14 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259 ]

private def relationLeft14 : List CWord :=
  [ w240, w236, w247, w278, w274,
    w285, w297, w315, w322, w340,
    w335, w360, w355, w365, w369,
    w374, w371, w392, w400, w407,
    w402, w421, w423, w420, w400,
    w553, w369, w360, w887, w954,
    w1015, w278, w1071, w1183, w1236,
    w1237, w1289, w1290, w97, w1394,
    w1183, w1446, w1561, w1614, w627,
    w420, w1778, w1836, w1890, w259,
    w335, w240, w423, w1236, w365,
    w887, w374, w1289, w297, w392,
    w97, w553, w1394, w402, w1446,
    w340, w2220, w355, w1836, w371,
    w1890, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight14 : List CWord :=
  [ w259, w340, w340, w297, w297,
    w240, w236, w247, w278, w274,
    w285, w315, w322, w335, w360,
    w355, w365, w369, w374, w371,
    w392, w400, w407, w402, w421,
    w423, w420, w400, w553, w369,
    w360, w887, w954, w1015, w278,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w97, w1394, w1183, w1446,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w335, w240, w423,
    w1236, w365, w887, w374, w1289,
    w392, w97, w553, w1394, w402,
    w1446, w2220, w355, w1836, w371,
    w1890, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix15 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297 ]

private def relationLeft15 : List CWord :=
  [ w240, w236, w247, w278, w274,
    w285, w315, w322, w335, w360,
    w355, w365, w369, w374, w371,
    w392, w400, w407, w402, w421,
    w423, w420, w400, w553, w369,
    w360, w887, w954, w1015, w278,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w97, w1394, w1183, w1446,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w335, w240, w423,
    w1236, w365, w887, w374, w1289,
    w392, w97, w553, w1394, w402,
    w1446, w2220, w355, w1836, w371,
    w1890, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight15 : List CWord :=
  [ w887, w887, w553, w553, w400,
    w240, w236, w247, w278, w274,
    w285, w315, w322, w335, w360,
    w355, w365, w369, w374, w371,
    w392, w407, w402, w421, w423,
    w420, w400, w369, w360, w954,
    w1015, w278, w1071, w1183, w1236,
    w1237, w1289, w1290, w97, w1394,
    w1183, w1446, w1561, w1614, w627,
    w420, w1778, w1836, w1890, w335,
    w240, w423, w1236, w365, w374,
    w1289, w392, w97, w1394, w402,
    w1446, w2220, w355, w1836, w371,
    w1890, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix16 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400 ]

private def relationLeft16 : List CWord :=
  [ w240, w236, w247, w278, w274,
    w285, w315, w322, w335, w360,
    w355, w365, w369, w374, w371,
    w392, w407, w402, w421, w423,
    w420, w400, w369, w360, w954,
    w1015, w278, w1071, w1183, w1236,
    w1237, w1289, w1290, w97, w1394,
    w1183, w1446, w1561, w1614, w627,
    w420, w1778, w1836, w1890, w335,
    w240, w423, w1236, w365, w374,
    w1289, w392, w97, w1394, w402,
    w1446, w2220, w355, w1836, w371,
    w1890, w1778, w2550, w2551, w407,
    w285, w2551, w274, w421, w247,
    w2220, w236, w322, w315, w2550,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight16 : List CWord :=
  [ w400, w407, w407, w2550, w2550,
    w240, w236, w247, w278, w274,
    w285, w315, w322, w335, w360,
    w355, w365, w369, w374, w371,
    w392, w402, w421, w423, w420,
    w369, w360, w954, w1015, w278,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w97, w1394, w1183, w1446,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w335, w240, w423,
    w1236, w365, w374, w1289, w392,
    w97, w1394, w402, w1446, w2220,
    w355, w1836, w371, w1890, w1778,
    w2551, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix17 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550 ]

private def relationLeft17 : List CWord :=
  [ w240, w236, w247, w278, w274,
    w285, w315, w322, w335, w360,
    w355, w365, w369, w374, w371,
    w392, w402, w421, w423, w420,
    w369, w360, w954, w1015, w278,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w97, w1394, w1183, w1446,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w335, w240, w423,
    w1236, w365, w374, w1289, w392,
    w97, w1394, w402, w1446, w2220,
    w355, w1836, w371, w1890, w1778,
    w2551, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight17 : List CWord :=
  [ w360, w360, w355, w355, w392,
    w240, w236, w247, w278, w274,
    w285, w315, w322, w335, w365,
    w369, w374, w371, w402, w421,
    w423, w420, w369, w954, w1015,
    w278, w1071, w1183, w1236, w1237,
    w1289, w1290, w97, w1394, w1183,
    w1446, w1561, w1614, w627, w420,
    w1778, w1836, w1890, w335, w240,
    w423, w1236, w365, w374, w1289,
    w392, w97, w1394, w402, w1446,
    w2220, w1836, w371, w1890, w1778,
    w2551, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix18 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392 ]

private def relationLeft18 : List CWord :=
  [ w240, w236, w247, w278, w274,
    w285, w315, w322, w335, w365,
    w369, w374, w371, w402, w421,
    w423, w420, w369, w954, w1015,
    w278, w1071, w1183, w1236, w1237,
    w1289, w1290, w97, w1394, w1183,
    w1446, w1561, w1614, w627, w420,
    w1778, w1836, w1890, w335, w240,
    w423, w1236, w365, w374, w1289,
    w392, w97, w1394, w402, w1446,
    w2220, w1836, w371, w1890, w1778,
    w2551, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight18 : List CWord :=
  [ w392, w97, w97, w278, w278,
    w240, w236, w247, w274, w285,
    w315, w322, w335, w365, w369,
    w374, w371, w402, w421, w423,
    w420, w369, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1446, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w335, w240, w423, w1236, w365,
    w374, w1289, w1394, w402, w1446,
    w2220, w1836, w371, w1890, w1778,
    w2551, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix19 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278 ]

private def relationLeft19 : List CWord :=
  [ w240, w236, w247, w274, w285,
    w315, w322, w335, w365, w369,
    w374, w371, w402, w421, w423,
    w420, w369, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1446, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w335, w240, w423, w1236, w365,
    w374, w1289, w1394, w402, w1446,
    w2220, w1836, w371, w1890, w1778,
    w2551, w285, w2551, w274, w421,
    w247, w2220, w236, w322, w315,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight19 : List CWord :=
  [ w315, w315, w274, w274, w335,
    w240, w236, w247, w285, w322,
    w365, w369, w374, w371, w402,
    w421, w423, w420, w369, w954,
    w1015, w1071, w1183, w1236, w1237,
    w1289, w1290, w1394, w1183, w1446,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w335, w240, w423,
    w1236, w365, w374, w1289, w1394,
    w402, w1446, w2220, w1836, w371,
    w1890, w1778, w2551, w285, w2551,
    w421, w247, w2220, w236, w322,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix20 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335 ]

private def relationLeft20 : List CWord :=
  [ w240, w236, w247, w285, w322,
    w365, w369, w374, w371, w402,
    w421, w423, w420, w369, w954,
    w1015, w1071, w1183, w1236, w1237,
    w1289, w1290, w1394, w1183, w1446,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w335, w240, w423,
    w1236, w365, w374, w1289, w1394,
    w402, w1446, w2220, w1836, w371,
    w1890, w1778, w2551, w285, w2551,
    w421, w247, w2220, w236, w322,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight20 : List CWord :=
  [ w335, w240, w240, w402, w402,
    w236, w247, w285, w322, w365,
    w369, w374, w371, w421, w423,
    w420, w369, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1446, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w423, w1236, w365, w374, w1289,
    w1394, w1446, w2220, w1836, w371,
    w1890, w1778, w2551, w285, w2551,
    w421, w247, w2220, w236, w322,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix21 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402 ]

private def relationLeft21 : List CWord :=
  [ w236, w247, w285, w322, w365,
    w369, w374, w371, w421, w423,
    w420, w369, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1446, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w423, w1236, w365, w374, w1289,
    w1394, w1446, w2220, w1836, w371,
    w1890, w1778, w2551, w285, w2551,
    w421, w247, w2220, w236, w322,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight21 : List CWord :=
  [ w1446, w1446, w236, w236, w322,
    w247, w285, w365, w369, w374,
    w371, w421, w423, w420, w369,
    w954, w1015, w1071, w1183, w1236,
    w1237, w1289, w1290, w1394, w1183,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w423, w1236, w365,
    w374, w1289, w1394, w2220, w1836,
    w371, w1890, w1778, w2551, w285,
    w2551, w421, w247, w2220, w322,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix22 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322 ]

private def relationLeft22 : List CWord :=
  [ w247, w285, w365, w369, w374,
    w371, w421, w423, w420, w369,
    w954, w1015, w1071, w1183, w1236,
    w1237, w1289, w1290, w1394, w1183,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w423, w1236, w365,
    w374, w1289, w1394, w2220, w1836,
    w371, w1890, w1778, w2551, w285,
    w2551, w421, w247, w2220, w322,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight22 : List CWord :=
  [ w322, w285, w285, w365, w365,
    w247, w369, w374, w371, w421,
    w423, w420, w369, w954, w1015,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w1394, w1183, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w423, w1236, w374, w1289, w1394,
    w2220, w1836, w371, w1890, w1778,
    w2551, w2551, w421, w247, w2220,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix23 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365 ]

private def relationLeft23 : List CWord :=
  [ w247, w369, w374, w371, w421,
    w423, w420, w369, w954, w1015,
    w1071, w1183, w1236, w1237, w1289,
    w1290, w1394, w1183, w1561, w1614,
    w627, w420, w1778, w1836, w1890,
    w423, w1236, w374, w1289, w1394,
    w2220, w1836, w371, w1890, w1778,
    w2551, w2551, w421, w247, w2220,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight23 : List CWord :=
  [ w247, w247, w421, w421, w369,
    w374, w371, w423, w420, w369,
    w954, w1015, w1071, w1183, w1236,
    w1237, w1289, w1290, w1394, w1183,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w423, w1236, w374,
    w1289, w1394, w2220, w1836, w371,
    w1890, w1778, w2551, w2551, w2220,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix24 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369 ]

private def relationLeft24 : List CWord :=
  [ w374, w371, w423, w420, w369,
    w954, w1015, w1071, w1183, w1236,
    w1237, w1289, w1290, w1394, w1183,
    w1561, w1614, w627, w420, w1778,
    w1836, w1890, w423, w1236, w374,
    w1289, w1394, w2220, w1836, w371,
    w1890, w1778, w2551, w2551, w2220,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight24 : List CWord :=
  [ w369, w374, w374, w371, w371,
    w423, w420, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1561, w1614, w627,
    w420, w1778, w1836, w1890, w423,
    w1236, w1289, w1394, w2220, w1836,
    w1890, w1778, w2551, w2551, w2220,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix25 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371 ]

private def relationLeft25 : List CWord :=
  [ w423, w420, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1561, w1614, w627,
    w420, w1778, w1836, w1890, w423,
    w1236, w1289, w1394, w2220, w1836,
    w1890, w1778, w2551, w2551, w2220,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight25 : List CWord :=
  [ w2551, w2551, w2220, w2220, w1778,
    w423, w420, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1561, w1614, w627,
    w420, w1836, w1890, w423, w1236,
    w1289, w1394, w1836, w1890, w1778,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix26 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778 ]

private def relationLeft26 : List CWord :=
  [ w423, w420, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1561, w1614, w627,
    w420, w1836, w1890, w423, w1236,
    w1289, w1394, w1836, w1890, w1778,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight26 : List CWord :=
  [ w1778, w1836, w1836, w1890, w1890,
    w423, w420, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1561, w1614, w627,
    w420, w423, w1236, w1289, w1394,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix27 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w1778, w1836, w1836, w1890, w1890 ]

private def relationLeft27 : List CWord :=
  [ w423, w420, w954, w1015, w1071,
    w1183, w1236, w1237, w1289, w1290,
    w1394, w1183, w1561, w1614, w627,
    w420, w423, w1236, w1289, w1394,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight27 : List CWord :=
  [ w1236, w1236, w423, w423, w1289,
    w420, w954, w1015, w1071, w1183,
    w1237, w1290, w1394, w1183, w1561,
    w1614, w627, w420, w1289, w1394,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix28 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w1778, w1836, w1836, w1890, w1890,
    w1236, w1236, w423, w423, w1289 ]

private def relationLeft28 : List CWord :=
  [ w420, w954, w1015, w1071, w1183,
    w1237, w1290, w1394, w1183, w1561,
    w1614, w627, w420, w1289, w1394,
    w954, w1015, w3234, w1071, w627,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight28 : List CWord :=
  [ w1289, w1394, w1394, w627, w627,
    w420, w954, w1015, w1071, w1183,
    w1237, w1290, w1183, w1561, w1614,
    w420, w954, w1015, w3234, w1071,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationPrefix29 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w1778, w1836, w1836, w1890, w1890,
    w1236, w1236, w423, w423, w1289,
    w1289, w1394, w1394, w627, w627 ]

private def relationLeft29 : List CWord :=
  [ w420, w954, w1015, w1071, w1183,
    w1237, w1290, w1183, w1561, w1614,
    w420, w954, w1015, w3234, w1071,
    w1237, w1614, w3234, w1561, w1290 ]

private def relationRight29 : List CWord :=
  [ w1561, w1561, w1071, w1071, w1614,
    w420, w954, w1015, w1183, w1237,
    w1290, w1183, w420, w954, w1015,
    w3234, w1237, w1614, w3234, w1290 ]

private def relationPrefix30 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w1778, w1836, w1836, w1890, w1890,
    w1236, w1236, w423, w423, w1289,
    w1289, w1394, w1394, w627, w627,
    w1561, w1561, w1071, w1071, w1614 ]

private def relationLeft30 : List CWord :=
  [ w420, w954, w1015, w1183, w1237,
    w1290, w1183, w420, w954, w1015,
    w3234, w1237, w1614, w3234, w1290 ]

private def relationRight30 : List CWord :=
  [ w1614, w1237, w1237, w1290, w1290,
    w420, w954, w1015, w1183, w1183,
    w420, w954, w1015, w3234, w3234 ]

private def relationPrefix31 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w1778, w1836, w1836, w1890, w1890,
    w1236, w1236, w423, w423, w1289,
    w1289, w1394, w1394, w627, w627,
    w1561, w1561, w1071, w1071, w1614,
    w1614, w1237, w1237, w1290, w1290 ]

private def relationLeft31 : List CWord :=
  [ w420, w954, w1015, w1183, w1183,
    w420, w954, w1015, w3234, w3234 ]

private def relationRight31 : List CWord :=
  [ w1183, w1183, w1015, w1015, w420,
    w954, w420, w954, w3234, w3234 ]

private def relationPrefix32 : List CWord :=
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
    w3215, w136, w173, w3148, w257,
    w257, w387, w387, w383, w383,
    w623, w623, w333, w333, w259,
    w259, w340, w340, w297, w297,
    w887, w887, w553, w553, w400,
    w400, w407, w407, w2550, w2550,
    w360, w360, w355, w355, w392,
    w392, w97, w97, w278, w278,
    w315, w315, w274, w274, w335,
    w335, w240, w240, w402, w402,
    w1446, w1446, w236, w236, w322,
    w322, w285, w285, w365, w365,
    w247, w247, w421, w421, w369,
    w369, w374, w374, w371, w371,
    w2551, w2551, w2220, w2220, w1778,
    w1778, w1836, w1836, w1890, w1890,
    w1236, w1236, w423, w423, w1289,
    w1289, w1394, w1394, w627, w627,
    w1561, w1561, w1071, w1071, w1614,
    w1614, w1237, w1237, w1290, w1290,
    w1183, w1183, w1015, w1015, w420 ]

private def relationLeft32 : List CWord :=
  [ w954, w420, w954, w3234, w3234 ]

private def relationRight32 : List CWord :=
  [ w420, w3234, w3234, w954, w954 ]

private theorem relationPermBlock0 :
    relationOrder0.Perm relationOrder1 := by
  change (relationPrefix0 ++ relationLeft0).Perm
    (relationPrefix0 ++ relationRight0)
  exact List.Perm.append_left relationPrefix0
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w2480
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w699
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w631
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w167
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w893
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock1 :
    relationOrder1.Perm relationOrder2 := by
  change (relationPrefix1 ++ relationLeft1).Perm
    (relationPrefix1 ++ relationRight1)
  exact List.Perm.append_left relationPrefix1
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w303
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w295
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w560
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w2622
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w490
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock2 :
    relationOrder2.Perm relationOrder3 := by
  change (relationPrefix2 ++ relationLeft2).Perm
    (relationPrefix2 ++ relationRight2)
  exact List.Perm.append_left relationPrefix2
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w2322
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w825
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w49
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w120
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w220
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock3 :
    relationOrder3.Perm relationOrder4 := by
  change (relationPrefix3 ++ relationLeft3).Perm
    (relationPrefix3 ++ relationRight3)
  exact List.Perm.append_left relationPrefix3
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w207
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w97
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w39
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w93
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w1012
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock4 :
    relationOrder4.Perm relationOrder5 := by
  change (relationPrefix4 ++ relationLeft4).Perm
    (relationPrefix4 ++ relationRight4)
  exact List.Perm.append_left relationPrefix4
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w2098
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w2036
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w86
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w140
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w2956
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock5 :
    relationOrder5.Perm relationOrder6 := by
  change (relationPrefix5 ++ relationLeft5).Perm
    (relationPrefix5 ++ relationRight5)
  exact List.Perm.append_left relationPrefix5
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w144
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w1504
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w158
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w148
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w151
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock6 :
    relationOrder6.Perm relationOrder7 := by
  change (relationPrefix6 ++ relationLeft6).Perm
    (relationPrefix6 ++ relationRight6)
  exact List.Perm.append_left relationPrefix6
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w2899
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w2826
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w1719
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w162
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w1127
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock7 :
    relationOrder7.Perm relationOrder8 := by
  change (relationPrefix7 ++ relationLeft7).Perm
    (relationPrefix7 ++ relationRight7)
  exact List.Perm.append_left relationPrefix7
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w956
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w3252
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w1776
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w695
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w627
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock8 :
    relationOrder8.Perm relationOrder9 := by
  change (relationPrefix8 ++ relationLeft8).Perm
    (relationPrefix8 ++ relationRight8)
  exact List.Perm.append_left relationPrefix8
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w890
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w556
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w486
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w3218
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w1834
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock9 :
    relationOrder9.Perm relationOrder10 := by
  change (relationPrefix9 ++ relationLeft9).Perm
    (relationPrefix9 ++ relationRight9)
  exact List.Perm.append_left relationPrefix9
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w821
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w34
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w183
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w203
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w3152
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock10 :
    relationOrder10.Perm relationOrder11 := by
  change (relationPrefix10 ++ relationLeft10).Perm
    (relationPrefix10 ++ relationRight10)
  exact List.Perm.append_left relationPrefix10
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w194
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w1507
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w3249
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w2936
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w3055
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock11 :
    relationOrder11.Perm relationOrder12 := by
  change (relationPrefix11 ++ relationLeft11).Perm
    (relationPrefix11 ++ relationRight11)
  exact List.Perm.append_left relationPrefix11
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w3215
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w136
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w173
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w3148
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w257
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock12 :
    relationOrder12.Perm relationOrder13 := by
  change (relationPrefix12 ++ relationLeft12).Perm
    (relationPrefix12 ++ relationRight12)
  exact List.Perm.append_left relationPrefix12
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w257
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w387
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w387
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w383
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w383
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock13 :
    relationOrder13.Perm relationOrder14 := by
  change (relationPrefix13 ++ relationLeft13).Perm
    (relationPrefix13 ++ relationRight13)
  exact List.Perm.append_left relationPrefix13
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w623
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w623
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w333
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w333
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w259
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock14 :
    relationOrder14.Perm relationOrder15 := by
  change (relationPrefix14 ++ relationLeft14).Perm
    (relationPrefix14 ++ relationRight14)
  exact List.Perm.append_left relationPrefix14
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w259
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w340
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w340
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w297
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w297
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock15 :
    relationOrder15.Perm relationOrder16 := by
  change (relationPrefix15 ++ relationLeft15).Perm
    (relationPrefix15 ++ relationRight15)
  exact List.Perm.append_left relationPrefix15
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w887
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w887
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w553
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w553
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w400
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock16 :
    relationOrder16.Perm relationOrder17 := by
  change (relationPrefix16 ++ relationLeft16).Perm
    (relationPrefix16 ++ relationRight16)
  exact List.Perm.append_left relationPrefix16
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w400
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w407
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w407
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w2550
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w2550
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock17 :
    relationOrder17.Perm relationOrder18 := by
  change (relationPrefix17 ++ relationLeft17).Perm
    (relationPrefix17 ++ relationRight17)
  exact List.Perm.append_left relationPrefix17
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w360
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w360
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w355
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w355
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w392
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock18 :
    relationOrder18.Perm relationOrder19 := by
  change (relationPrefix18 ++ relationLeft18).Perm
    (relationPrefix18 ++ relationRight18)
  exact List.Perm.append_left relationPrefix18
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w392
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w97
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w97
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w278
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w278
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock19 :
    relationOrder19.Perm relationOrder20 := by
  change (relationPrefix19 ++ relationLeft19).Perm
    (relationPrefix19 ++ relationRight19)
  exact List.Perm.append_left relationPrefix19
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w315
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w315
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w274
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w274
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w335
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock20 :
    relationOrder20.Perm relationOrder21 := by
  change (relationPrefix20 ++ relationLeft20).Perm
    (relationPrefix20 ++ relationRight20)
  exact List.Perm.append_left relationPrefix20
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w335
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w240
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w240
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w402
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w402
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock21 :
    relationOrder21.Perm relationOrder22 := by
  change (relationPrefix21 ++ relationLeft21).Perm
    (relationPrefix21 ++ relationRight21)
  exact List.Perm.append_left relationPrefix21
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w1446
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w1446
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w236
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w236
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w322
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock22 :
    relationOrder22.Perm relationOrder23 := by
  change (relationPrefix22 ++ relationLeft22).Perm
    (relationPrefix22 ++ relationRight22)
  exact List.Perm.append_left relationPrefix22
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w322
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w285
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w285
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w365
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w365
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock23 :
    relationOrder23.Perm relationOrder24 := by
  change (relationPrefix23 ++ relationLeft23).Perm
    (relationPrefix23 ++ relationRight23)
  exact List.Perm.append_left relationPrefix23
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w247
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w247
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w421
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w421
          (List.Perm.refl _)
        ))
      ))
    ))
  ))

private theorem relationPermBlock24 :
    relationOrder24.Perm relationOrder25 := by
  change (relationPrefix24 ++ relationLeft24).Perm
    (relationPrefix24 ++ relationRight24)
  exact List.Perm.append_left relationPrefix24
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w369
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w374
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w374
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w371
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w371
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock25 :
    relationOrder25.Perm relationOrder26 := by
  change (relationPrefix25 ++ relationLeft25).Perm
    (relationPrefix25 ++ relationRight25)
  exact List.Perm.append_left relationPrefix25
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w2551
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w2551
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w2220
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w2220
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w1778
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock26 :
    relationOrder26.Perm relationOrder27 := by
  change (relationPrefix26 ++ relationLeft26).Perm
    (relationPrefix26 ++ relationRight26)
  exact List.Perm.append_left relationPrefix26
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w1778
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w1836
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w1836
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w1890
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w1890
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock27 :
    relationOrder27.Perm relationOrder28 := by
  change (relationPrefix27 ++ relationLeft27).Perm
    (relationPrefix27 ++ relationRight27)
  exact List.Perm.append_left relationPrefix27
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w1236
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w1236
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w423
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w423
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w1289
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock28 :
    relationOrder28.Perm relationOrder29 := by
  change (relationPrefix28 ++ relationLeft28).Perm
    (relationPrefix28 ++ relationRight28)
  exact List.Perm.append_left relationPrefix28
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w1289
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w1394
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w1394
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w627
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w627
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock29 :
    relationOrder29.Perm relationOrder30 := by
  change (relationPrefix29 ++ relationLeft29).Perm
    (relationPrefix29 ++ relationRight29)
  exact List.Perm.append_left relationPrefix29
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w1561
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w1561
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w1071
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w1071
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w1614
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock30 :
    relationOrder30.Perm relationOrder31 := by
  change (relationPrefix30 ++ relationLeft30).Perm
    (relationPrefix30 ++ relationRight30)
  exact List.Perm.append_left relationPrefix30
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w1614
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w1237
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w1237
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w1290
          ((List.perm_cons_erase (by decide)).trans
          (List.Perm.cons w1290
            (List.Perm.refl _)
          ))
        ))
      ))
    ))
  ))

private theorem relationPermBlock31 :
    relationOrder31.Perm relationOrder32 := by
  change (relationPrefix31 ++ relationLeft31).Perm
    (relationPrefix31 ++ relationRight31)
  exact List.Perm.append_left relationPrefix31
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w1183
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w1183
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w1015
        ((List.perm_cons_erase (by decide)).trans
        (List.Perm.cons w1015
          (List.Perm.refl _)
        ))
      ))
    ))
  ))

private theorem relationPermBlock32 :
    relationOrder32.Perm relationOrder33 := by
  change (relationPrefix32 ++ relationLeft32).Perm
    (relationPrefix32 ++ relationRight32)
  exact List.Perm.append_left relationPrefix32
    ((List.perm_cons_erase (by decide)).trans
  (List.Perm.cons w420
    ((List.perm_cons_erase (by decide)).trans
    (List.Perm.cons w3234
      ((List.perm_cons_erase (by decide)).trans
      (List.Perm.cons w3234
        (List.Perm.refl _)
      ))
    ))
  ))

private theorem relationPermThrough0 :
    relationOrder0.Perm relationOrder1 := relationPermBlock0

private theorem relationPermThrough1 :
    relationOrder0.Perm relationOrder2 :=
  relationPermThrough0.trans relationPermBlock1

private theorem relationPermThrough2 :
    relationOrder0.Perm relationOrder3 :=
  relationPermThrough1.trans relationPermBlock2

private theorem relationPermThrough3 :
    relationOrder0.Perm relationOrder4 :=
  relationPermThrough2.trans relationPermBlock3

private theorem relationPermThrough4 :
    relationOrder0.Perm relationOrder5 :=
  relationPermThrough3.trans relationPermBlock4

private theorem relationPermThrough5 :
    relationOrder0.Perm relationOrder6 :=
  relationPermThrough4.trans relationPermBlock5

private theorem relationPermThrough6 :
    relationOrder0.Perm relationOrder7 :=
  relationPermThrough5.trans relationPermBlock6

private theorem relationPermThrough7 :
    relationOrder0.Perm relationOrder8 :=
  relationPermThrough6.trans relationPermBlock7

private theorem relationPermThrough8 :
    relationOrder0.Perm relationOrder9 :=
  relationPermThrough7.trans relationPermBlock8

private theorem relationPermThrough9 :
    relationOrder0.Perm relationOrder10 :=
  relationPermThrough8.trans relationPermBlock9

private theorem relationPermThrough10 :
    relationOrder0.Perm relationOrder11 :=
  relationPermThrough9.trans relationPermBlock10

private theorem relationPermThrough11 :
    relationOrder0.Perm relationOrder12 :=
  relationPermThrough10.trans relationPermBlock11

private theorem relationPermThrough12 :
    relationOrder0.Perm relationOrder13 :=
  relationPermThrough11.trans relationPermBlock12

private theorem relationPermThrough13 :
    relationOrder0.Perm relationOrder14 :=
  relationPermThrough12.trans relationPermBlock13

private theorem relationPermThrough14 :
    relationOrder0.Perm relationOrder15 :=
  relationPermThrough13.trans relationPermBlock14

private theorem relationPermThrough15 :
    relationOrder0.Perm relationOrder16 :=
  relationPermThrough14.trans relationPermBlock15

private theorem relationPermThrough16 :
    relationOrder0.Perm relationOrder17 :=
  relationPermThrough15.trans relationPermBlock16

private theorem relationPermThrough17 :
    relationOrder0.Perm relationOrder18 :=
  relationPermThrough16.trans relationPermBlock17

private theorem relationPermThrough18 :
    relationOrder0.Perm relationOrder19 :=
  relationPermThrough17.trans relationPermBlock18

private theorem relationPermThrough19 :
    relationOrder0.Perm relationOrder20 :=
  relationPermThrough18.trans relationPermBlock19

private theorem relationPermThrough20 :
    relationOrder0.Perm relationOrder21 :=
  relationPermThrough19.trans relationPermBlock20

private theorem relationPermThrough21 :
    relationOrder0.Perm relationOrder22 :=
  relationPermThrough20.trans relationPermBlock21

private theorem relationPermThrough22 :
    relationOrder0.Perm relationOrder23 :=
  relationPermThrough21.trans relationPermBlock22

private theorem relationPermThrough23 :
    relationOrder0.Perm relationOrder24 :=
  relationPermThrough22.trans relationPermBlock23

private theorem relationPermThrough24 :
    relationOrder0.Perm relationOrder25 :=
  relationPermThrough23.trans relationPermBlock24

private theorem relationPermThrough25 :
    relationOrder0.Perm relationOrder26 :=
  relationPermThrough24.trans relationPermBlock25

private theorem relationPermThrough26 :
    relationOrder0.Perm relationOrder27 :=
  relationPermThrough25.trans relationPermBlock26

private theorem relationPermThrough27 :
    relationOrder0.Perm relationOrder28 :=
  relationPermThrough26.trans relationPermBlock27

private theorem relationPermThrough28 :
    relationOrder0.Perm relationOrder29 :=
  relationPermThrough27.trans relationPermBlock28

private theorem relationPermThrough29 :
    relationOrder0.Perm relationOrder30 :=
  relationPermThrough28.trans relationPermBlock29

private theorem relationPermThrough30 :
    relationOrder0.Perm relationOrder31 :=
  relationPermThrough29.trans relationPermBlock30

private theorem relationPermThrough31 :
    relationOrder0.Perm relationOrder32 :=
  relationPermThrough30.trans relationPermBlock31

private theorem relationPermThrough32 :
    relationOrder0.Perm relationOrder33 :=
  relationPermThrough31.trans relationPermBlock32

private theorem relation_perm :
    relationOccurrences.Perm (endpointSupport ++ pairs relationPairBases) :=
  relationPermThrough32

private theorem eval_relationOccurrences_eq_support :
    evalList dmModel relationOccurrences = evalList dmModel endpointSupport := by
  calc
    _ = evalList dmModel (endpointSupport ++ pairs relationPairBases) :=
      evalList_perm dmModel
        (depth_of_all relationOccurrences relationOccurrences_all_depth_ge_five)
        relation_perm
    _ = evalList dmModel endpointSupport * evalList dmModel (pairs relationPairBases) :=
      evalList_append dmModel endpointSupport (pairs relationPairBases)
    _ = evalList dmModel endpointSupport * 1 := by
      rw [evalList_pairs dmModel relationPairBases
        (depth_of_all relationPairBases relationPairBases_all_depth_five)]
    _ = evalList dmModel endpointSupport := mul_one _

private theorem eval_relationOccurrences_eq_support_noRel
    {Q : Type*} [Group Q] (M : DeepModel Q) :
    evalListDeep M relationOccurrences = evalListDeep M endpointSupport := by
  calc
    _ = evalListDeep M (endpointSupport ++ pairs relationPairBases) :=
      evalListDeep_perm M
        (depth_of_all relationOccurrences relationOccurrences_all_depth_ge_five)
        relation_perm
    _ = evalListDeep M endpointSupport * evalListDeep M (pairs relationPairBases) :=
      evalListDeep_append M endpointSupport (pairs relationPairBases)
    _ = evalListDeep M endpointSupport * 1 := by
      rw [evalListDeep_pairs M relationPairBases
        (depth_of_all relationPairBases relationPairBases_all_depth_five)]
    _ = evalListDeep M endpointSupport := mul_one _

theorem eval_endpointSupport_eq_one : evalList dmModel endpointSupport = 1 := by
  rw [← eval_relationOccurrences_eq_support]
  exact eval_relationOccurrences_eq_one

theorem eval_endpointSupport_eq_one_noRel {Q : Type*} [Group Q]
    (M : DeepModel Q) : evalListDeep M endpointSupport = 1 := by
  rw [← eval_relationOccurrences_eq_support_noRel M]
  exact eval_relationOccurrences_eq_one_noRel M

theorem eval_endpoint_eq_one :
    eval dmModel.val MpcC6WeightedRelationSupport.endpoint = 1 :=
  eval_endpoint_eq_canonical.trans
    (eval_canonicalEndpointFactors_eq_support.trans eval_endpointSupport_eq_one)

theorem eval_endpoint_eq_one_noRel {Q : Type*} [Group Q] (M : DeepModel Q) :
    eval M.val MpcC6WeightedRelationSupport.endpoint = 1 :=
  eval_endpoint_eq_canonical_noRel M |>.trans
    (eval_canonicalEndpointFactors_eq_support_noRel M |>.trans
      (eval_endpointSupport_eq_one_noRel M))

theorem eval_certificateWord_mul_relationProduct_eq_one_noRel
    {Q : Type*} [Group Q] (M : DeepModel Q) :
    eval M.val (.mul MpcC6WeightedCertificate.Bridge.certificateWord
      MpcC6WeightedRelationSupport.relationProduct) = 1 :=
  MpcC6WeightedRelationSupport.eval_certificateWord_mul_relationProduct_eq_endpoint_noRel M
    |>.trans (eval_endpoint_eq_one_noRel M)

theorem eval_certificateWord_eq_one :
    eval dmModel.val MpcC6WeightedCertificate.Bridge.certificateWord = 1 :=
  MpcC6WeightedRelationSupport.eval_certificateWord_eq_endpoint.trans
    eval_endpoint_eq_one

theorem mpcMkC6_certificateKill : MpcMkC6CertificateKill :=
  MpcC6WeightedCertificate.Bridge.certificateKill_iff_checkedWord.mpr
    eval_certificateWord_eq_one

theorem mpcMkC6_fullSupply :
    MpcMkFullSupply 4 GQ2.Dyadic.Instances.MpcFv.mpcFvW5 :=
  mpcMkC6_fullSupply_of_certificateKill mpcMkC6_certificateKill

#print axioms relationTraces_all_checked
#print axioms eval_relationOccurrences_eq_one_noRel
#print axioms eval_endpoint_eq_one_noRel
#print axioms eval_certificateWord_mul_relationProduct_eq_one_noRel
#print axioms canonicalEndpointFactors_all_depth_five
#print axioms endpointSupport_all_depth_five
#print axioms relationOccurrences_all_depth_five
#print axioms eval_relationOccurrences_eq_one
#print axioms eval_endpoint_eq_one
#print axioms eval_certificateWord_eq_one
#print axioms mpcMkC6_certificateKill
#print axioms mpcMkC6_fullSupply

end GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal
