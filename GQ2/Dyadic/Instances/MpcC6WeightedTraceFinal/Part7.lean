/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using OpenAI Codex
-/
module

public import GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part6
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part1
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part2
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part3
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part4
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part5
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part6

@[expose] public section

/-!
Part 7 of 8 of `GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal`,
which documents the whole.  The parts share their private declarations through `import all`.
-/

namespace GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal

open GQ2 GQ2.Roe.Labute
open GQ2.Dyadic.Instances.MpcC6WeightedChecker
open GQ2.Dyadic.Instances.MpcC6WeightedChecker.CWord
open GQ2.Dyadic.Instances.MpcMk
open GQ2.Dyadic.Instances.MpcMkC6

private theorem rowTrace49_kill : evalList dmModel rowFactors49 = 1 := by
  calc
    evalList dmModel rowFactors49 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors49) :=
      (eval_rightProduct dmModel rowFactors49).symm
    _ = eval dmModel.val rowTrace49.lhs := by rw [rowTrace49_lhs]
    _ = eval dmModel.val rowTrace49.rhs := rowTrace49_sound
    _ = 1 := by rw [rowTrace49_rhs]; rfl

/- Row 50: source relation 5499, shape `br(restrict)`. -/
def rowTrace50 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.comm_mul_left w2689 w2690 w0)
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w275 w2688 w0)
                  (.mul
                    (.trans
                      (.mul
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
                        (.deep w2691)
                      )
                      (.mul_one w276)
                    )
                    (.comm
                      (.sq
                        (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                      )
                      (.refl w0)
                    )
                  )
                )
                (.deep w2693)
              )
              (.mul_one w2695)
            )
            (.deep w2696)
          )
          (.mul_one w2695)
        )
      )
      (.trans
        (.mul
          (.refl w276)
          (.refl w2694)
        )
        (.mul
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
          (.trans
            (.trans
              (.comm
                (.trans
                  (.sq
                    (.trans
                      (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.refl w1)
                      )
                      (.symm
                        (.inv_comm w1 w37)
                      )
                    )
                  )
                  (.symm
                    (.inv_sq w2545)
                  )
                )
                (.refl w0)
              )
              (.symm
                (.inv_comm w0 w2697)
              )
            )
            (.trans
              (.inv
                (.trans
                  (.trans
                    (.comm
                      (.refl w0)
                      (.inv
                        (.sq
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                      )
                    )
                    (.comm_inv_right w0 w2546)
                  )
                  (.trans
                    (.mul
                      (.trans
                        (.inv
                        (.comm
                        (.refl w0)
                        (.sq
                        (.comm
                        (.refl w1)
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
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2552)
                        )
                        (.mul
                        (.refl w2552)
                        (.symm
                        (.deep w2553)
                        )
                        )
                        )
                        (.mul
                        (.refl w2552)
                        (.symm
                        (.mul_self w2551)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2552 w2551 w2551)
                        )
                        )
                        (.mul
                        (.inv_mul w2551)
                        (.refl w2551)
                        )
                        )
                        (.one_mul w2551)
                        )
                      )
                      (.deep w2698)
                    )
                    (.mul_one w2551)
                  )
                )
              )
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.mul_one w2552)
                        )
                        (.mul
                        (.refl w2552)
                        (.symm
                        (.deep w2553)
                        )
                        )
                      )
                      (.mul
                        (.refl w2552)
                        (.symm
                        (.mul_self w2551)
                        )
                      )
                    )
                    (.symm
                      (.assoc w2552 w2551 w2551)
                    )
                  )
                  (.mul
                    (.inv_mul w2551)
                    (.refl w2551)
                  )
                )
                (.one_mul w2551)
              )
            )
          )
        )
      )
    )
  )
  (.trans
    (.comm
      (.trans
        (.trans
          (.mul
            (.mul
              (.trans
                (.comm
                  (.symm
                    (.mul_self w37)
                  )
                  (.refl w1)
                )
                (.comm_mul_left w37 w37 w1)
              )
              (.symm
                (.mul_self w2687)
              )
            )
            (.refl w2690)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w2687)
                        (.refl w2690)
                      )
                      (.refl w2687)
                    )
                    (.trans
                      (.assoc w2687 w2690 w2687)
                      (.mul
                        (.refl w2687)
                        (.refl w2699)
                      )
                    )
                  )
                  (.mul
                    (.refl w2687)
                    (.refl w2687)
                  )
                )
                (.trans
                  (.assoc w2687 w2699 w2700)
                  (.mul
                    (.refl w2687)
                    (.trans
                      (.assoc w2690 w2687 w2700)
                      (.mul
                        (.refl w2690)
                        (.refl w2701)
                      )
                    )
                  )
                )
              )
              (.refl w2690)
            )
            (.trans
              (.assoc w2687 w2702 w2690)
              (.mul
                (.refl w2687)
                (.trans
                  (.assoc w2690 w2701 w2690)
                  (.mul
                    (.refl w2690)
                    (.trans
                      (.assoc w2687 w2700 w2690)
                      (.mul
                        (.refl w2687)
                        (.trans
                        (.assoc w2687 w2687 w2690)
                        (.mul
                        (.refl w2687)
                        (.refl w2703)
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
                        (.refl w2707)
                        (.mul
                        (.refl w2687)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2690 w2687 w2704)
                        )
                        (.mul
                        (.swap w2690 w2687)
                        (.refl w2704)
                        )
                        )
                        (.assoc w2703 w2708 w2704)
                        )
                        (.assoc w2687 w2690 w2709)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w2687 w2687 w2710)
                        )
                        (.mul
                        (.mul_self w2687)
                        (.refl w2710)
                        )
                        )
                        )
                        (.mul
                        (.refl w2688)
                        (.mul
                        (.refl w2690)
                        (.mul
                        (.refl w2708)
                        (.mul
                        (.refl w2687)
                        (.trans
                        (.swap w2687 w2690)
                        (.assoc w2690 w2687 w2711)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2688)
                        (.mul
                        (.refl w2690)
                        (.mul
                        (.refl w2708)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2687 w2690 w2712)
                        )
                        (.mul
                        (.swap w2687 w2690)
                        (.refl w2712)
                        )
                        )
                        (.assoc w2699 w2711 w2712)
                        )
                        (.assoc w2690 w2687 w2713)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2688)
                        (.mul
                        (.refl w2690)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2708 w2690 w2714)
                        )
                        (.mul
                        (.swap w2708 w2690)
                        (.refl w2714)
                        )
                        )
                        (.assoc w2715 w2716 w2714)
                        )
                        (.assoc w2690 w2708 w2717)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2688)
                        (.trans
                        (.symm
                        (.assoc w2690 w2690 w2718)
                        )
                        (.mul
                        (.mul_self w2690)
                        (.refl w2718)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2688)
                        (.mul
                        (.refl w2719)
                        (.mul
                        (.refl w2708)
                        (.mul
                        (.refl w2716)
                        (.mul
                        (.refl w2687)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2711 w2687 w2711)
                        )
                        (.mul
                        (.swap w2711 w2687)
                        (.refl w2711)
                        )
                        )
                        (.assoc w2712 w2720 w2711)
                        )
                        (.assoc w2687 w2711 w2721)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w2688)
                        (.mul
                        (.refl w2719)
                        (.mul
                        (.refl w2708)
                        (.mul
                        (.refl w2716)
                        (.trans
                        (.symm
                        (.assoc w2687 w2687 w2722)
                        )
                        (.mul
                        (.mul_self w2687)
                        (.refl w2722)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w2688)
                      (.mul
                        (.refl w2719)
                        (.mul
                        (.refl w2708)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2716 w2688 w2722)
                        )
                        (.mul
                        (.swap w2716 w2688)
                        (.refl w2722)
                        )
                        )
                        (.assoc w2723 w2724 w2722)
                        )
                        (.assoc w2688 w2716 w2725)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w2688)
                    (.mul
                      (.refl w2719)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2708 w2688 w2726)
                        )
                        (.mul
                        (.swap w2708 w2688)
                        (.refl w2726)
                        )
                        )
                        (.assoc w2727 w2728 w2726)
                        )
                        (.assoc w2688 w2708 w2729)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w2688)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w2719 w2688 w2730)
                        )
                        (.mul
                        (.swap w2719 w2688)
                        (.refl w2730)
                        )
                      )
                      (.assoc w2731 w2732 w2730)
                    )
                    (.assoc w2688 w2719 w2733)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w2688 w2688 w2734)
                )
                (.mul
                  (.mul_self w2688)
                  (.refl w2734)
                )
              )
            )
            (.mul
              (.refl w2735)
              (.mul
                (.refl w2719)
                (.mul
                  (.refl w2732)
                  (.mul
                    (.refl w2708)
                    (.mul
                      (.refl w2728)
                      (.mul
                        (.refl w2716)
                        (.mul
                        (.refl w2724)
                        (.mul
                        (.refl w2711)
                        (.trans
                        (.swap w2720 w2711)
                        (.assoc w2711 w2720 w2736)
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
            (.refl w2735)
            (.mul
              (.refl w2719)
              (.mul
                (.refl w2732)
                (.mul
                  (.refl w2708)
                  (.mul
                    (.refl w2728)
                    (.mul
                      (.refl w2716)
                      (.mul
                        (.refl w2724)
                        (.trans
                        (.symm
                        (.assoc w2711 w2711 w2737)
                        )
                        (.mul
                        (.mul_self w2711)
                        (.refl w2737)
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
      (.refl w0)
    )
    (.deep w2747)
  )
)

private def rowFactors50 : List CWord :=
  [ w285, w2551 ]

private theorem rowTrace50_checked : rowTrace50.check = true := by decide

private theorem rowTrace50_sound :
    eval dmModel.val rowTrace50.lhs = eval dmModel.val rowTrace50.rhs :=
  Deriv.sound dmModel rowTrace50 rowTrace50_checked

private theorem rowTrace50_lhs :
    rowTrace50.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors50 := by decide

private theorem rowTrace50_rhs : rowTrace50.rhs = (.one : CWord) := by decide

private theorem rowTrace50_kill : evalList dmModel rowFactors50 = 1 := by
  calc
    evalList dmModel rowFactors50 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors50) :=
      (eval_rightProduct dmModel rowFactors50).symm
    _ = eval dmModel.val rowTrace50.lhs := by rw [rowTrace50_lhs]
    _ = eval dmModel.val rowTrace50.rhs := rowTrace50_sound
    _ = 1 := by rw [rowTrace50_rhs]; rfl

/- Row 51: source relation 5505, shape `br(restrict)`. -/
def rowTrace51 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.comm_mul_left w2750 w2751 w1)
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w1498 w2749 w1)
                  (.mul
                    (.trans
                      (.mul
                        (.comm
                        (.comm
                        (.sq
                        (.sq
                        (.refl w1)
                        )
                        )
                        (.refl w0)
                        )
                        (.refl w1)
                        )
                        (.deep w2753)
                      )
                      (.mul_one w2752)
                    )
                    (.comm
                      (.sq
                        (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.refl w0)
                        )
                      )
                      (.refl w1)
                    )
                  )
                )
                (.deep w2755)
              )
              (.mul_one w2757)
            )
            (.deep w2758)
          )
          (.mul_one w2757)
        )
      )
      (.trans
        (.mul
          (.refl w2752)
          (.refl w2756)
        )
        (.mul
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
                    (.refl w0)
                  )
                  (.symm
                    (.inv_comm w0 w38)
                  )
                )
                (.refl w1)
              )
              (.symm
                (.inv_comm w1 w2759)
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
                        (.refl w0)
                        (.sq
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                      )
                    )
                    (.comm_inv_right w1 w273)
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
                        (.refl w0)
                        (.sq
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w273 w1)
                        )
                        )
                        (.trans
                        (.inv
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
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2760)
                        )
                        (.mul
                        (.refl w2760)
                        (.symm
                        (.deep w2761)
                        )
                        )
                        )
                        (.mul
                        (.refl w2760)
                        (.symm
                        (.mul_self w274)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2760 w274 w274)
                        )
                        )
                        (.mul
                        (.inv_mul w274)
                        (.refl w274)
                        )
                        )
                        (.one_mul w274)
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
                        (.mul_one w2760)
                        )
                        (.mul
                        (.refl w2760)
                        (.symm
                        (.deep w2761)
                        )
                        )
                        )
                        (.mul
                        (.refl w2760)
                        (.symm
                        (.mul_self w274)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2760 w274 w274)
                        )
                        )
                        (.mul
                        (.inv_mul w274)
                        (.refl w274)
                        )
                        )
                        (.one_mul w274)
                        )
                      )
                      (.deep w2764)
                    )
                    (.mul_one w274)
                  )
                )
              )
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.mul_one w2760)
                        )
                        (.mul
                        (.refl w2760)
                        (.symm
                        (.deep w2761)
                        )
                        )
                      )
                      (.mul
                        (.refl w2760)
                        (.symm
                        (.mul_self w274)
                        )
                      )
                    )
                    (.symm
                      (.assoc w2760 w274 w274)
                    )
                  )
                  (.mul
                    (.inv_mul w274)
                    (.refl w274)
                  )
                )
                (.one_mul w274)
              )
            )
          )
          (.trans
            (.trans
              (.comm
                (.trans
                  (.sq
                    (.trans
                      (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.refl w0)
                      )
                      (.symm
                        (.inv_comm w0 w37)
                      )
                    )
                  )
                  (.symm
                    (.inv_sq w134)
                  )
                )
                (.refl w1)
              )
              (.symm
                (.inv_comm w1 w143)
              )
            )
            (.trans
              (.inv
                (.trans
                  (.trans
                    (.comm
                      (.refl w1)
                      (.inv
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
                    (.comm_inv_right w1 w135)
                  )
                  (.trans
                    (.mul
                      (.trans
                        (.inv
                        (.comm
                        (.refl w1)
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
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w152)
                        )
                        (.mul
                        (.refl w152)
                        (.symm
                        (.deep w153)
                        )
                        )
                        )
                        (.mul
                        (.refl w152)
                        (.symm
                        (.mul_self w151)
                        )
                        )
                        )
                        (.symm
                        (.assoc w152 w151 w151)
                        )
                        )
                        (.mul
                        (.inv_mul w151)
                        (.refl w151)
                        )
                        )
                        (.one_mul w151)
                        )
                      )
                      (.deep w154)
                    )
                    (.mul_one w151)
                  )
                )
              )
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.mul_one w152)
                        )
                        (.mul
                        (.refl w152)
                        (.symm
                        (.deep w153)
                        )
                        )
                      )
                      (.mul
                        (.refl w152)
                        (.symm
                        (.mul_self w151)
                        )
                      )
                    )
                    (.symm
                      (.assoc w152 w151 w151)
                    )
                  )
                  (.mul
                    (.inv_mul w151)
                    (.refl w151)
                  )
                )
                (.one_mul w151)
              )
            )
          )
        )
      )
    )
  )
  (.trans
    (.comm
      (.trans
        (.trans
          (.mul
            (.mul
              (.trans
                (.comm
                  (.symm
                    (.mul_self w37)
                  )
                  (.refl w0)
                )
                (.comm_mul_left w37 w37 w0)
              )
              (.symm
                (.mul_self w2748)
              )
            )
            (.refl w2751)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w2748)
                        (.refl w2751)
                      )
                      (.refl w2748)
                    )
                    (.trans
                      (.assoc w2748 w2751 w2748)
                      (.mul
                        (.refl w2748)
                        (.refl w2765)
                      )
                    )
                  )
                  (.mul
                    (.refl w2748)
                    (.refl w2748)
                  )
                )
                (.trans
                  (.assoc w2748 w2765 w2766)
                  (.mul
                    (.refl w2748)
                    (.trans
                      (.assoc w2751 w2748 w2766)
                      (.mul
                        (.refl w2751)
                        (.refl w2767)
                      )
                    )
                  )
                )
              )
              (.refl w2751)
            )
            (.trans
              (.assoc w2748 w2768 w2751)
              (.mul
                (.refl w2748)
                (.trans
                  (.assoc w2751 w2767 w2751)
                  (.mul
                    (.refl w2751)
                    (.trans
                      (.assoc w2748 w2766 w2751)
                      (.mul
                        (.refl w2748)
                        (.trans
                        (.assoc w2748 w2748 w2751)
                        (.mul
                        (.refl w2748)
                        (.refl w2769)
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
                        (.refl w2773)
                        (.mul
                        (.refl w2748)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2751 w2748 w2770)
                        )
                        (.mul
                        (.swap w2751 w2748)
                        (.refl w2770)
                        )
                        )
                        (.assoc w2769 w2774 w2770)
                        )
                        (.assoc w2748 w2751 w2775)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w2748 w2748 w2776)
                        )
                        (.mul
                        (.mul_self w2748)
                        (.refl w2776)
                        )
                        )
                        )
                        (.mul
                        (.refl w2749)
                        (.mul
                        (.refl w2751)
                        (.mul
                        (.refl w2774)
                        (.mul
                        (.refl w2748)
                        (.trans
                        (.swap w2748 w2751)
                        (.assoc w2751 w2748 w2777)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2749)
                        (.mul
                        (.refl w2751)
                        (.mul
                        (.refl w2774)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2748 w2751 w2778)
                        )
                        (.mul
                        (.swap w2748 w2751)
                        (.refl w2778)
                        )
                        )
                        (.assoc w2765 w2777 w2778)
                        )
                        (.assoc w2751 w2748 w2779)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2749)
                        (.mul
                        (.refl w2751)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2774 w2751 w2780)
                        )
                        (.mul
                        (.swap w2774 w2751)
                        (.refl w2780)
                        )
                        )
                        (.assoc w2781 w2782 w2780)
                        )
                        (.assoc w2751 w2774 w2783)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2749)
                        (.trans
                        (.symm
                        (.assoc w2751 w2751 w2784)
                        )
                        (.mul
                        (.mul_self w2751)
                        (.refl w2784)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2749)
                        (.mul
                        (.refl w2785)
                        (.mul
                        (.refl w2774)
                        (.mul
                        (.refl w2782)
                        (.mul
                        (.refl w2748)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2777 w2748 w2777)
                        )
                        (.mul
                        (.swap w2777 w2748)
                        (.refl w2777)
                        )
                        )
                        (.assoc w2778 w2786 w2777)
                        )
                        (.assoc w2748 w2777 w2787)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w2749)
                        (.mul
                        (.refl w2785)
                        (.mul
                        (.refl w2774)
                        (.mul
                        (.refl w2782)
                        (.trans
                        (.symm
                        (.assoc w2748 w2748 w2788)
                        )
                        (.mul
                        (.mul_self w2748)
                        (.refl w2788)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w2749)
                      (.mul
                        (.refl w2785)
                        (.mul
                        (.refl w2774)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2782 w2749 w2788)
                        )
                        (.mul
                        (.swap w2782 w2749)
                        (.refl w2788)
                        )
                        )
                        (.assoc w2789 w2790 w2788)
                        )
                        (.assoc w2749 w2782 w2791)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w2749)
                    (.mul
                      (.refl w2785)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2774 w2749 w2792)
                        )
                        (.mul
                        (.swap w2774 w2749)
                        (.refl w2792)
                        )
                        )
                        (.assoc w2793 w2794 w2792)
                        )
                        (.assoc w2749 w2774 w2795)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w2749)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w2785 w2749 w2796)
                        )
                        (.mul
                        (.swap w2785 w2749)
                        (.refl w2796)
                        )
                      )
                      (.assoc w2797 w2798 w2796)
                    )
                    (.assoc w2749 w2785 w2799)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w2749 w2749 w2800)
                )
                (.mul
                  (.mul_self w2749)
                  (.refl w2800)
                )
              )
            )
            (.mul
              (.refl w2801)
              (.mul
                (.refl w2785)
                (.mul
                  (.refl w2798)
                  (.mul
                    (.refl w2774)
                    (.mul
                      (.refl w2794)
                      (.mul
                        (.refl w2782)
                        (.mul
                        (.refl w2790)
                        (.mul
                        (.refl w2777)
                        (.trans
                        (.swap w2786 w2777)
                        (.assoc w2777 w2786 w2802)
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
            (.refl w2801)
            (.mul
              (.refl w2785)
              (.mul
                (.refl w2798)
                (.mul
                  (.refl w2774)
                  (.mul
                    (.refl w2794)
                    (.mul
                      (.refl w2782)
                      (.mul
                        (.refl w2790)
                        (.trans
                        (.symm
                        (.assoc w2777 w2777 w2803)
                        )
                        (.mul
                        (.mul_self w2777)
                        (.refl w2803)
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
      (.refl w1)
    )
    (.deep w2813)
  )
)

private def rowFactors51 : List CWord :=
  [ w274, w151 ]

private theorem rowTrace51_checked : rowTrace51.check = true := by decide

private theorem rowTrace51_sound :
    eval dmModel.val rowTrace51.lhs = eval dmModel.val rowTrace51.rhs :=
  Deriv.sound dmModel rowTrace51 rowTrace51_checked

private theorem rowTrace51_lhs :
    rowTrace51.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors51 := by decide

private theorem rowTrace51_rhs : rowTrace51.rhs = (.one : CWord) := by decide

private theorem rowTrace51_kill : evalList dmModel rowFactors51 = 1 := by
  calc
    evalList dmModel rowFactors51 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors51) :=
      (eval_rightProduct dmModel rowFactors51).symm
    _ = eval dmModel.val rowTrace51.lhs := by rw [rowTrace51_lhs]
    _ = eval dmModel.val rowTrace51.rhs := rowTrace51_sound
    _ = 1 := by rw [rowTrace51_rhs]; rfl

/- Row 52: source relation 5508, shape `br(restrict)`. -/
def rowTrace52 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.comm_mul_left w2814 w259 w83)
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w237 w2218 w83)
                  (.mul
                    (.trans
                      (.mul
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
                        (.refl w83)
                        )
                        (.deep w2816)
                      )
                      (.mul_one w2815)
                    )
                    (.comm
                      (.sq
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
                )
                (.deep w2818)
              )
              (.mul_one w2820)
            )
            (.deep w2821)
          )
          (.mul_one w2820)
        )
      )
      (.trans
        (.mul
          (.refl w2815)
          (.refl w2819)
        )
        (.mul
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
                (.refl w83)
              )
              (.symm
                (.inv_comm w83 w246)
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
                    (.comm_inv_right w83 w245)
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
                        (.inv_comm w245 w83)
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
                        (.refl w83)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2822)
                        )
                        (.mul
                        (.refl w2822)
                        (.symm
                        (.deep w450)
                        )
                        )
                        )
                        (.mul
                        (.refl w2822)
                        (.symm
                        (.mul_self w421)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2822 w421 w421)
                        )
                        )
                        (.mul
                        (.inv_mul w421)
                        (.refl w421)
                        )
                        )
                        (.one_mul w421)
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
                        (.mul_one w2822)
                        )
                        (.mul
                        (.refl w2822)
                        (.symm
                        (.deep w450)
                        )
                        )
                        )
                        (.mul
                        (.refl w2822)
                        (.symm
                        (.mul_self w421)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2822 w421 w421)
                        )
                        )
                        (.mul
                        (.inv_mul w421)
                        (.refl w421)
                        )
                        )
                        (.one_mul w421)
                        )
                      )
                      (.deep w2825)
                    )
                    (.mul_one w421)
                  )
                )
              )
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.mul_one w2822)
                        )
                        (.mul
                        (.refl w2822)
                        (.symm
                        (.deep w450)
                        )
                        )
                      )
                      (.mul
                        (.refl w2822)
                        (.symm
                        (.mul_self w421)
                        )
                      )
                    )
                    (.symm
                      (.assoc w2822 w421 w421)
                    )
                  )
                  (.mul
                    (.inv_mul w421)
                    (.refl w421)
                  )
                )
                (.one_mul w421)
              )
            )
          )
          (.trans
            (.trans
              (.comm
                (.sq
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
              (.symm
                (.inv_comm w83 w2218)
              )
            )
            (.trans
              (.inv
                (.comm
                  (.refl w83)
                  (.sq
                    (.comm
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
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
                        (.mul_one w2827)
                        )
                        (.mul
                        (.refl w2827)
                        (.symm
                        (.deep w2828)
                        )
                        )
                      )
                      (.mul
                        (.refl w2827)
                        (.symm
                        (.mul_self w2826)
                        )
                      )
                    )
                    (.symm
                      (.assoc w2827 w2826 w2826)
                    )
                  )
                  (.mul
                    (.inv_mul w2826)
                    (.refl w2826)
                  )
                )
                (.one_mul w2826)
              )
            )
          )
        )
      )
    )
  )
  (.trans
    (.comm
      (.trans
        (.trans
          (.mul
            (.mul
              (.trans
                (.comm
                  (.symm
                    (.mul_self w155)
                  )
                  (.refl w83)
                )
                (.comm_mul_left w155 w155 w83)
              )
              (.symm
                (.mul_self w165)
              )
            )
            (.refl w259)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w165)
                        (.refl w259)
                      )
                      (.refl w165)
                    )
                    (.trans
                      (.assoc w165 w259 w165)
                      (.mul
                        (.refl w165)
                        (.refl w2829)
                      )
                    )
                  )
                  (.mul
                    (.refl w165)
                    (.refl w165)
                  )
                )
                (.trans
                  (.assoc w165 w2829 w2830)
                  (.mul
                    (.refl w165)
                    (.trans
                      (.assoc w259 w165 w2830)
                      (.mul
                        (.refl w259)
                        (.refl w2831)
                      )
                    )
                  )
                )
              )
              (.refl w259)
            )
            (.trans
              (.assoc w165 w2832 w259)
              (.mul
                (.refl w165)
                (.trans
                  (.assoc w259 w2831 w259)
                  (.mul
                    (.refl w259)
                    (.trans
                      (.assoc w165 w2830 w259)
                      (.mul
                        (.refl w165)
                        (.trans
                        (.assoc w165 w165 w259)
                        (.mul
                        (.refl w165)
                        (.refl w2833)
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
                        (.refl w2837)
                        (.mul
                        (.refl w165)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w259 w165 w2834)
                        )
                        (.mul
                        (.swap w259 w165)
                        (.refl w2834)
                        )
                        )
                        (.assoc w2833 w2838 w2834)
                        )
                        (.assoc w165 w259 w2839)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w165 w165 w2840)
                        )
                        (.mul
                        (.mul_self w165)
                        (.refl w2840)
                        )
                        )
                        )
                        (.mul
                        (.refl w2218)
                        (.mul
                        (.refl w259)
                        (.mul
                        (.refl w2838)
                        (.mul
                        (.refl w165)
                        (.trans
                        (.swap w165 w259)
                        (.assoc w259 w165 w2841)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2218)
                        (.mul
                        (.refl w259)
                        (.mul
                        (.refl w2838)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w165 w259 w2842)
                        )
                        (.mul
                        (.swap w165 w259)
                        (.refl w2842)
                        )
                        )
                        (.assoc w2829 w2841 w2842)
                        )
                        (.assoc w259 w165 w2843)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2218)
                        (.mul
                        (.refl w259)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2838 w259 w2844)
                        )
                        (.mul
                        (.swap w2838 w259)
                        (.refl w2844)
                        )
                        )
                        (.assoc w2845 w2846 w2844)
                        )
                        (.assoc w259 w2838 w2847)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2218)
                        (.trans
                        (.symm
                        (.assoc w259 w259 w2848)
                        )
                        (.mul
                        (.mul_self w259)
                        (.refl w2848)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2218)
                        (.mul
                        (.refl w261)
                        (.mul
                        (.refl w2838)
                        (.mul
                        (.refl w2846)
                        (.mul
                        (.refl w165)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2841 w165 w2841)
                        )
                        (.mul
                        (.swap w2841 w165)
                        (.refl w2841)
                        )
                        )
                        (.assoc w2842 w2849 w2841)
                        )
                        (.assoc w165 w2841 w2850)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w2218)
                        (.mul
                        (.refl w261)
                        (.mul
                        (.refl w2838)
                        (.mul
                        (.refl w2846)
                        (.trans
                        (.symm
                        (.assoc w165 w165 w2851)
                        )
                        (.mul
                        (.mul_self w165)
                        (.refl w2851)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w2218)
                      (.mul
                        (.refl w261)
                        (.mul
                        (.refl w2838)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2846 w2218 w2851)
                        )
                        (.mul
                        (.swap w2846 w2218)
                        (.refl w2851)
                        )
                        )
                        (.assoc w2852 w2853 w2851)
                        )
                        (.assoc w2218 w2846 w2854)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w2218)
                    (.mul
                      (.refl w261)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2838 w2218 w2855)
                        )
                        (.mul
                        (.swap w2838 w2218)
                        (.refl w2855)
                        )
                        )
                        (.assoc w2856 w2857 w2855)
                        )
                        (.assoc w2218 w2838 w2858)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w2218)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w261 w2218 w2859)
                        )
                        (.mul
                        (.swap w261 w2218)
                        (.refl w2859)
                        )
                      )
                      (.assoc w2860 w2861 w2859)
                    )
                    (.assoc w2218 w261 w2862)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w2218 w2218 w2863)
                )
                (.mul
                  (.mul_self w2218)
                  (.refl w2863)
                )
              )
            )
            (.mul
              (.refl w2864)
              (.mul
                (.refl w261)
                (.mul
                  (.refl w2861)
                  (.mul
                    (.refl w2838)
                    (.mul
                      (.refl w2857)
                      (.mul
                        (.refl w2846)
                        (.mul
                        (.refl w2853)
                        (.mul
                        (.refl w2841)
                        (.trans
                        (.swap w2849 w2841)
                        (.assoc w2841 w2849 w2865)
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
            (.refl w2864)
            (.mul
              (.refl w261)
              (.mul
                (.refl w2861)
                (.mul
                  (.refl w2838)
                  (.mul
                    (.refl w2857)
                    (.mul
                      (.refl w2846)
                      (.mul
                        (.refl w2853)
                        (.trans
                        (.symm
                        (.assoc w2841 w2841 w2866)
                        )
                        (.mul
                        (.mul_self w2841)
                        (.refl w2866)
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
      (.refl w83)
    )
    (.deep w2876)
  )
)

private def rowFactors52 : List CWord :=
  [ w421, w2826 ]

private theorem rowTrace52_checked : rowTrace52.check = true := by decide

private theorem rowTrace52_sound :
    eval dmModel.val rowTrace52.lhs = eval dmModel.val rowTrace52.rhs :=
  Deriv.sound dmModel rowTrace52 rowTrace52_checked

private theorem rowTrace52_lhs :
    rowTrace52.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors52 := by decide

private theorem rowTrace52_rhs : rowTrace52.rhs = (.one : CWord) := by decide

private theorem rowTrace52_kill : evalList dmModel rowFactors52 = 1 := by
  calc
    evalList dmModel rowFactors52 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors52) :=
      (eval_rightProduct dmModel rowFactors52).symm
    _ = eval dmModel.val rowTrace52.lhs := by rw [rowTrace52_lhs]
    _ = eval dmModel.val rowTrace52.rhs := rowTrace52_sound
    _ = 1 := by rw [rowTrace52_rhs]; rfl

/- Row 53: source relation 5509, shape `br(restrict)`. -/
def rowTrace53 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.comm_mul_left w2814 w259 w1)
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w237 w2218 w1)
                  (.mul
                    (.trans
                      (.mul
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
                        (.deep w2877)
                      )
                      (.mul_one w238)
                    )
                    (.comm
                      (.sq
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w83)
                        )
                      )
                      (.refl w1)
                    )
                  )
                )
                (.deep w2879)
              )
              (.mul_one w2881)
            )
            (.deep w2882)
          )
          (.mul_one w2881)
        )
      )
      (.trans
        (.mul
          (.refl w238)
          (.refl w2880)
        )
        (.mul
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
          (.trans
            (.trans
              (.comm
                (.sq
                  (.comm
                    (.comm
                      (.refl w1)
                      (.refl w83)
                    )
                    (.refl w83)
                  )
                )
                (.refl w1)
              )
              (.symm
                (.inv_comm w1 w2218)
              )
            )
            (.trans
              (.inv
                (.comm
                  (.refl w1)
                  (.sq
                    (.comm
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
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
                        (.mul_one w2221)
                        )
                        (.mul
                        (.refl w2221)
                        (.symm
                        (.deep w2222)
                        )
                        )
                      )
                      (.mul
                        (.refl w2221)
                        (.symm
                        (.mul_self w2220)
                        )
                      )
                    )
                    (.symm
                      (.assoc w2221 w2220 w2220)
                    )
                  )
                  (.mul
                    (.inv_mul w2220)
                    (.refl w2220)
                  )
                )
                (.one_mul w2220)
              )
            )
          )
        )
      )
    )
  )
  (.trans
    (.comm
      (.trans
        (.trans
          (.mul
            (.mul
              (.trans
                (.comm
                  (.symm
                    (.mul_self w155)
                  )
                  (.refl w83)
                )
                (.comm_mul_left w155 w155 w83)
              )
              (.symm
                (.mul_self w165)
              )
            )
            (.refl w259)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w165)
                        (.refl w259)
                      )
                      (.refl w165)
                    )
                    (.trans
                      (.assoc w165 w259 w165)
                      (.mul
                        (.refl w165)
                        (.refl w2829)
                      )
                    )
                  )
                  (.mul
                    (.refl w165)
                    (.refl w165)
                  )
                )
                (.trans
                  (.assoc w165 w2829 w2830)
                  (.mul
                    (.refl w165)
                    (.trans
                      (.assoc w259 w165 w2830)
                      (.mul
                        (.refl w259)
                        (.refl w2831)
                      )
                    )
                  )
                )
              )
              (.refl w259)
            )
            (.trans
              (.assoc w165 w2832 w259)
              (.mul
                (.refl w165)
                (.trans
                  (.assoc w259 w2831 w259)
                  (.mul
                    (.refl w259)
                    (.trans
                      (.assoc w165 w2830 w259)
                      (.mul
                        (.refl w165)
                        (.trans
                        (.assoc w165 w165 w259)
                        (.mul
                        (.refl w165)
                        (.refl w2833)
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
                        (.refl w2837)
                        (.mul
                        (.refl w165)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w259 w165 w2834)
                        )
                        (.mul
                        (.swap w259 w165)
                        (.refl w2834)
                        )
                        )
                        (.assoc w2833 w2838 w2834)
                        )
                        (.assoc w165 w259 w2839)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w165 w165 w2840)
                        )
                        (.mul
                        (.mul_self w165)
                        (.refl w2840)
                        )
                        )
                        )
                        (.mul
                        (.refl w2218)
                        (.mul
                        (.refl w259)
                        (.mul
                        (.refl w2838)
                        (.mul
                        (.refl w165)
                        (.trans
                        (.swap w165 w259)
                        (.assoc w259 w165 w2841)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2218)
                        (.mul
                        (.refl w259)
                        (.mul
                        (.refl w2838)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w165 w259 w2842)
                        )
                        (.mul
                        (.swap w165 w259)
                        (.refl w2842)
                        )
                        )
                        (.assoc w2829 w2841 w2842)
                        )
                        (.assoc w259 w165 w2843)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2218)
                        (.mul
                        (.refl w259)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2838 w259 w2844)
                        )
                        (.mul
                        (.swap w2838 w259)
                        (.refl w2844)
                        )
                        )
                        (.assoc w2845 w2846 w2844)
                        )
                        (.assoc w259 w2838 w2847)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2218)
                        (.trans
                        (.symm
                        (.assoc w259 w259 w2848)
                        )
                        (.mul
                        (.mul_self w259)
                        (.refl w2848)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2218)
                        (.mul
                        (.refl w261)
                        (.mul
                        (.refl w2838)
                        (.mul
                        (.refl w2846)
                        (.mul
                        (.refl w165)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2841 w165 w2841)
                        )
                        (.mul
                        (.swap w2841 w165)
                        (.refl w2841)
                        )
                        )
                        (.assoc w2842 w2849 w2841)
                        )
                        (.assoc w165 w2841 w2850)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w2218)
                        (.mul
                        (.refl w261)
                        (.mul
                        (.refl w2838)
                        (.mul
                        (.refl w2846)
                        (.trans
                        (.symm
                        (.assoc w165 w165 w2851)
                        )
                        (.mul
                        (.mul_self w165)
                        (.refl w2851)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w2218)
                      (.mul
                        (.refl w261)
                        (.mul
                        (.refl w2838)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2846 w2218 w2851)
                        )
                        (.mul
                        (.swap w2846 w2218)
                        (.refl w2851)
                        )
                        )
                        (.assoc w2852 w2853 w2851)
                        )
                        (.assoc w2218 w2846 w2854)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w2218)
                    (.mul
                      (.refl w261)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2838 w2218 w2855)
                        )
                        (.mul
                        (.swap w2838 w2218)
                        (.refl w2855)
                        )
                        )
                        (.assoc w2856 w2857 w2855)
                        )
                        (.assoc w2218 w2838 w2858)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w2218)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w261 w2218 w2859)
                        )
                        (.mul
                        (.swap w261 w2218)
                        (.refl w2859)
                        )
                      )
                      (.assoc w2860 w2861 w2859)
                    )
                    (.assoc w2218 w261 w2862)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w2218 w2218 w2863)
                )
                (.mul
                  (.mul_self w2218)
                  (.refl w2863)
                )
              )
            )
            (.mul
              (.refl w2864)
              (.mul
                (.refl w261)
                (.mul
                  (.refl w2861)
                  (.mul
                    (.refl w2838)
                    (.mul
                      (.refl w2857)
                      (.mul
                        (.refl w2846)
                        (.mul
                        (.refl w2853)
                        (.mul
                        (.refl w2841)
                        (.trans
                        (.swap w2849 w2841)
                        (.assoc w2841 w2849 w2865)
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
            (.refl w2864)
            (.mul
              (.refl w261)
              (.mul
                (.refl w2861)
                (.mul
                  (.refl w2838)
                  (.mul
                    (.refl w2857)
                    (.mul
                      (.refl w2846)
                      (.mul
                        (.refl w2853)
                        (.trans
                        (.symm
                        (.assoc w2841 w2841 w2866)
                        )
                        (.mul
                        (.mul_self w2841)
                        (.refl w2866)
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
      (.refl w1)
    )
    (.deep w2883)
  )
)

private def rowFactors53 : List CWord :=
  [ w247, w2220 ]

private theorem rowTrace53_checked : rowTrace53.check = true := by decide

private theorem rowTrace53_sound :
    eval dmModel.val rowTrace53.lhs = eval dmModel.val rowTrace53.rhs :=
  Deriv.sound dmModel rowTrace53 rowTrace53_checked

private theorem rowTrace53_lhs :
    rowTrace53.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors53 := by decide

private theorem rowTrace53_rhs : rowTrace53.rhs = (.one : CWord) := by decide

private theorem rowTrace53_kill : evalList dmModel rowFactors53 = 1 := by
  calc
    evalList dmModel rowFactors53 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors53) :=
      (eval_rightProduct dmModel rowFactors53).symm
    _ = eval dmModel.val rowTrace53.lhs := by rw [rowTrace53_lhs]
    _ = eval dmModel.val rowTrace53.rhs := rowTrace53_sound
    _ = 1 := by rw [rowTrace53_rhs]; rfl

/- Row 54: source relation 5512, shape `br(restrict)`. -/
def rowTrace54 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.comm_mul_left w2885 w2054 w83)
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w2884 w157 w83)
                  (.mul
                    (.trans
                      (.mul
                        (.comm
                        (.comm
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        (.refl w1)
                        )
                        (.refl w83)
                        )
                        (.deep w2887)
                      )
                      (.mul_one w2886)
                    )
                    (.comm
                      (.sq
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w1)
                        )
                      )
                      (.refl w83)
                    )
                  )
                )
                (.deep w2889)
              )
              (.mul_one w2891)
            )
            (.deep w2892)
          )
          (.mul_one w2891)
        )
      )
      (.trans
        (.mul
          (.refl w2886)
          (.refl w2890)
        )
        (.mul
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
                    (.refl w1)
                  )
                  (.symm
                    (.inv_comm w1 w233)
                  )
                )
                (.refl w83)
              )
              (.symm
                (.inv_comm w83 w2893)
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
                        (.refl w1)
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        )
                      )
                    )
                    (.comm_inv_right w83 w235)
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
                        (.refl w1)
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w235 w83)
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
                        (.refl w83)
                        )
                        )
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
                        (.mul_one w2894)
                        )
                        (.mul
                        (.refl w2894)
                        (.symm
                        (.deep w2895)
                        )
                        )
                        )
                        (.mul
                        (.refl w2894)
                        (.symm
                        (.mul_self w236)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2894 w236 w236)
                        )
                        )
                        (.mul
                        (.inv_mul w236)
                        (.refl w236)
                        )
                        )
                        (.one_mul w236)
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
                        (.mul_one w2894)
                        )
                        (.mul
                        (.refl w2894)
                        (.symm
                        (.deep w2895)
                        )
                        )
                        )
                        (.mul
                        (.refl w2894)
                        (.symm
                        (.mul_self w236)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2894 w236 w236)
                        )
                        )
                        (.mul
                        (.inv_mul w236)
                        (.refl w236)
                        )
                        )
                        (.one_mul w236)
                        )
                      )
                      (.deep w2898)
                    )
                    (.mul_one w236)
                  )
                )
              )
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.mul_one w2894)
                        )
                        (.mul
                        (.refl w2894)
                        (.symm
                        (.deep w2895)
                        )
                        )
                      )
                      (.mul
                        (.refl w2894)
                        (.symm
                        (.mul_self w236)
                        )
                      )
                    )
                    (.symm
                      (.assoc w2894 w236 w236)
                    )
                  )
                  (.mul
                    (.inv_mul w236)
                    (.refl w236)
                  )
                )
                (.one_mul w236)
              )
            )
          )
          (.trans
            (.trans
              (.comm
                (.sq
                  (.comm
                    (.comm
                      (.refl w1)
                      (.refl w83)
                    )
                    (.refl w1)
                  )
                )
                (.refl w83)
              )
              (.symm
                (.inv_comm w83 w157)
              )
            )
            (.trans
              (.inv
                (.comm
                  (.refl w83)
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
                        (.mul_one w2900)
                        )
                        (.mul
                        (.refl w2900)
                        (.symm
                        (.deep w2901)
                        )
                        )
                      )
                      (.mul
                        (.refl w2900)
                        (.symm
                        (.mul_self w2899)
                        )
                      )
                    )
                    (.symm
                      (.assoc w2900 w2899 w2899)
                    )
                  )
                  (.mul
                    (.inv_mul w2899)
                    (.refl w2899)
                  )
                )
                (.one_mul w2899)
              )
            )
          )
        )
      )
    )
  )
  (.trans
    (.comm
      (.trans
        (.trans
          (.mul
            (.mul
              (.trans
                (.comm
                  (.symm
                    (.mul_self w155)
                  )
                  (.refl w1)
                )
                (.comm_mul_left w155 w155 w1)
              )
              (.symm
                (.mul_self w156)
              )
            )
            (.refl w2054)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w156)
                        (.refl w2054)
                      )
                      (.refl w156)
                    )
                    (.trans
                      (.assoc w156 w2054 w156)
                      (.mul
                        (.refl w156)
                        (.refl w2902)
                      )
                    )
                  )
                  (.mul
                    (.refl w156)
                    (.refl w156)
                  )
                )
                (.trans
                  (.assoc w156 w2902 w2903)
                  (.mul
                    (.refl w156)
                    (.trans
                      (.assoc w2054 w156 w2903)
                      (.mul
                        (.refl w2054)
                        (.refl w2904)
                      )
                    )
                  )
                )
              )
              (.refl w2054)
            )
            (.trans
              (.assoc w156 w2905 w2054)
              (.mul
                (.refl w156)
                (.trans
                  (.assoc w2054 w2904 w2054)
                  (.mul
                    (.refl w2054)
                    (.trans
                      (.assoc w156 w2903 w2054)
                      (.mul
                        (.refl w156)
                        (.trans
                        (.assoc w156 w156 w2054)
                        (.mul
                        (.refl w156)
                        (.refl w2061)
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
                        (.refl w2909)
                        (.mul
                        (.refl w156)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2054 w156 w2906)
                        )
                        (.mul
                        (.swap w2054 w156)
                        (.refl w2906)
                        )
                        )
                        (.assoc w2061 w2062 w2906)
                        )
                        (.assoc w156 w2054 w2910)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w156 w156 w2911)
                        )
                        (.mul
                        (.mul_self w156)
                        (.refl w2911)
                        )
                        )
                        )
                        (.mul
                        (.refl w157)
                        (.mul
                        (.refl w2054)
                        (.mul
                        (.refl w2062)
                        (.mul
                        (.refl w156)
                        (.trans
                        (.swap w156 w2054)
                        (.assoc w2054 w156 w2912)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w157)
                        (.mul
                        (.refl w2054)
                        (.mul
                        (.refl w2062)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w156 w2054 w2913)
                        )
                        (.mul
                        (.swap w156 w2054)
                        (.refl w2913)
                        )
                        )
                        (.assoc w2902 w2912 w2913)
                        )
                        (.assoc w2054 w156 w2914)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w157)
                        (.mul
                        (.refl w2054)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2062 w2054 w2915)
                        )
                        (.mul
                        (.swap w2062 w2054)
                        (.refl w2915)
                        )
                        )
                        (.assoc w2916 w2917 w2915)
                        )
                        (.assoc w2054 w2062 w2918)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w157)
                        (.trans
                        (.symm
                        (.assoc w2054 w2054 w2919)
                        )
                        (.mul
                        (.mul_self w2054)
                        (.refl w2919)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w157)
                        (.mul
                        (.refl w2920)
                        (.mul
                        (.refl w2062)
                        (.mul
                        (.refl w2917)
                        (.mul
                        (.refl w156)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2912 w156 w2912)
                        )
                        (.mul
                        (.swap w2912 w156)
                        (.refl w2912)
                        )
                        )
                        (.assoc w2913 w2921 w2912)
                        )
                        (.assoc w156 w2912 w2922)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w157)
                        (.mul
                        (.refl w2920)
                        (.mul
                        (.refl w2062)
                        (.mul
                        (.refl w2917)
                        (.trans
                        (.symm
                        (.assoc w156 w156 w2923)
                        )
                        (.mul
                        (.mul_self w156)
                        (.refl w2923)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w157)
                      (.mul
                        (.refl w2920)
                        (.mul
                        (.refl w2062)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2917 w157 w2923)
                        )
                        (.mul
                        (.swap w2917 w157)
                        (.refl w2923)
                        )
                        )
                        (.assoc w2924 w2925 w2923)
                        )
                        (.assoc w157 w2917 w2926)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w157)
                    (.mul
                      (.refl w2920)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2062 w157 w2927)
                        )
                        (.mul
                        (.swap w2062 w157)
                        (.refl w2927)
                        )
                        )
                        (.assoc w2928 w2929 w2927)
                        )
                        (.assoc w157 w2062 w2930)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w157)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w2920 w157 w2931)
                        )
                        (.mul
                        (.swap w2920 w157)
                        (.refl w2931)
                        )
                      )
                      (.assoc w2932 w2933 w2931)
                    )
                    (.assoc w157 w2920 w2934)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w157 w157 w2935)
                )
                (.mul
                  (.mul_self w157)
                  (.refl w2935)
                )
              )
            )
            (.mul
              (.refl w2936)
              (.mul
                (.refl w2920)
                (.mul
                  (.refl w2933)
                  (.mul
                    (.refl w2062)
                    (.mul
                      (.refl w2929)
                      (.mul
                        (.refl w2917)
                        (.mul
                        (.refl w2925)
                        (.mul
                        (.refl w2912)
                        (.trans
                        (.swap w2921 w2912)
                        (.assoc w2912 w2921 w2937)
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
            (.refl w2936)
            (.mul
              (.refl w2920)
              (.mul
                (.refl w2933)
                (.mul
                  (.refl w2062)
                  (.mul
                    (.refl w2929)
                    (.mul
                      (.refl w2917)
                      (.mul
                        (.refl w2925)
                        (.trans
                        (.symm
                        (.assoc w2912 w2912 w2938)
                        )
                        (.mul
                        (.mul_self w2912)
                        (.refl w2938)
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
      (.refl w83)
    )
    (.deep w2948)
  )
)

private def rowFactors54 : List CWord :=
  [ w236, w2899 ]

private theorem rowTrace54_checked : rowTrace54.check = true := by decide

private theorem rowTrace54_sound :
    eval dmModel.val rowTrace54.lhs = eval dmModel.val rowTrace54.rhs :=
  Deriv.sound dmModel rowTrace54 rowTrace54_checked

private theorem rowTrace54_lhs :
    rowTrace54.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors54 := by decide

private theorem rowTrace54_rhs : rowTrace54.rhs = (.one : CWord) := by decide

private theorem rowTrace54_kill : evalList dmModel rowFactors54 = 1 := by
  calc
    evalList dmModel rowFactors54 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors54) :=
      (eval_rightProduct dmModel rowFactors54).symm
    _ = eval dmModel.val rowTrace54.lhs := by rw [rowTrace54_lhs]
    _ = eval dmModel.val rowTrace54.rhs := rowTrace54_sound
    _ = 1 := by rw [rowTrace54_rhs]; rfl

/- Row 55: source relation 5531, shape `br(restrict)`. -/
def rowTrace55 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.comm_mul_left w2949 w49 w0)
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w316 w161 w0)
                  (.mul
                    (.trans
                      (.mul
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
                        (.deep w2950)
                      )
                      (.mul_one w317)
                    )
                    (.comm
                      (.sq
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                      )
                      (.refl w0)
                    )
                  )
                )
                (.deep w2952)
              )
              (.mul_one w2954)
            )
            (.deep w2955)
          )
          (.mul_one w2954)
        )
      )
      (.trans
        (.mul
          (.refl w317)
          (.refl w2953)
        )
        (.mul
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
          (.trans
            (.trans
              (.comm
                (.sq
                  (.comm
                    (.comm
                      (.refl w1)
                      (.refl w2)
                    )
                    (.refl w1)
                  )
                )
                (.refl w0)
              )
              (.symm
                (.inv_comm w0 w161)
              )
            )
            (.trans
              (.inv
                (.comm
                  (.refl w0)
                  (.sq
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
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.mul_one w2957)
                        )
                        (.mul
                        (.refl w2957)
                        (.symm
                        (.deep w2958)
                        )
                        )
                      )
                      (.mul
                        (.refl w2957)
                        (.symm
                        (.mul_self w2956)
                        )
                      )
                    )
                    (.symm
                      (.assoc w2957 w2956 w2956)
                    )
                  )
                  (.mul
                    (.inv_mul w2956)
                    (.refl w2956)
                  )
                )
                (.one_mul w2956)
              )
            )
          )
        )
      )
    )
  )
  (.trans
    (.comm
      (.trans
        (.trans
          (.mul
            (.mul
              (.trans
                (.comm
                  (.symm
                    (.mul_self w3)
                  )
                  (.refl w1)
                )
                (.comm_mul_left w3 w3 w1)
              )
              (.symm
                (.mul_self w46)
              )
            )
            (.refl w49)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w46)
                        (.refl w49)
                      )
                      (.refl w46)
                    )
                    (.trans
                      (.assoc w46 w49 w46)
                      (.mul
                        (.refl w46)
                        (.refl w2959)
                      )
                    )
                  )
                  (.mul
                    (.refl w46)
                    (.refl w46)
                  )
                )
                (.trans
                  (.assoc w46 w2959 w2960)
                  (.mul
                    (.refl w46)
                    (.trans
                      (.assoc w49 w46 w2960)
                      (.mul
                        (.refl w49)
                        (.refl w2961)
                      )
                    )
                  )
                )
              )
              (.refl w49)
            )
            (.trans
              (.assoc w46 w2962 w49)
              (.mul
                (.refl w46)
                (.trans
                  (.assoc w49 w2961 w49)
                  (.mul
                    (.refl w49)
                    (.trans
                      (.assoc w46 w2960 w49)
                      (.mul
                        (.refl w46)
                        (.trans
                        (.assoc w46 w46 w49)
                        (.mul
                        (.refl w46)
                        (.refl w2132)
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
                        (.refl w2966)
                        (.mul
                        (.refl w46)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w49 w46 w2963)
                        )
                        (.mul
                        (.swap w49 w46)
                        (.refl w2963)
                        )
                        )
                        (.assoc w2132 w2133 w2963)
                        )
                        (.assoc w46 w49 w2967)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w46 w46 w2968)
                        )
                        (.mul
                        (.mul_self w46)
                        (.refl w2968)
                        )
                        )
                        )
                        (.mul
                        (.refl w161)
                        (.mul
                        (.refl w49)
                        (.mul
                        (.refl w2133)
                        (.mul
                        (.refl w46)
                        (.trans
                        (.swap w46 w49)
                        (.assoc w49 w46 w2969)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w161)
                        (.mul
                        (.refl w49)
                        (.mul
                        (.refl w2133)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w46 w49 w2970)
                        )
                        (.mul
                        (.swap w46 w49)
                        (.refl w2970)
                        )
                        )
                        (.assoc w2959 w2969 w2970)
                        )
                        (.assoc w49 w46 w2971)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w161)
                        (.mul
                        (.refl w49)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2133 w49 w2972)
                        )
                        (.mul
                        (.swap w2133 w49)
                        (.refl w2972)
                        )
                        )
                        (.assoc w2973 w2974 w2972)
                        )
                        (.assoc w49 w2133 w2975)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w161)
                        (.trans
                        (.symm
                        (.assoc w49 w49 w2976)
                        )
                        (.mul
                        (.mul_self w49)
                        (.refl w2976)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w161)
                        (.mul
                        (.refl w51)
                        (.mul
                        (.refl w2133)
                        (.mul
                        (.refl w2974)
                        (.mul
                        (.refl w46)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2969 w46 w2969)
                        )
                        (.mul
                        (.swap w2969 w46)
                        (.refl w2969)
                        )
                        )
                        (.assoc w2970 w2977 w2969)
                        )
                        (.assoc w46 w2969 w2978)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w161)
                        (.mul
                        (.refl w51)
                        (.mul
                        (.refl w2133)
                        (.mul
                        (.refl w2974)
                        (.trans
                        (.symm
                        (.assoc w46 w46 w2979)
                        )
                        (.mul
                        (.mul_self w46)
                        (.refl w2979)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w161)
                      (.mul
                        (.refl w51)
                        (.mul
                        (.refl w2133)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2974 w161 w2979)
                        )
                        (.mul
                        (.swap w2974 w161)
                        (.refl w2979)
                        )
                        )
                        (.assoc w2980 w2981 w2979)
                        )
                        (.assoc w161 w2974 w2982)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w161)
                    (.mul
                      (.refl w51)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2133 w161 w2983)
                        )
                        (.mul
                        (.swap w2133 w161)
                        (.refl w2983)
                        )
                        )
                        (.assoc w2984 w2985 w2983)
                        )
                        (.assoc w161 w2133 w2986)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w161)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w51 w161 w2987)
                        )
                        (.mul
                        (.swap w51 w161)
                        (.refl w2987)
                        )
                      )
                      (.assoc w2988 w2989 w2987)
                    )
                    (.assoc w161 w51 w2990)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w161 w161 w2991)
                )
                (.mul
                  (.mul_self w161)
                  (.refl w2991)
                )
              )
            )
            (.mul
              (.refl w2992)
              (.mul
                (.refl w51)
                (.mul
                  (.refl w2989)
                  (.mul
                    (.refl w2133)
                    (.mul
                      (.refl w2985)
                      (.mul
                        (.refl w2974)
                        (.mul
                        (.refl w2981)
                        (.mul
                        (.refl w2969)
                        (.trans
                        (.swap w2977 w2969)
                        (.assoc w2969 w2977 w2993)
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
            (.refl w2992)
            (.mul
              (.refl w51)
              (.mul
                (.refl w2989)
                (.mul
                  (.refl w2133)
                  (.mul
                    (.refl w2985)
                    (.mul
                      (.refl w2974)
                      (.mul
                        (.refl w2981)
                        (.trans
                        (.symm
                        (.assoc w2969 w2969 w2994)
                        )
                        (.mul
                        (.mul_self w2969)
                        (.refl w2994)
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
      (.refl w0)
    )
    (.deep w3004)
  )
)

private def rowFactors55 : List CWord :=
  [ w322, w2956 ]

private theorem rowTrace55_checked : rowTrace55.check = true := by decide

private theorem rowTrace55_sound :
    eval dmModel.val rowTrace55.lhs = eval dmModel.val rowTrace55.rhs :=
  Deriv.sound dmModel rowTrace55 rowTrace55_checked

private theorem rowTrace55_lhs :
    rowTrace55.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors55 := by decide

private theorem rowTrace55_rhs : rowTrace55.rhs = (.one : CWord) := by decide

private theorem rowTrace55_kill : evalList dmModel rowFactors55 = 1 := by
  calc
    evalList dmModel rowFactors55 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors55) :=
      (eval_rightProduct dmModel rowFactors55).symm
    _ = eval dmModel.val rowTrace55.lhs := by rw [rowTrace55_lhs]
    _ = eval dmModel.val rowTrace55.rhs := rowTrace55_sound
    _ = 1 := by rw [rowTrace55_rhs]; rfl

/- Row 56: source relation 5537, shape `br(restrict)`. -/
def rowTrace56 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.comm_mul_left w3006 w8 w1)
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w3005 w139 w1)
                  (.mul
                    (.trans
                      (.mul
                        (.comm
                        (.comm
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.refl w0)
                        )
                        (.refl w1)
                        )
                        (.deep w3008)
                      )
                      (.mul_one w3007)
                    )
                    (.comm
                      (.sq
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                      )
                      (.refl w1)
                    )
                  )
                )
                (.deep w3010)
              )
              (.mul_one w3012)
            )
            (.deep w3013)
          )
          (.mul_one w3012)
        )
      )
      (.trans
        (.mul
          (.refl w3007)
          (.refl w3011)
        )
        (.mul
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
                    (.refl w0)
                  )
                  (.symm
                    (.inv_comm w0 w91)
                  )
                )
                (.refl w1)
              )
              (.symm
                (.inv_comm w1 w3014)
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
                        (.refl w0)
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                      )
                    )
                    (.comm_inv_right w1 w314)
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
                        (.refl w0)
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w314 w1)
                        )
                        )
                        (.trans
                        (.inv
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
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w3015)
                        )
                        (.mul
                        (.refl w3015)
                        (.symm
                        (.deep w3016)
                        )
                        )
                        )
                        (.mul
                        (.refl w3015)
                        (.symm
                        (.mul_self w315)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3015 w315 w315)
                        )
                        )
                        (.mul
                        (.inv_mul w315)
                        (.refl w315)
                        )
                        )
                        (.one_mul w315)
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
                        (.mul_one w3015)
                        )
                        (.mul
                        (.refl w3015)
                        (.symm
                        (.deep w3016)
                        )
                        )
                        )
                        (.mul
                        (.refl w3015)
                        (.symm
                        (.mul_self w315)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3015 w315 w315)
                        )
                        )
                        (.mul
                        (.inv_mul w315)
                        (.refl w315)
                        )
                        )
                        (.one_mul w315)
                        )
                      )
                      (.deep w3019)
                    )
                    (.mul_one w315)
                  )
                )
              )
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.mul_one w3015)
                        )
                        (.mul
                        (.refl w3015)
                        (.symm
                        (.deep w3016)
                        )
                        )
                      )
                      (.mul
                        (.refl w3015)
                        (.symm
                        (.mul_self w315)
                        )
                      )
                    )
                    (.symm
                      (.assoc w3015 w315 w315)
                    )
                  )
                  (.mul
                    (.inv_mul w315)
                    (.refl w315)
                  )
                )
                (.one_mul w315)
              )
            )
          )
          (.trans
            (.trans
              (.comm
                (.sq
                  (.comm
                    (.comm
                      (.refl w1)
                      (.refl w2)
                    )
                    (.refl w0)
                  )
                )
                (.refl w1)
              )
              (.symm
                (.inv_comm w1 w139)
              )
            )
            (.trans
              (.inv
                (.comm
                  (.refl w1)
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
                        (.mul_one w149)
                        )
                        (.mul
                        (.refl w149)
                        (.symm
                        (.deep w150)
                        )
                        )
                      )
                      (.mul
                        (.refl w149)
                        (.symm
                        (.mul_self w148)
                        )
                      )
                    )
                    (.symm
                      (.assoc w149 w148 w148)
                    )
                  )
                  (.mul
                    (.inv_mul w148)
                    (.refl w148)
                  )
                )
                (.one_mul w148)
              )
            )
          )
        )
      )
    )
  )
  (.trans
    (.comm
      (.trans
        (.trans
          (.mul
            (.mul
              (.trans
                (.comm
                  (.symm
                    (.mul_self w3)
                  )
                  (.refl w0)
                )
                (.comm_mul_left w3 w3 w0)
              )
              (.symm
                (.mul_self w5)
              )
            )
            (.refl w8)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w5)
                        (.refl w8)
                      )
                      (.refl w5)
                    )
                    (.trans
                      (.assoc w5 w8 w5)
                      (.mul
                        (.refl w5)
                        (.refl w3020)
                      )
                    )
                  )
                  (.mul
                    (.refl w5)
                    (.refl w5)
                  )
                )
                (.trans
                  (.assoc w5 w3020 w3021)
                  (.mul
                    (.refl w5)
                    (.trans
                      (.assoc w8 w5 w3021)
                      (.mul
                        (.refl w8)
                        (.refl w3022)
                      )
                    )
                  )
                )
              )
              (.refl w8)
            )
            (.trans
              (.assoc w5 w3023 w8)
              (.mul
                (.refl w5)
                (.trans
                  (.assoc w8 w3022 w8)
                  (.mul
                    (.refl w8)
                    (.trans
                      (.assoc w5 w3021 w8)
                      (.mul
                        (.refl w5)
                        (.trans
                        (.assoc w5 w5 w8)
                        (.mul
                        (.refl w5)
                        (.refl w3024)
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
                        (.refl w3028)
                        (.mul
                        (.refl w5)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w8 w5 w3025)
                        )
                        (.mul
                        (.swap w8 w5)
                        (.refl w3025)
                        )
                        )
                        (.assoc w3024 w3029 w3025)
                        )
                        (.assoc w5 w8 w3030)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w5 w5 w3031)
                        )
                        (.mul
                        (.mul_self w5)
                        (.refl w3031)
                        )
                        )
                        )
                        (.mul
                        (.refl w139)
                        (.mul
                        (.refl w8)
                        (.mul
                        (.refl w3029)
                        (.mul
                        (.refl w5)
                        (.trans
                        (.swap w5 w8)
                        (.assoc w8 w5 w3032)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w139)
                        (.mul
                        (.refl w8)
                        (.mul
                        (.refl w3029)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w5 w8 w3033)
                        )
                        (.mul
                        (.swap w5 w8)
                        (.refl w3033)
                        )
                        )
                        (.assoc w3020 w3032 w3033)
                        )
                        (.assoc w8 w5 w3034)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w139)
                        (.mul
                        (.refl w8)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3029 w8 w3035)
                        )
                        (.mul
                        (.swap w3029 w8)
                        (.refl w3035)
                        )
                        )
                        (.assoc w3036 w3037 w3035)
                        )
                        (.assoc w8 w3029 w3038)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w139)
                        (.trans
                        (.symm
                        (.assoc w8 w8 w3039)
                        )
                        (.mul
                        (.mul_self w8)
                        (.refl w3039)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w139)
                        (.mul
                        (.refl w10)
                        (.mul
                        (.refl w3029)
                        (.mul
                        (.refl w3037)
                        (.mul
                        (.refl w5)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3032 w5 w3032)
                        )
                        (.mul
                        (.swap w3032 w5)
                        (.refl w3032)
                        )
                        )
                        (.assoc w3033 w3040 w3032)
                        )
                        (.assoc w5 w3032 w3041)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w139)
                        (.mul
                        (.refl w10)
                        (.mul
                        (.refl w3029)
                        (.mul
                        (.refl w3037)
                        (.trans
                        (.symm
                        (.assoc w5 w5 w3042)
                        )
                        (.mul
                        (.mul_self w5)
                        (.refl w3042)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w139)
                      (.mul
                        (.refl w10)
                        (.mul
                        (.refl w3029)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3037 w139 w3042)
                        )
                        (.mul
                        (.swap w3037 w139)
                        (.refl w3042)
                        )
                        )
                        (.assoc w3043 w3044 w3042)
                        )
                        (.assoc w139 w3037 w3045)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w139)
                    (.mul
                      (.refl w10)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3029 w139 w3046)
                        )
                        (.mul
                        (.swap w3029 w139)
                        (.refl w3046)
                        )
                        )
                        (.assoc w3047 w3048 w3046)
                        )
                        (.assoc w139 w3029 w3049)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w139)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w10 w139 w3050)
                        )
                        (.mul
                        (.swap w10 w139)
                        (.refl w3050)
                        )
                      )
                      (.assoc w3051 w3052 w3050)
                    )
                    (.assoc w139 w10 w3053)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w139 w139 w3054)
                )
                (.mul
                  (.mul_self w139)
                  (.refl w3054)
                )
              )
            )
            (.mul
              (.refl w3055)
              (.mul
                (.refl w10)
                (.mul
                  (.refl w3052)
                  (.mul
                    (.refl w3029)
                    (.mul
                      (.refl w3048)
                      (.mul
                        (.refl w3037)
                        (.mul
                        (.refl w3044)
                        (.mul
                        (.refl w3032)
                        (.trans
                        (.swap w3040 w3032)
                        (.assoc w3032 w3040 w3056)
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
            (.refl w3055)
            (.mul
              (.refl w10)
              (.mul
                (.refl w3052)
                (.mul
                  (.refl w3029)
                  (.mul
                    (.refl w3048)
                    (.mul
                      (.refl w3037)
                      (.mul
                        (.refl w3044)
                        (.trans
                        (.symm
                        (.assoc w3032 w3032 w3057)
                        )
                        (.mul
                        (.mul_self w3032)
                        (.refl w3057)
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
      (.refl w1)
    )
    (.deep w3067)
  )
)

private def rowFactors56 : List CWord :=
  [ w315, w148 ]

private theorem rowTrace56_checked : rowTrace56.check = true := by decide

private theorem rowTrace56_sound :
    eval dmModel.val rowTrace56.lhs = eval dmModel.val rowTrace56.rhs :=
  Deriv.sound dmModel rowTrace56 rowTrace56_checked

private theorem rowTrace56_lhs :
    rowTrace56.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors56 := by decide

private theorem rowTrace56_rhs : rowTrace56.rhs = (.one : CWord) := by decide

private theorem rowTrace56_kill : evalList dmModel rowFactors56 = 1 := by
  calc
    evalList dmModel rowFactors56 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors56) :=
      (eval_rightProduct dmModel rowFactors56).symm
    _ = eval dmModel.val rowTrace56.lhs := by rw [rowTrace56_lhs]
    _ = eval dmModel.val rowTrace56.rhs := rowTrace56_sound
    _ = 1 := by rw [rowTrace56_rhs]; rfl

/- Row 57: source relation 6011, shape `br(br(restrict))`. -/
def rowTrace57 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.comm
        (.comm
          (.trans
            (.mul
              (.trans
                (.mul
                  (.comm
                    (.sq
                      (.refl w1)
                    )
                    (.refl w1)
                  )
                  (.trans
                    (.sq
                      (.comm_self w1)
                    )
                    (.deep w1123)
                  )
                )
                (.mul_one w2687)
              )
              (.trans
                (.comm
                  (.comm_self w1)
                  (.refl w1)
                )
                (.deep w3068)
              )
            )
            (.mul_one w2687)
          )
          (.refl w1)
        )
        (.refl w0)
      )
      (.trans
        (.refl w3070)
        (.trans
          (.trans
            (.comm
              (.trans
                (.trans
                  (.comm
                    (.trans
                      (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.refl w1)
                      )
                      (.symm
                        (.inv_comm w1 w37)
                      )
                    )
                    (.refl w1)
                  )
                  (.symm
                    (.inv_comm w1 w3071)
                  )
                )
                (.inv
                  (.trans
                    (.trans
                      (.comm
                        (.refl w1)
                        (.inv
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                      )
                      (.comm_inv_right w1 w2545)
                    )
                    (.trans
                      (.mul
                        (.inv
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w2545 w1)
                        )
                        )
                        )
                        (.deep w3074)
                      )
                      (.mul_one w3076)
                    )
                  )
                )
              )
              (.refl w0)
            )
            (.symm
              (.inv_comm w0 w3077)
            )
          )
          (.trans
            (.inv
              (.trans
                (.trans
                  (.comm
                    (.refl w0)
                    (.inv
                      (.inv
                        (.inv
                        (.comm
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w1)
                        )
                        )
                        (.refl w1)
                        )
                        )
                      )
                    )
                  )
                  (.comm_inv_right w0 w3076)
                )
                (.trans
                  (.mul
                    (.trans
                      (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w0)
                        (.inv
                        (.inv
                        (.comm
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w1)
                        )
                        )
                        (.refl w1)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w0 w3075)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w0)
                        (.inv
                        (.comm
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w1)
                        )
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w0 w2547)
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
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w1)
                        )
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w2547 w0)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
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
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w3078)
                        )
                        (.mul
                        (.refl w3078)
                        (.symm
                        (.deep w3079)
                        )
                        )
                        )
                        (.mul
                        (.refl w3078)
                        (.symm
                        (.mul_self w2550)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3078 w2550 w2550)
                        )
                        )
                        (.mul
                        (.inv_mul w2550)
                        (.refl w2550)
                        )
                        )
                        (.one_mul w2550)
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
                        (.mul_one w3078)
                        )
                        (.mul
                        (.refl w3078)
                        (.symm
                        (.deep w3079)
                        )
                        )
                        )
                        (.mul
                        (.refl w3078)
                        (.symm
                        (.mul_self w2550)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3078 w2550 w2550)
                        )
                        )
                        (.mul
                        (.inv_mul w2550)
                        (.refl w2550)
                        )
                        )
                        (.one_mul w2550)
                        )
                        )
                        (.deep w3082)
                        )
                        (.mul_one w2550)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w3078)
                        )
                        (.mul
                        (.refl w3078)
                        (.symm
                        (.deep w3079)
                        )
                        )
                        )
                        (.mul
                        (.refl w3078)
                        (.symm
                        (.mul_self w2550)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3078 w2550 w2550)
                        )
                        )
                        (.mul
                        (.inv_mul w2550)
                        (.refl w2550)
                        )
                        )
                        (.one_mul w2550)
                        )
                        )
                        (.deep w3085)
                        )
                        (.mul_one w2550)
                        )
                        )
                      )
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w3078)
                        )
                        (.mul
                        (.refl w3078)
                        (.symm
                        (.deep w3079)
                        )
                        )
                        )
                        (.mul
                        (.refl w3078)
                        (.symm
                        (.mul_self w2550)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3078 w2550 w2550)
                        )
                        )
                        (.mul
                        (.inv_mul w2550)
                        (.refl w2550)
                        )
                        )
                        (.one_mul w2550)
                      )
                    )
                    (.deep w3088)
                  )
                  (.mul_one w2550)
                )
              )
            )
            (.trans
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.mul_one w3078)
                      )
                      (.mul
                        (.refl w3078)
                        (.symm
                        (.deep w3079)
                        )
                      )
                    )
                    (.mul
                      (.refl w3078)
                      (.symm
                        (.mul_self w2550)
                      )
                    )
                  )
                  (.symm
                    (.assoc w3078 w2550 w2550)
                  )
                )
                (.mul
                  (.inv_mul w2550)
                  (.refl w2550)
                )
              )
              (.one_mul w2550)
            )
          )
        )
      )
    )
  )
  (.trans
    (.comm
      (.comm
        (.trans
          (.trans
            (.mul
              (.mul
                (.trans
                  (.comm
                    (.symm
                      (.mul_self w1)
                    )
                    (.refl w1)
                  )
                  (.comm_mul_left w1 w1 w1)
                )
                (.symm
                  (.mul_self w3089)
                )
              )
              (.refl w3090)
            )
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.trans
                      (.mul
                        (.mul
                        (.refl w3089)
                        (.refl w3090)
                        )
                        (.refl w3089)
                      )
                      (.trans
                        (.assoc w3089 w3090 w3089)
                        (.mul
                        (.refl w3089)
                        (.refl w3091)
                        )
                      )
                    )
                    (.mul
                      (.refl w3089)
                      (.refl w3089)
                    )
                  )
                  (.trans
                    (.assoc w3089 w3091 w3092)
                    (.mul
                      (.refl w3089)
                      (.trans
                        (.assoc w3090 w3089 w3092)
                        (.mul
                        (.refl w3090)
                        (.refl w3093)
                        )
                      )
                    )
                  )
                )
                (.refl w3090)
              )
              (.trans
                (.assoc w3089 w3094 w3090)
                (.mul
                  (.refl w3089)
                  (.trans
                    (.assoc w3090 w3093 w3090)
                    (.mul
                      (.refl w3090)
                      (.trans
                        (.assoc w3089 w3092 w3090)
                        (.mul
                        (.refl w3089)
                        (.trans
                        (.assoc w3089 w3089 w3090)
                        (.mul
                        (.refl w3089)
                        (.refl w3095)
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
                        (.refl w3099)
                        (.mul
                        (.refl w3089)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3090 w3089 w3096)
                        )
                        (.mul
                        (.swap w3090 w3089)
                        (.refl w3096)
                        )
                        )
                        (.assoc w3095 w3100 w3096)
                        )
                        (.assoc w3089 w3090 w3101)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w3089 w3089 w3102)
                        )
                        (.mul
                        (.mul_self w3089)
                        (.refl w3102)
                        )
                        )
                        )
                        (.mul
                        (.refl w3103)
                        (.mul
                        (.refl w3090)
                        (.mul
                        (.refl w3100)
                        (.mul
                        (.refl w3089)
                        (.trans
                        (.swap w3089 w3090)
                        (.assoc w3090 w3089 w3104)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3103)
                        (.mul
                        (.refl w3090)
                        (.mul
                        (.refl w3100)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3089 w3090 w3105)
                        )
                        (.mul
                        (.swap w3089 w3090)
                        (.refl w3105)
                        )
                        )
                        (.assoc w3091 w3104 w3105)
                        )
                        (.assoc w3090 w3089 w3106)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3103)
                        (.mul
                        (.refl w3090)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3100 w3090 w3107)
                        )
                        (.mul
                        (.swap w3100 w3090)
                        (.refl w3107)
                        )
                        )
                        (.assoc w3108 w3109 w3107)
                        )
                        (.assoc w3090 w3100 w3110)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3103)
                        (.trans
                        (.symm
                        (.assoc w3090 w3090 w3111)
                        )
                        (.mul
                        (.mul_self w3090)
                        (.refl w3111)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3103)
                        (.mul
                        (.refl w3112)
                        (.mul
                        (.refl w3100)
                        (.mul
                        (.refl w3109)
                        (.mul
                        (.refl w3089)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3104 w3089 w3104)
                        )
                        (.mul
                        (.swap w3104 w3089)
                        (.refl w3104)
                        )
                        )
                        (.assoc w3105 w3113 w3104)
                        )
                        (.assoc w3089 w3104 w3114)
                        )
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3103)
                        (.mul
                        (.refl w3112)
                        (.mul
                        (.refl w3100)
                        (.mul
                        (.refl w3109)
                        (.trans
                        (.symm
                        (.assoc w3089 w3089 w3115)
                        )
                        (.mul
                        (.mul_self w3089)
                        (.refl w3115)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w3103)
                        (.mul
                        (.refl w3112)
                        (.mul
                        (.refl w3100)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3109 w3103 w3115)
                        )
                        (.mul
                        (.swap w3109 w3103)
                        (.refl w3115)
                        )
                        )
                        (.assoc w3116 w3117 w3115)
                        )
                        (.assoc w3103 w3109 w3118)
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w3103)
                      (.mul
                        (.refl w3112)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3100 w3103 w3119)
                        )
                        (.mul
                        (.swap w3100 w3103)
                        (.refl w3119)
                        )
                        )
                        (.assoc w3120 w3121 w3119)
                        )
                        (.assoc w3103 w3100 w3122)
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w3103)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w3112 w3103 w3123)
                        )
                        (.mul
                        (.swap w3112 w3103)
                        (.refl w3123)
                        )
                        )
                        (.assoc w3124 w3125 w3123)
                      )
                      (.assoc w3103 w3112 w3126)
                    )
                  )
                )
                (.trans
                  (.symm
                    (.assoc w3103 w3103 w3127)
                  )
                  (.mul
                    (.mul_self w3103)
                    (.refl w3127)
                  )
                )
              )
              (.mul
                (.refl w3128)
                (.mul
                  (.refl w3112)
                  (.mul
                    (.refl w3125)
                    (.mul
                      (.refl w3100)
                      (.mul
                        (.refl w3121)
                        (.mul
                        (.refl w3109)
                        (.mul
                        (.refl w3117)
                        (.mul
                        (.refl w3104)
                        (.trans
                        (.swap w3113 w3104)
                        (.assoc w3104 w3113 w3129)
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
              (.refl w3128)
              (.mul
                (.refl w3112)
                (.mul
                  (.refl w3125)
                  (.mul
                    (.refl w3100)
                    (.mul
                      (.refl w3121)
                      (.mul
                        (.refl w3109)
                        (.mul
                        (.refl w3117)
                        (.trans
                        (.symm
                        (.assoc w3104 w3104 w3130)
                        )
                        (.mul
                        (.mul_self w3104)
                        (.refl w3130)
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
        (.refl w1)
      )
      (.refl w0)
    )
    (.deep w3141)
  )
)

private def rowFactors57 : List CWord :=
  [ w2550 ]

private theorem rowTrace57_checked : rowTrace57.check = true := by decide

private theorem rowTrace57_sound :
    eval dmModel.val rowTrace57.lhs = eval dmModel.val rowTrace57.rhs :=
  Deriv.sound dmModel rowTrace57 rowTrace57_checked

private theorem rowTrace57_lhs :
    rowTrace57.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors57 := by decide

private theorem rowTrace57_rhs : rowTrace57.rhs = (.one : CWord) := by decide

private theorem rowTrace57_kill : evalList dmModel rowFactors57 = 1 := by
  calc
    evalList dmModel rowFactors57 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors57) :=
      (eval_rightProduct dmModel rowFactors57).symm
    _ = eval dmModel.val rowTrace57.lhs := by rw [rowTrace57_lhs]
    _ = eval dmModel.val rowTrace57.rhs := rowTrace57_sound
    _ = 1 := by rw [rowTrace57_rhs]; rfl

/- Row 58: source relation 6707, shape `sq(restrict)`. -/
def rowTrace58 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.sq_mul w3144 w3145)
          (.trans
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.trans
                      (.sq_mul w3142 w3143)
                      (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.sq
                        (.comm
                        (.sq
                        (.refl w83)
                        )
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        (.sq
                        (.sq
                        (.comm
                        (.refl w83)
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        )
                        )
                        (.deep w3146)
                        )
                        (.mul_one w3149)
                        )
                        (.deep w3150)
                        )
                        (.mul_one w3149)
                      )
                    )
                    (.sq
                      (.comm
                        (.comm
                        (.refl w83)
                        (.sq
                        (.refl w1)
                        )
                        )
                        (.refl w83)
                      )
                    )
                  )
                  (.deep w3151)
                )
                (.mul_one w3153)
              )
              (.deep w3154)
            )
            (.mul_one w3153)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w3147)
              (.refl w3148)
            )
            (.refl w3152)
          )
          (.trans
            (.assoc w3147 w3148 w3152)
            (.mul
              (.refl w3147)
              (.refl w3155)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w3147)
              (.mul
                (.refl w3148)
                (.refl w3152)
              )
            )
            (.mul
              (.trans
                (.trans
                  (.sq
                    (.trans
                      (.comm
                        (.sq
                        (.refl w83)
                        )
                        (.sq
                        (.refl w1)
                        )
                      )
                      (.symm
                        (.inv_comm w37 w328)
                      )
                    )
                  )
                  (.symm
                    (.inv_sq w951)
                  )
                )
                (.trans
                  (.inv
                    (.sq
                      (.comm
                        (.sq
                        (.refl w1)
                        )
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
                        (.mul_one w3156)
                        )
                        (.mul
                        (.refl w3156)
                        (.symm
                        (.deep w995)
                        )
                        )
                        )
                        (.mul
                        (.refl w3156)
                        (.symm
                        (.mul_self w954)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3156 w954 w954)
                        )
                      )
                      (.mul
                        (.inv_mul w954)
                        (.refl w954)
                      )
                    )
                    (.one_mul w954)
                  )
                )
              )
              (.mul
                (.sq
                  (.sq
                    (.comm
                      (.refl w83)
                      (.sq
                        (.refl w1)
                      )
                    )
                  )
                )
                (.sq
                  (.comm
                    (.comm
                      (.refl w83)
                      (.sq
                        (.refl w1)
                      )
                    )
                    (.refl w83)
                  )
                )
              )
            )
          )
          (.mul
            (.refl w954)
            (.trans
              (.swap w3148 w3152)
              (.trans
                (.mul
                  (.mul
                    (.refl w3152)
                    (.refl w3148)
                  )
                  (.deep w3157)
                )
                (.mul_one w3158)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w954 w3152 w3148)
              )
              (.mul
                (.swap w954 w3152)
                (.refl w3148)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w3152)
                    (.refl w954)
                  )
                  (.deep w3159)
                )
                (.mul_one w3160)
              )
              (.refl w3148)
            )
          )
          (.assoc w3152 w954 w3148)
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
                    (.mul_self w83)
                  )
                  (.refl w37)
                )
                (.comm_mul_left w83 w83 w37)
              )
              (.symm
                (.mul_self w2035)
              )
            )
            (.refl w3145)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w2035)
                        (.refl w3145)
                      )
                      (.refl w2035)
                    )
                    (.trans
                      (.assoc w2035 w3145 w2035)
                      (.mul
                        (.refl w2035)
                        (.refl w3161)
                      )
                    )
                  )
                  (.mul
                    (.refl w2035)
                    (.refl w2035)
                  )
                )
                (.trans
                  (.assoc w2035 w3161 w3162)
                  (.mul
                    (.refl w2035)
                    (.trans
                      (.assoc w3145 w2035 w3162)
                      (.mul
                        (.refl w3145)
                        (.refl w3163)
                      )
                    )
                  )
                )
              )
              (.refl w3145)
            )
            (.trans
              (.assoc w2035 w3164 w3145)
              (.mul
                (.refl w2035)
                (.trans
                  (.assoc w3145 w3163 w3145)
                  (.mul
                    (.refl w3145)
                    (.trans
                      (.assoc w2035 w3162 w3145)
                      (.mul
                        (.refl w2035)
                        (.trans
                        (.assoc w2035 w2035 w3145)
                        (.mul
                        (.refl w2035)
                        (.refl w3165)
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
                        (.refl w3169)
                        (.mul
                        (.refl w2035)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3145 w2035 w3166)
                        )
                        (.mul
                        (.swap w3145 w2035)
                        (.refl w3166)
                        )
                        )
                        (.assoc w3165 w3170 w3166)
                        )
                        (.assoc w2035 w3145 w3171)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w2035 w2035 w3172)
                        )
                        (.mul
                        (.mul_self w2035)
                        (.refl w3172)
                        )
                        )
                        )
                        (.mul
                        (.refl w3143)
                        (.mul
                        (.refl w3145)
                        (.mul
                        (.refl w3170)
                        (.mul
                        (.refl w2035)
                        (.trans
                        (.swap w2035 w3145)
                        (.assoc w3145 w2035 w3173)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3143)
                        (.mul
                        (.refl w3145)
                        (.mul
                        (.refl w3170)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2035 w3145 w3174)
                        )
                        (.mul
                        (.swap w2035 w3145)
                        (.refl w3174)
                        )
                        )
                        (.assoc w3161 w3173 w3174)
                        )
                        (.assoc w3145 w2035 w3175)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3143)
                        (.mul
                        (.refl w3145)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3170 w3145 w3176)
                        )
                        (.mul
                        (.swap w3170 w3145)
                        (.refl w3176)
                        )
                        )
                        (.assoc w3177 w3178 w3176)
                        )
                        (.assoc w3145 w3170 w3179)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3143)
                        (.trans
                        (.symm
                        (.assoc w3145 w3145 w3180)
                        )
                        (.mul
                        (.mul_self w3145)
                        (.refl w3180)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w3143)
                        (.mul
                        (.refl w3152)
                        (.mul
                        (.refl w3170)
                        (.mul
                        (.refl w3178)
                        (.mul
                        (.refl w2035)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3173 w2035 w3173)
                        )
                        (.mul
                        (.swap w3173 w2035)
                        (.refl w3173)
                        )
                        )
                        (.assoc w3174 w3181 w3173)
                        )
                        (.assoc w2035 w3173 w3182)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w3143)
                        (.mul
                        (.refl w3152)
                        (.mul
                        (.refl w3170)
                        (.mul
                        (.refl w3178)
                        (.trans
                        (.symm
                        (.assoc w2035 w2035 w3183)
                        )
                        (.mul
                        (.mul_self w2035)
                        (.refl w3183)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w3143)
                      (.mul
                        (.refl w3152)
                        (.mul
                        (.refl w3170)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3178 w3143 w3183)
                        )
                        (.mul
                        (.swap w3178 w3143)
                        (.refl w3183)
                        )
                        )
                        (.assoc w3184 w3185 w3183)
                        )
                        (.assoc w3143 w3178 w3186)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w3143)
                    (.mul
                      (.refl w3152)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3170 w3143 w3187)
                        )
                        (.mul
                        (.swap w3170 w3143)
                        (.refl w3187)
                        )
                        )
                        (.assoc w3188 w3189 w3187)
                        )
                        (.assoc w3143 w3170 w3190)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w3143)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w3152 w3143 w3191)
                        )
                        (.mul
                        (.swap w3152 w3143)
                        (.refl w3191)
                        )
                      )
                      (.assoc w3192 w3193 w3191)
                    )
                    (.assoc w3143 w3152 w3194)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w3143 w3143 w3195)
                )
                (.mul
                  (.mul_self w3143)
                  (.refl w3195)
                )
              )
            )
            (.mul
              (.refl w3148)
              (.mul
                (.refl w3152)
                (.mul
                  (.refl w3193)
                  (.mul
                    (.refl w3170)
                    (.mul
                      (.refl w3189)
                      (.mul
                        (.refl w3178)
                        (.mul
                        (.refl w3185)
                        (.mul
                        (.refl w3173)
                        (.trans
                        (.swap w3181 w3173)
                        (.assoc w3173 w3181 w3196)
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
            (.refl w3148)
            (.mul
              (.refl w3152)
              (.mul
                (.refl w3193)
                (.mul
                  (.refl w3170)
                  (.mul
                    (.refl w3189)
                    (.mul
                      (.refl w3178)
                      (.mul
                        (.refl w3185)
                        (.trans
                        (.symm
                        (.assoc w3173 w3173 w3197)
                        )
                        (.mul
                        (.mul_self w3173)
                        (.refl w3197)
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
    (.deep w3207)
  )
)

private def rowFactors58 : List CWord :=
  [ w3152, w954, w3148 ]

private theorem rowTrace58_checked : rowTrace58.check = true := by decide

private theorem rowTrace58_sound :
    eval dmModel.val rowTrace58.lhs = eval dmModel.val rowTrace58.rhs :=
  Deriv.sound dmModel rowTrace58 rowTrace58_checked

private theorem rowTrace58_lhs :
    rowTrace58.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors58 := by decide

private theorem rowTrace58_rhs : rowTrace58.rhs = (.one : CWord) := by decide

private theorem rowTrace58_kill : evalList dmModel rowFactors58 = 1 := by
  calc
    evalList dmModel rowFactors58 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors58) :=
      (eval_rightProduct dmModel rowFactors58).symm
    _ = eval dmModel.val rowTrace58.lhs := by rw [rowTrace58_lhs]
    _ = eval dmModel.val rowTrace58.rhs := rowTrace58_sound
    _ = 1 := by rw [rowTrace58_rhs]; rfl

/- Row 59: source relation 6714, shape `sq(restrict)`. -/
def rowTrace59 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.sq_mul w2296 w2297)
          (.trans
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.trans
                      (.sq_mul w1007 w2295)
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
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        )
                        (.sq
                        (.sq
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        )
                        (.deep w3208)
                        )
                        (.mul_one w3209)
                        )
                        (.deep w3210)
                        )
                        (.mul_one w3209)
                      )
                    )
                    (.sq
                      (.comm
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        (.refl w1)
                      )
                    )
                  )
                  (.deep w3211)
                )
                (.mul_one w3212)
              )
              (.deep w3213)
            )
            (.mul_one w3212)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w1010)
              (.refl w2374)
            )
            (.refl w2358)
          )
          (.trans
            (.assoc w1010 w2374 w2358)
            (.mul
              (.refl w1010)
              (.refl w3214)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w1010)
              (.mul
                (.refl w2374)
                (.refl w2358)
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
                        (.refl w83)
                        (.refl w2)
                        )
                      )
                      (.symm
                        (.inv_comm w90 w37)
                      )
                    )
                  )
                  (.symm
                    (.inv_sq w354)
                  )
                )
                (.trans
                  (.inv
                    (.sq
                      (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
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
                        (.mul_one w1016)
                        )
                        (.mul
                        (.refl w1016)
                        (.symm
                        (.deep w1017)
                        )
                        )
                        )
                        (.mul
                        (.refl w1016)
                        (.symm
                        (.mul_self w1015)
                        )
                        )
                        )
                        (.symm
                        (.assoc w1016 w1015 w1015)
                        )
                      )
                      (.mul
                        (.inv_mul w1015)
                        (.refl w1015)
                      )
                    )
                    (.one_mul w1015)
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
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w90 w1)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w1829)
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w1832)
                    )
                  )
                  (.trans
                    (.inv
                      (.sq
                        (.sq
                        (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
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
                        (.mul_one w3216)
                        )
                        (.mul
                        (.refl w3216)
                        (.symm
                        (.deep w3217)
                        )
                        )
                        )
                        (.mul
                        (.refl w3216)
                        (.symm
                        (.mul_self w3215)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3216 w3215 w3215)
                        )
                        )
                        (.mul
                        (.inv_mul w3215)
                        (.refl w3215)
                        )
                      )
                      (.one_mul w3215)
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
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w90 w1)
                        )
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w2314)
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
                        (.refl w83)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w1 w1829)
                        )
                        (.trans
                        (.mul
                        (.inv
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w1829 w1)
                        )
                        )
                        )
                        (.deep w2317)
                        )
                        (.mul_one w2320)
                        )
                        )
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w2320)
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
                        (.refl w83)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w2319)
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
                        (.refl w83)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w2318)
                        )
                        )
                        (.trans
                        (.inv
                        (.sq
                        (.comm
                        (.comm
                        (.comm
                        (.refl w83)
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
                        (.mul_one w3219)
                        )
                        (.mul
                        (.refl w3219)
                        (.symm
                        (.deep w3220)
                        )
                        )
                        )
                        (.mul
                        (.refl w3219)
                        (.symm
                        (.mul_self w3218)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3219 w3218 w3218)
                        )
                        )
                        (.mul
                        (.inv_mul w3218)
                        (.refl w3218)
                        )
                        )
                        (.one_mul w3218)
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
                        (.mul_one w3219)
                        )
                        (.mul
                        (.refl w3219)
                        (.symm
                        (.deep w3220)
                        )
                        )
                        )
                        (.mul
                        (.refl w3219)
                        (.symm
                        (.mul_self w3218)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3219 w3218 w3218)
                        )
                        )
                        (.mul
                        (.inv_mul w3218)
                        (.refl w3218)
                        )
                        )
                        (.one_mul w3218)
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
                        (.mul_one w3219)
                        )
                        (.mul
                        (.refl w3219)
                        (.symm
                        (.deep w3220)
                        )
                        )
                        )
                        (.mul
                        (.refl w3219)
                        (.symm
                        (.mul_self w3218)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3219 w3218 w3218)
                        )
                        )
                        (.mul
                        (.inv_mul w3218)
                        (.refl w3218)
                        )
                      )
                      (.one_mul w3218)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w1015)
            (.trans
              (.swap w3215 w3218)
              (.trans
                (.mul
                  (.mul
                    (.refl w3218)
                    (.refl w3215)
                  )
                  (.deep w3221)
                )
                (.mul_one w3222)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w1015 w3218 w3215)
              )
              (.mul
                (.swap w1015 w3218)
                (.refl w3215)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w3218)
                    (.refl w1015)
                  )
                  (.deep w3223)
                )
                (.mul_one w3224)
              )
              (.refl w3215)
            )
          )
          (.assoc w3218 w1015 w3215)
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
                  (.refl w90)
                )
                (.comm_mul_left w1 w1 w90)
              )
              (.symm
                (.mul_self w2294)
              )
            )
            (.refl w2297)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w2294)
                        (.refl w2297)
                      )
                      (.refl w2294)
                    )
                    (.trans
                      (.assoc w2294 w2297 w2294)
                      (.mul
                        (.refl w2294)
                        (.refl w2338)
                      )
                    )
                  )
                  (.mul
                    (.refl w2294)
                    (.refl w2294)
                  )
                )
                (.trans
                  (.assoc w2294 w2338 w2339)
                  (.mul
                    (.refl w2294)
                    (.trans
                      (.assoc w2297 w2294 w2339)
                      (.mul
                        (.refl w2297)
                        (.refl w2340)
                      )
                    )
                  )
                )
              )
              (.refl w2297)
            )
            (.trans
              (.assoc w2294 w2341 w2297)
              (.mul
                (.refl w2294)
                (.trans
                  (.assoc w2297 w2340 w2297)
                  (.mul
                    (.refl w2297)
                    (.trans
                      (.assoc w2294 w2339 w2297)
                      (.mul
                        (.refl w2294)
                        (.trans
                        (.assoc w2294 w2294 w2297)
                        (.mul
                        (.refl w2294)
                        (.refl w2342)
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
                        (.refl w2346)
                        (.mul
                        (.refl w2294)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2297 w2294 w2343)
                        )
                        (.mul
                        (.swap w2297 w2294)
                        (.refl w2343)
                        )
                        )
                        (.assoc w2342 w2347 w2343)
                        )
                        (.assoc w2294 w2297 w2348)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w2294 w2294 w2349)
                        )
                        (.mul
                        (.mul_self w2294)
                        (.refl w2349)
                        )
                        )
                        )
                        (.mul
                        (.refl w2295)
                        (.mul
                        (.refl w2297)
                        (.mul
                        (.refl w2347)
                        (.mul
                        (.refl w2294)
                        (.trans
                        (.swap w2294 w2297)
                        (.assoc w2297 w2294 w2350)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2295)
                        (.mul
                        (.refl w2297)
                        (.mul
                        (.refl w2347)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2294 w2297 w2351)
                        )
                        (.mul
                        (.swap w2294 w2297)
                        (.refl w2351)
                        )
                        )
                        (.assoc w2338 w2350 w2351)
                        )
                        (.assoc w2297 w2294 w2352)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2295)
                        (.mul
                        (.refl w2297)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2347 w2297 w2353)
                        )
                        (.mul
                        (.swap w2347 w2297)
                        (.refl w2353)
                        )
                        )
                        (.assoc w2354 w2355 w2353)
                        )
                        (.assoc w2297 w2347 w2356)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2295)
                        (.trans
                        (.symm
                        (.assoc w2297 w2297 w2357)
                        )
                        (.mul
                        (.mul_self w2297)
                        (.refl w2357)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2295)
                        (.mul
                        (.refl w2358)
                        (.mul
                        (.refl w2347)
                        (.mul
                        (.refl w2355)
                        (.mul
                        (.refl w2294)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2350 w2294 w2350)
                        )
                        (.mul
                        (.swap w2350 w2294)
                        (.refl w2350)
                        )
                        )
                        (.assoc w2351 w2359 w2350)
                        )
                        (.assoc w2294 w2350 w2360)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w2295)
                        (.mul
                        (.refl w2358)
                        (.mul
                        (.refl w2347)
                        (.mul
                        (.refl w2355)
                        (.trans
                        (.symm
                        (.assoc w2294 w2294 w2361)
                        )
                        (.mul
                        (.mul_self w2294)
                        (.refl w2361)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w2295)
                      (.mul
                        (.refl w2358)
                        (.mul
                        (.refl w2347)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2355 w2295 w2361)
                        )
                        (.mul
                        (.swap w2355 w2295)
                        (.refl w2361)
                        )
                        )
                        (.assoc w2362 w2363 w2361)
                        )
                        (.assoc w2295 w2355 w2364)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w2295)
                    (.mul
                      (.refl w2358)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2347 w2295 w2365)
                        )
                        (.mul
                        (.swap w2347 w2295)
                        (.refl w2365)
                        )
                        )
                        (.assoc w2366 w2367 w2365)
                        )
                        (.assoc w2295 w2347 w2368)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w2295)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w2358 w2295 w2369)
                        )
                        (.mul
                        (.swap w2358 w2295)
                        (.refl w2369)
                        )
                      )
                      (.assoc w2370 w2371 w2369)
                    )
                    (.assoc w2295 w2358 w2372)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w2295 w2295 w2373)
                )
                (.mul
                  (.mul_self w2295)
                  (.refl w2373)
                )
              )
            )
            (.mul
              (.refl w2374)
              (.mul
                (.refl w2358)
                (.mul
                  (.refl w2371)
                  (.mul
                    (.refl w2347)
                    (.mul
                      (.refl w2367)
                      (.mul
                        (.refl w2355)
                        (.mul
                        (.refl w2363)
                        (.mul
                        (.refl w2350)
                        (.trans
                        (.swap w2359 w2350)
                        (.assoc w2350 w2359 w2375)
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
            (.refl w2374)
            (.mul
              (.refl w2358)
              (.mul
                (.refl w2371)
                (.mul
                  (.refl w2347)
                  (.mul
                    (.refl w2367)
                    (.mul
                      (.refl w2355)
                      (.mul
                        (.refl w2363)
                        (.trans
                        (.symm
                        (.assoc w2350 w2350 w2376)
                        )
                        (.mul
                        (.mul_self w2350)
                        (.refl w2376)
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
    (.deep w3225)
  )
)

private def rowFactors59 : List CWord :=
  [ w3218, w1015, w3215 ]

private theorem rowTrace59_checked : rowTrace59.check = true := by decide

private theorem rowTrace59_sound :
    eval dmModel.val rowTrace59.lhs = eval dmModel.val rowTrace59.rhs :=
  Deriv.sound dmModel rowTrace59 rowTrace59_checked

private theorem rowTrace59_lhs :
    rowTrace59.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors59 := by decide

private theorem rowTrace59_rhs : rowTrace59.rhs = (.one : CWord) := by decide

private theorem rowTrace59_kill : evalList dmModel rowFactors59 = 1 := by
  calc
    evalList dmModel rowFactors59 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors59) :=
      (eval_rightProduct dmModel rowFactors59).symm
    _ = eval dmModel.val rowTrace59.lhs := by rw [rowTrace59_lhs]
    _ = eval dmModel.val rowTrace59.rhs := rowTrace59_sound
    _ = 1 := by rw [rowTrace59_rhs]; rfl

/- Row 60: source relation 6715, shape `sq(restrict)`. -/
def rowTrace60 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.sq_mul w2388 w180)
          (.trans
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.trans
                      (.sq_mul w2387 w172)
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
                        (.sq
                        (.refl w0)
                        )
                        )
                        )
                        (.sq
                        (.sq
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w0)
                        )
                        )
                        )
                        )
                        )
                        (.deep w3226)
                        )
                        (.mul_one w3228)
                        )
                        (.deep w3229)
                        )
                        (.mul_one w3228)
                      )
                    )
                    (.sq
                      (.comm
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w0)
                        )
                        )
                        (.refl w1)
                      )
                    )
                  )
                  (.deep w3230)
                )
                (.mul_one w3231)
              )
              (.deep w3232)
            )
            (.mul_one w3231)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w3227)
              (.refl w173)
            )
            (.refl w183)
          )
          (.trans
            (.assoc w3227 w173 w183)
            (.mul
              (.refl w3227)
              (.refl w3233)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w3227)
              (.mul
                (.refl w173)
                (.refl w183)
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
                        (.sq
                        (.refl w0)
                        )
                      )
                      (.symm
                        (.inv_comm w170 w37)
                      )
                    )
                  )
                  (.symm
                    (.inv_sq w370)
                  )
                )
                (.trans
                  (.inv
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
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w3235)
                        )
                        (.mul
                        (.refl w3235)
                        (.symm
                        (.deep w3236)
                        )
                        )
                        )
                        (.mul
                        (.refl w3235)
                        (.symm
                        (.mul_self w3234)
                        )
                        )
                        )
                        (.symm
                        (.assoc w3235 w3234 w3234)
                        )
                      )
                      (.mul
                        (.inv_mul w3234)
                        (.refl w3234)
                      )
                    )
                    (.one_mul w3234)
                  )
                )
              )
              (.mul
                (.sq
                  (.sq
                    (.comm
                      (.refl w1)
                      (.sq
                        (.refl w0)
                      )
                    )
                  )
                )
                (.sq
                  (.comm
                    (.comm
                      (.refl w1)
                      (.sq
                        (.refl w0)
                      )
                    )
                    (.refl w1)
                  )
                )
              )
            )
          )
          (.mul
            (.refl w3234)
            (.trans
              (.swap w173 w183)
              (.trans
                (.mul
                  (.mul
                    (.refl w183)
                    (.refl w173)
                  )
                  (.deep w3237)
                )
                (.mul_one w3238)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w3234 w183 w173)
              )
              (.mul
                (.swap w3234 w183)
                (.refl w173)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w183)
                    (.refl w3234)
                  )
                  (.deep w3239)
                )
                (.mul_one w3240)
              )
              (.refl w173)
            )
          )
          (.assoc w183 w3234 w173)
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
                  (.refl w170)
                )
                (.comm_mul_left w1 w1 w170)
              )
              (.symm
                (.mul_self w171)
              )
            )
            (.refl w180)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w171)
                        (.refl w180)
                      )
                      (.refl w171)
                    )
                    (.trans
                      (.assoc w171 w180 w171)
                      (.mul
                        (.refl w171)
                        (.refl w2405)
                      )
                    )
                  )
                  (.mul
                    (.refl w171)
                    (.refl w171)
                  )
                )
                (.trans
                  (.assoc w171 w2405 w2406)
                  (.mul
                    (.refl w171)
                    (.trans
                      (.assoc w180 w171 w2406)
                      (.mul
                        (.refl w180)
                        (.refl w2407)
                      )
                    )
                  )
                )
              )
              (.refl w180)
            )
            (.trans
              (.assoc w171 w2408 w180)
              (.mul
                (.refl w171)
                (.trans
                  (.assoc w180 w2407 w180)
                  (.mul
                    (.refl w180)
                    (.trans
                      (.assoc w171 w2406 w180)
                      (.mul
                        (.refl w171)
                        (.trans
                        (.assoc w171 w171 w180)
                        (.mul
                        (.refl w171)
                        (.refl w2409)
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
                        (.refl w2413)
                        (.mul
                        (.refl w171)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w180 w171 w2410)
                        )
                        (.mul
                        (.swap w180 w171)
                        (.refl w2410)
                        )
                        )
                        (.assoc w2409 w2414 w2410)
                        )
                        (.assoc w171 w180 w2415)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w171 w171 w2416)
                        )
                        (.mul
                        (.mul_self w171)
                        (.refl w2416)
                        )
                        )
                        )
                        (.mul
                        (.refl w172)
                        (.mul
                        (.refl w180)
                        (.mul
                        (.refl w2414)
                        (.mul
                        (.refl w171)
                        (.trans
                        (.swap w171 w180)
                        (.assoc w180 w171 w2417)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w172)
                        (.mul
                        (.refl w180)
                        (.mul
                        (.refl w2414)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w171 w180 w2418)
                        )
                        (.mul
                        (.swap w171 w180)
                        (.refl w2418)
                        )
                        )
                        (.assoc w2405 w2417 w2418)
                        )
                        (.assoc w180 w171 w2419)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w172)
                        (.mul
                        (.refl w180)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2414 w180 w2420)
                        )
                        (.mul
                        (.swap w2414 w180)
                        (.refl w2420)
                        )
                        )
                        (.assoc w2421 w2422 w2420)
                        )
                        (.assoc w180 w2414 w2423)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w172)
                        (.trans
                        (.symm
                        (.assoc w180 w180 w2424)
                        )
                        (.mul
                        (.mul_self w180)
                        (.refl w2424)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w172)
                        (.mul
                        (.refl w183)
                        (.mul
                        (.refl w2414)
                        (.mul
                        (.refl w2422)
                        (.mul
                        (.refl w171)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2417 w171 w2417)
                        )
                        (.mul
                        (.swap w2417 w171)
                        (.refl w2417)
                        )
                        )
                        (.assoc w2418 w2425 w2417)
                        )
                        (.assoc w171 w2417 w2426)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w172)
                        (.mul
                        (.refl w183)
                        (.mul
                        (.refl w2414)
                        (.mul
                        (.refl w2422)
                        (.trans
                        (.symm
                        (.assoc w171 w171 w2427)
                        )
                        (.mul
                        (.mul_self w171)
                        (.refl w2427)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w172)
                      (.mul
                        (.refl w183)
                        (.mul
                        (.refl w2414)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2422 w172 w2427)
                        )
                        (.mul
                        (.swap w2422 w172)
                        (.refl w2427)
                        )
                        )
                        (.assoc w2428 w2429 w2427)
                        )
                        (.assoc w172 w2422 w2430)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w172)
                    (.mul
                      (.refl w183)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2414 w172 w2431)
                        )
                        (.mul
                        (.swap w2414 w172)
                        (.refl w2431)
                        )
                        )
                        (.assoc w2432 w2433 w2431)
                        )
                        (.assoc w172 w2414 w2434)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w172)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w183 w172 w2435)
                        )
                        (.mul
                        (.swap w183 w172)
                        (.refl w2435)
                        )
                      )
                      (.assoc w2436 w2437 w2435)
                    )
                    (.assoc w172 w183 w2438)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w172 w172 w2439)
                )
                (.mul
                  (.mul_self w172)
                  (.refl w2439)
                )
              )
            )
            (.mul
              (.refl w173)
              (.mul
                (.refl w183)
                (.mul
                  (.refl w2437)
                  (.mul
                    (.refl w2414)
                    (.mul
                      (.refl w2433)
                      (.mul
                        (.refl w2422)
                        (.mul
                        (.refl w2429)
                        (.mul
                        (.refl w2417)
                        (.trans
                        (.swap w2425 w2417)
                        (.assoc w2417 w2425 w2440)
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
            (.refl w173)
            (.mul
              (.refl w183)
              (.mul
                (.refl w2437)
                (.mul
                  (.refl w2414)
                  (.mul
                    (.refl w2433)
                    (.mul
                      (.refl w2422)
                      (.mul
                        (.refl w2429)
                        (.trans
                        (.symm
                        (.assoc w2417 w2417 w2441)
                        )
                        (.mul
                        (.mul_self w2417)
                        (.refl w2441)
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
    (.deep w3241)
  )
)

private def rowFactors60 : List CWord :=
  [ w183, w3234, w173 ]

private theorem rowTrace60_checked : rowTrace60.check = true := by decide

private theorem rowTrace60_sound :
    eval dmModel.val rowTrace60.lhs = eval dmModel.val rowTrace60.rhs :=
  Deriv.sound dmModel rowTrace60 rowTrace60_checked

private theorem rowTrace60_lhs :
    rowTrace60.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors60 := by decide

private theorem rowTrace60_rhs : rowTrace60.rhs = (.one : CWord) := by decide

end GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal
