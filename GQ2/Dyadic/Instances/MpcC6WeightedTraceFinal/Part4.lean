/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using OpenAI Codex
-/
module

public import GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part3
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part1
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part2
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part3

@[expose] public section

/-!
Part 4 of 8 of `GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal`,
which documents the whole.  The parts share their private declarations through `import all`.
-/

namespace GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal

open GQ2 GQ2.Roe.Labute
open GQ2.Dyadic.Instances.MpcC6WeightedChecker
open GQ2.Dyadic.Instances.MpcC6WeightedChecker.CWord
open GQ2.Dyadic.Instances.MpcMk
open GQ2.Dyadic.Instances.MpcMkC6

private theorem rowTrace14_kill : evalList dmModel rowFactors14 = 1 := by
  calc
    evalList dmModel rowFactors14 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors14) :=
      (eval_rightProduct dmModel rowFactors14).symm
    _ = eval dmModel.val rowTrace14.lhs := by rw [rowTrace14_lhs]
    _ = eval dmModel.val rowTrace14.rhs := rowTrace14_sound
    _ = 1 := by rw [rowTrace14_rhs]; rfl

/- Row 15: source relation 2965, shape `restrict`. -/
def rowTrace15 : Deriv :=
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
                (.refl w2)
                (.sq
                  (.refl w0)
                )
              )
            )
            (.sq
              (.comm
                (.refl w1)
                (.comm
                  (.refl w2)
                  (.sq
                    (.refl w0)
                  )
                )
              )
            )
          )
          (.comm
            (.comm
              (.refl w1)
              (.comm
                (.refl w2)
                (.sq
                  (.refl w0)
                )
              )
            )
            (.refl w1)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w757)
              (.refl w758)
            )
            (.refl w759)
          )
          (.trans
            (.assoc w757 w758 w759)
            (.mul
              (.refl w757)
              (.refl w760)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w757)
              (.mul
                (.refl w758)
                (.refl w759)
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
                      (.refl w2)
                      (.sq
                        (.refl w0)
                      )
                    )
                  )
                  (.symm
                    (.inv_comm w186 w37)
                  )
                )
                (.trans
                  (.inv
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
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w761)
                        )
                        (.mul
                        (.refl w761)
                        (.symm
                        (.deep w762)
                        )
                        )
                        )
                        (.mul
                        (.refl w761)
                        (.symm
                        (.mul_self w369)
                        )
                        )
                        )
                        (.symm
                        (.assoc w761 w369 w369)
                        )
                      )
                      (.mul
                        (.inv_mul w369)
                        (.refl w369)
                      )
                    )
                    (.one_mul w369)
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
                        (.refl w2)
                        (.sq
                        (.refl w0)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w186 w1)
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w191)
                    )
                  )
                  (.trans
                    (.inv
                      (.sq
                        (.comm
                        (.comm
                        (.refl w2)
                        (.sq
                        (.refl w0)
                        )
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
                        (.mul_one w195)
                        )
                        (.mul
                        (.refl w195)
                        (.symm
                        (.deep w196)
                        )
                        )
                        )
                        (.mul
                        (.refl w195)
                        (.symm
                        (.mul_self w194)
                        )
                        )
                        )
                        (.symm
                        (.assoc w195 w194 w194)
                        )
                        )
                        (.mul
                        (.inv_mul w194)
                        (.refl w194)
                        )
                      )
                      (.one_mul w194)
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
                        (.refl w2)
                        (.sq
                        (.refl w0)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w186 w1)
                        )
                      )
                      (.refl w1)
                    )
                    (.symm
                      (.inv_comm w1 w192)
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
                        (.refl w2)
                        (.sq
                        (.refl w0)
                        )
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w1 w191)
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
                        (.refl w2)
                        (.sq
                        (.refl w0)
                        )
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w191 w1)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.refl w2)
                        (.sq
                        (.refl w0)
                        )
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
                        (.mul_one w208)
                        )
                        (.mul
                        (.refl w208)
                        (.symm
                        (.deep w209)
                        )
                        )
                        )
                        (.mul
                        (.refl w208)
                        (.symm
                        (.mul_self w207)
                        )
                        )
                        )
                        (.symm
                        (.assoc w208 w207 w207)
                        )
                        )
                        (.mul
                        (.inv_mul w207)
                        (.refl w207)
                        )
                        )
                        (.one_mul w207)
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
                        (.mul_one w208)
                        )
                        (.mul
                        (.refl w208)
                        (.symm
                        (.deep w209)
                        )
                        )
                        )
                        (.mul
                        (.refl w208)
                        (.symm
                        (.mul_self w207)
                        )
                        )
                        )
                        (.symm
                        (.assoc w208 w207 w207)
                        )
                        )
                        (.mul
                        (.inv_mul w207)
                        (.refl w207)
                        )
                        )
                        (.one_mul w207)
                        )
                        )
                        (.deep w212)
                        )
                        (.mul_one w207)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w208)
                        )
                        (.mul
                        (.refl w208)
                        (.symm
                        (.deep w209)
                        )
                        )
                        )
                        (.mul
                        (.refl w208)
                        (.symm
                        (.mul_self w207)
                        )
                        )
                        )
                        (.symm
                        (.assoc w208 w207 w207)
                        )
                        )
                        (.mul
                        (.inv_mul w207)
                        (.refl w207)
                        )
                      )
                      (.one_mul w207)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w369)
            (.trans
              (.swap w194 w207)
              (.trans
                (.mul
                  (.mul
                    (.refl w207)
                    (.refl w194)
                  )
                  (.deep w763)
                )
                (.mul_one w764)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w369 w207 w194)
              )
              (.mul
                (.swap w369 w207)
                (.refl w194)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w207)
                    (.refl w369)
                  )
                  (.deep w765)
                )
                (.mul_one w766)
              )
              (.refl w194)
            )
          )
          (.assoc w207 w369 w194)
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
                (.refl w186)
              )
              (.comm_mul_left w1 w1 w186)
            )
            (.symm
              (.mul_self w188)
            )
          )
          (.refl w759)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w188)
                      (.refl w759)
                    )
                    (.refl w188)
                  )
                  (.trans
                    (.assoc w188 w759 w188)
                    (.mul
                      (.refl w188)
                      (.refl w767)
                    )
                  )
                )
                (.mul
                  (.refl w188)
                  (.refl w188)
                )
              )
              (.trans
                (.assoc w188 w767 w768)
                (.mul
                  (.refl w188)
                  (.trans
                    (.assoc w759 w188 w768)
                    (.mul
                      (.refl w759)
                      (.refl w769)
                    )
                  )
                )
              )
            )
            (.refl w759)
          )
          (.trans
            (.assoc w188 w770 w759)
            (.mul
              (.refl w188)
              (.trans
                (.assoc w759 w769 w759)
                (.mul
                  (.refl w759)
                  (.trans
                    (.assoc w188 w768 w759)
                    (.mul
                      (.refl w188)
                      (.trans
                        (.assoc w188 w188 w759)
                        (.mul
                        (.refl w188)
                        (.refl w771)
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
                        (.refl w775)
                        (.mul
                        (.refl w188)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w759 w188 w772)
                        )
                        (.mul
                        (.swap w759 w188)
                        (.refl w772)
                        )
                        )
                        (.assoc w771 w776 w772)
                        )
                        (.assoc w188 w759 w777)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w188 w188 w778)
                        )
                        (.mul
                        (.mul_self w188)
                        (.refl w778)
                        )
                        )
                        )
                        (.mul
                        (.refl w758)
                        (.mul
                        (.refl w759)
                        (.mul
                        (.refl w776)
                        (.mul
                        (.refl w188)
                        (.trans
                        (.swap w188 w759)
                        (.assoc w759 w188 w779)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w758)
                        (.mul
                        (.refl w759)
                        (.mul
                        (.refl w776)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w188 w759 w780)
                        )
                        (.mul
                        (.swap w188 w759)
                        (.refl w780)
                        )
                        )
                        (.assoc w767 w779 w780)
                        )
                        (.assoc w759 w188 w781)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w758)
                        (.mul
                        (.refl w759)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w776 w759 w782)
                        )
                        (.mul
                        (.swap w776 w759)
                        (.refl w782)
                        )
                        )
                        (.assoc w783 w784 w782)
                        )
                        (.assoc w759 w776 w785)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w758)
                        (.trans
                        (.symm
                        (.assoc w759 w759 w786)
                        )
                        (.mul
                        (.mul_self w759)
                        (.refl w786)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w758)
                        (.mul
                        (.refl w787)
                        (.mul
                        (.refl w776)
                        (.mul
                        (.refl w784)
                        (.mul
                        (.refl w188)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w779 w188 w779)
                        )
                        (.mul
                        (.swap w779 w188)
                        (.refl w779)
                        )
                        )
                        (.assoc w780 w788 w779)
                        )
                        (.assoc w188 w779 w789)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w758)
                      (.mul
                        (.refl w787)
                        (.mul
                        (.refl w776)
                        (.mul
                        (.refl w784)
                        (.trans
                        (.symm
                        (.assoc w188 w188 w790)
                        )
                        (.mul
                        (.mul_self w188)
                        (.refl w790)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w758)
                    (.mul
                      (.refl w787)
                      (.mul
                        (.refl w776)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w784 w758 w790)
                        )
                        (.mul
                        (.swap w784 w758)
                        (.refl w790)
                        )
                        )
                        (.assoc w791 w792 w790)
                        )
                        (.assoc w758 w784 w793)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w758)
                  (.mul
                    (.refl w787)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w776 w758 w794)
                        )
                        (.mul
                        (.swap w776 w758)
                        (.refl w794)
                        )
                        )
                        (.assoc w795 w796 w794)
                      )
                      (.assoc w758 w776 w797)
                    )
                  )
                )
              )
              (.mul
                (.refl w758)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w787 w758 w798)
                      )
                      (.mul
                        (.swap w787 w758)
                        (.refl w798)
                      )
                    )
                    (.assoc w799 w800 w798)
                  )
                  (.assoc w758 w787 w801)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w758 w758 w802)
              )
              (.mul
                (.mul_self w758)
                (.refl w802)
              )
            )
          )
          (.mul
            (.refl w803)
            (.mul
              (.refl w787)
              (.mul
                (.refl w800)
                (.mul
                  (.refl w776)
                  (.mul
                    (.refl w796)
                    (.mul
                      (.refl w784)
                      (.mul
                        (.refl w792)
                        (.mul
                        (.refl w779)
                        (.trans
                        (.swap w788 w779)
                        (.assoc w779 w788 w804)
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
          (.refl w803)
          (.mul
            (.refl w787)
            (.mul
              (.refl w800)
              (.mul
                (.refl w776)
                (.mul
                  (.refl w796)
                  (.mul
                    (.refl w784)
                    (.mul
                      (.refl w792)
                      (.trans
                        (.symm
                        (.assoc w779 w779 w805)
                        )
                        (.mul
                        (.mul_self w779)
                        (.refl w805)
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
    (.deep w814)
  )
)

private def rowFactors15 : List CWord :=
  [ w207, w369, w194 ]

private theorem rowTrace15_checked : rowTrace15.check = true := by decide

private theorem rowTrace15_sound :
    eval dmModel.val rowTrace15.lhs = eval dmModel.val rowTrace15.rhs :=
  Deriv.sound dmModel rowTrace15 rowTrace15_checked

private theorem rowTrace15_lhs :
    rowTrace15.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors15 := by decide

private theorem rowTrace15_rhs : rowTrace15.rhs = (.one : CWord) := by decide

private theorem rowTrace15_kill : evalList dmModel rowFactors15 = 1 := by
  calc
    evalList dmModel rowFactors15 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors15) :=
      (eval_rightProduct dmModel rowFactors15).symm
    _ = eval dmModel.val rowTrace15.lhs := by rw [rowTrace15_lhs]
    _ = eval dmModel.val rowTrace15.rhs := rowTrace15_sound
    _ = 1 := by rw [rowTrace15_rhs]; rfl

/- Row 16: source relation 2968, shape `restrict`. -/
def rowTrace16 : Deriv :=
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
                  (.refl w83)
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
                    (.refl w83)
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
                  (.refl w83)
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
              (.refl w815)
              (.refl w817)
            )
            (.refl w818)
          )
          (.trans
            (.assoc w815 w817 w818)
            (.mul
              (.refl w815)
              (.refl w819)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w815)
              (.mul
                (.refl w817)
                (.refl w818)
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
                        (.refl w83)
                        (.refl w2)
                      )
                      (.refl w2)
                    )
                  )
                  (.symm
                    (.inv_comm w359 w37)
                  )
                )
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
                        (.refl w83)
                        (.refl w2)
                        )
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w359 w1)
                        )
                      )
                    )
                    (.symm
                      (.inv_sq w820)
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
                        (.mul_one w822)
                        )
                        (.mul
                        (.refl w822)
                        (.symm
                        (.deep w823)
                        )
                        )
                        )
                        (.mul
                        (.refl w822)
                        (.symm
                        (.mul_self w821)
                        )
                        )
                        )
                        (.symm
                        (.assoc w822 w821 w821)
                        )
                        )
                        (.mul
                        (.inv_mul w821)
                        (.refl w821)
                        )
                      )
                      (.one_mul w821)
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
                        (.refl w83)
                        (.refl w2)
                        )
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w359 w1)
                        )
                      )
                      (.refl w1)
                    )
                    (.symm
                      (.inv_comm w1 w824)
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
                        (.refl w83)
                        (.refl w2)
                        )
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w1 w820)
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
                        (.refl w83)
                        (.refl w2)
                        )
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w820 w1)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.comm
                        (.comm
                        (.refl w83)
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
                        (.mul_one w826)
                        )
                        (.mul
                        (.refl w826)
                        (.symm
                        (.deep w827)
                        )
                        )
                        )
                        (.mul
                        (.refl w826)
                        (.symm
                        (.mul_self w825)
                        )
                        )
                        )
                        (.symm
                        (.assoc w826 w825 w825)
                        )
                        )
                        (.mul
                        (.inv_mul w825)
                        (.refl w825)
                        )
                        )
                        (.one_mul w825)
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
                        (.mul_one w826)
                        )
                        (.mul
                        (.refl w826)
                        (.symm
                        (.deep w827)
                        )
                        )
                        )
                        (.mul
                        (.refl w826)
                        (.symm
                        (.mul_self w825)
                        )
                        )
                        )
                        (.symm
                        (.assoc w826 w825 w825)
                        )
                        )
                        (.mul
                        (.inv_mul w825)
                        (.refl w825)
                        )
                        )
                        (.one_mul w825)
                        )
                        )
                        (.deep w830)
                        )
                        (.mul_one w825)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w826)
                        )
                        (.mul
                        (.refl w826)
                        (.symm
                        (.deep w827)
                        )
                        )
                        )
                        (.mul
                        (.refl w826)
                        (.symm
                        (.mul_self w825)
                        )
                        )
                        )
                        (.symm
                        (.assoc w826 w825 w825)
                        )
                        )
                        (.mul
                        (.inv_mul w825)
                        (.refl w825)
                        )
                      )
                      (.one_mul w825)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w360)
            (.trans
              (.swap w821 w825)
              (.trans
                (.mul
                  (.mul
                    (.refl w825)
                    (.refl w821)
                  )
                  (.deep w831)
                )
                (.mul_one w832)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w360 w825 w821)
              )
              (.mul
                (.swap w360 w825)
                (.refl w821)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w825)
                    (.refl w360)
                  )
                  (.deep w833)
                )
                (.mul_one w834)
              )
              (.refl w821)
            )
          )
          (.assoc w825 w360 w821)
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
                (.refl w359)
              )
              (.comm_mul_left w1 w1 w359)
            )
            (.symm
              (.mul_self w816)
            )
          )
          (.refl w818)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w816)
                      (.refl w818)
                    )
                    (.refl w816)
                  )
                  (.trans
                    (.assoc w816 w818 w816)
                    (.mul
                      (.refl w816)
                      (.refl w835)
                    )
                  )
                )
                (.mul
                  (.refl w816)
                  (.refl w816)
                )
              )
              (.trans
                (.assoc w816 w835 w836)
                (.mul
                  (.refl w816)
                  (.trans
                    (.assoc w818 w816 w836)
                    (.mul
                      (.refl w818)
                      (.refl w837)
                    )
                  )
                )
              )
            )
            (.refl w818)
          )
          (.trans
            (.assoc w816 w838 w818)
            (.mul
              (.refl w816)
              (.trans
                (.assoc w818 w837 w818)
                (.mul
                  (.refl w818)
                  (.trans
                    (.assoc w816 w836 w818)
                    (.mul
                      (.refl w816)
                      (.trans
                        (.assoc w816 w816 w818)
                        (.mul
                        (.refl w816)
                        (.refl w839)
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
                        (.refl w843)
                        (.mul
                        (.refl w816)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w818 w816 w840)
                        )
                        (.mul
                        (.swap w818 w816)
                        (.refl w840)
                        )
                        )
                        (.assoc w839 w844 w840)
                        )
                        (.assoc w816 w818 w845)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w816 w816 w846)
                        )
                        (.mul
                        (.mul_self w816)
                        (.refl w846)
                        )
                        )
                        )
                        (.mul
                        (.refl w817)
                        (.mul
                        (.refl w818)
                        (.mul
                        (.refl w844)
                        (.mul
                        (.refl w816)
                        (.trans
                        (.swap w816 w818)
                        (.assoc w818 w816 w847)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w817)
                        (.mul
                        (.refl w818)
                        (.mul
                        (.refl w844)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w816 w818 w848)
                        )
                        (.mul
                        (.swap w816 w818)
                        (.refl w848)
                        )
                        )
                        (.assoc w835 w847 w848)
                        )
                        (.assoc w818 w816 w849)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w817)
                        (.mul
                        (.refl w818)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w844 w818 w850)
                        )
                        (.mul
                        (.swap w844 w818)
                        (.refl w850)
                        )
                        )
                        (.assoc w851 w852 w850)
                        )
                        (.assoc w818 w844 w853)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w817)
                        (.trans
                        (.symm
                        (.assoc w818 w818 w854)
                        )
                        (.mul
                        (.mul_self w818)
                        (.refl w854)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w817)
                        (.mul
                        (.refl w855)
                        (.mul
                        (.refl w844)
                        (.mul
                        (.refl w852)
                        (.mul
                        (.refl w816)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w847 w816 w847)
                        )
                        (.mul
                        (.swap w847 w816)
                        (.refl w847)
                        )
                        )
                        (.assoc w848 w856 w847)
                        )
                        (.assoc w816 w847 w857)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w817)
                      (.mul
                        (.refl w855)
                        (.mul
                        (.refl w844)
                        (.mul
                        (.refl w852)
                        (.trans
                        (.symm
                        (.assoc w816 w816 w858)
                        )
                        (.mul
                        (.mul_self w816)
                        (.refl w858)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w817)
                    (.mul
                      (.refl w855)
                      (.mul
                        (.refl w844)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w852 w817 w858)
                        )
                        (.mul
                        (.swap w852 w817)
                        (.refl w858)
                        )
                        )
                        (.assoc w859 w860 w858)
                        )
                        (.assoc w817 w852 w861)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w817)
                  (.mul
                    (.refl w855)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w844 w817 w862)
                        )
                        (.mul
                        (.swap w844 w817)
                        (.refl w862)
                        )
                        )
                        (.assoc w863 w864 w862)
                      )
                      (.assoc w817 w844 w865)
                    )
                  )
                )
              )
              (.mul
                (.refl w817)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w855 w817 w866)
                      )
                      (.mul
                        (.swap w855 w817)
                        (.refl w866)
                      )
                    )
                    (.assoc w867 w868 w866)
                  )
                  (.assoc w817 w855 w869)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w817 w817 w870)
              )
              (.mul
                (.mul_self w817)
                (.refl w870)
              )
            )
          )
          (.mul
            (.refl w871)
            (.mul
              (.refl w855)
              (.mul
                (.refl w868)
                (.mul
                  (.refl w844)
                  (.mul
                    (.refl w864)
                    (.mul
                      (.refl w852)
                      (.mul
                        (.refl w860)
                        (.mul
                        (.refl w847)
                        (.trans
                        (.swap w856 w847)
                        (.assoc w847 w856 w872)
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
          (.refl w871)
          (.mul
            (.refl w855)
            (.mul
              (.refl w868)
              (.mul
                (.refl w844)
                (.mul
                  (.refl w864)
                  (.mul
                    (.refl w852)
                    (.mul
                      (.refl w860)
                      (.trans
                        (.symm
                        (.assoc w847 w847 w873)
                        )
                        (.mul
                        (.mul_self w847)
                        (.refl w873)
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
    (.deep w882)
  )
)

private def rowFactors16 : List CWord :=
  [ w825, w360, w821 ]

private theorem rowTrace16_checked : rowTrace16.check = true := by decide

private theorem rowTrace16_sound :
    eval dmModel.val rowTrace16.lhs = eval dmModel.val rowTrace16.rhs :=
  Deriv.sound dmModel rowTrace16 rowTrace16_checked

private theorem rowTrace16_lhs :
    rowTrace16.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors16 := by decide

private theorem rowTrace16_rhs : rowTrace16.rhs = (.one : CWord) := by decide

private theorem rowTrace16_kill : evalList dmModel rowFactors16 = 1 := by
  calc
    evalList dmModel rowFactors16 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors16) :=
      (eval_rightProduct dmModel rowFactors16).symm
    _ = eval dmModel.val rowTrace16.lhs := by rw [rowTrace16_lhs]
    _ = eval dmModel.val rowTrace16.rhs := rowTrace16_sound
    _ = 1 := by rw [rowTrace16_rhs]; rfl

/- Row 17: source relation 3043, shape `restrict`. -/
def rowTrace17 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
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
            (.sq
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
            (.refl w0)
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w883)
              (.refl w884)
            )
            (.refl w885)
          )
          (.trans
            (.assoc w883 w884 w885)
            (.mul
              (.refl w883)
              (.refl w886)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w883)
              (.mul
                (.refl w884)
                (.refl w885)
              )
            )
            (.mul
              (.trans
                (.trans
                  (.comm
                    (.sq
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
                  (.symm
                    (.inv_comm w46 w170)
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
                        (.mul_one w888)
                        )
                        (.mul
                        (.refl w888)
                        (.symm
                        (.deep w889)
                        )
                        )
                        )
                        (.mul
                        (.refl w888)
                        (.symm
                        (.mul_self w887)
                        )
                        )
                        )
                        (.symm
                        (.assoc w888 w887 w887)
                        )
                      )
                      (.mul
                        (.inv_mul w887)
                        (.refl w887)
                      )
                    )
                    (.one_mul w887)
                  )
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.sq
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
                    )
                    (.symm
                      (.inv_sq w301)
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
                        (.mul_one w891)
                        )
                        (.mul
                        (.refl w891)
                        (.symm
                        (.deep w892)
                        )
                        )
                        )
                        (.mul
                        (.refl w891)
                        (.symm
                        (.mul_self w890)
                        )
                        )
                        )
                        (.symm
                        (.assoc w891 w890 w890)
                        )
                        )
                        (.mul
                        (.inv_mul w890)
                        (.refl w890)
                        )
                      )
                      (.one_mul w890)
                    )
                  )
                )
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
                      (.refl w0)
                    )
                    (.symm
                      (.inv_comm w0 w302)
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
                        (.comm_inv_right w0 w301)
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
                        (.inv_comm w301 w0)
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
                        (.refl w0)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w894)
                        )
                        (.mul
                        (.refl w894)
                        (.symm
                        (.deep w895)
                        )
                        )
                        )
                        (.mul
                        (.refl w894)
                        (.symm
                        (.mul_self w893)
                        )
                        )
                        )
                        (.symm
                        (.assoc w894 w893 w893)
                        )
                        )
                        (.mul
                        (.inv_mul w893)
                        (.refl w893)
                        )
                        )
                        (.one_mul w893)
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
                        (.mul_one w894)
                        )
                        (.mul
                        (.refl w894)
                        (.symm
                        (.deep w895)
                        )
                        )
                        )
                        (.mul
                        (.refl w894)
                        (.symm
                        (.mul_self w893)
                        )
                        )
                        )
                        (.symm
                        (.assoc w894 w893 w893)
                        )
                        )
                        (.mul
                        (.inv_mul w893)
                        (.refl w893)
                        )
                        )
                        (.one_mul w893)
                        )
                        )
                        (.deep w898)
                        )
                        (.mul_one w893)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w894)
                        )
                        (.mul
                        (.refl w894)
                        (.symm
                        (.deep w895)
                        )
                        )
                        )
                        (.mul
                        (.refl w894)
                        (.symm
                        (.mul_self w893)
                        )
                        )
                        )
                        (.symm
                        (.assoc w894 w893 w893)
                        )
                        )
                        (.mul
                        (.inv_mul w893)
                        (.refl w893)
                        )
                      )
                      (.one_mul w893)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w887)
            (.trans
              (.swap w890 w893)
              (.trans
                (.mul
                  (.mul
                    (.refl w893)
                    (.refl w890)
                  )
                  (.deep w899)
                )
                (.mul_one w900)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w887 w893 w890)
              )
              (.mul
                (.swap w887 w893)
                (.refl w890)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w893)
                    (.refl w887)
                  )
                  (.deep w901)
                )
                (.mul_one w902)
              )
              (.refl w890)
            )
          )
          (.assoc w893 w887 w890)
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
                  (.mul_self w0)
                )
                (.refl w46)
              )
              (.comm_mul_left w0 w0 w46)
            )
            (.symm
              (.mul_self w292)
            )
          )
          (.refl w885)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w292)
                      (.refl w885)
                    )
                    (.refl w292)
                  )
                  (.trans
                    (.assoc w292 w885 w292)
                    (.mul
                      (.refl w292)
                      (.refl w903)
                    )
                  )
                )
                (.mul
                  (.refl w292)
                  (.refl w292)
                )
              )
              (.trans
                (.assoc w292 w903 w904)
                (.mul
                  (.refl w292)
                  (.trans
                    (.assoc w885 w292 w904)
                    (.mul
                      (.refl w885)
                      (.refl w905)
                    )
                  )
                )
              )
            )
            (.refl w885)
          )
          (.trans
            (.assoc w292 w906 w885)
            (.mul
              (.refl w292)
              (.trans
                (.assoc w885 w905 w885)
                (.mul
                  (.refl w885)
                  (.trans
                    (.assoc w292 w904 w885)
                    (.mul
                      (.refl w292)
                      (.trans
                        (.assoc w292 w292 w885)
                        (.mul
                        (.refl w292)
                        (.refl w907)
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
                        (.refl w911)
                        (.mul
                        (.refl w292)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w885 w292 w908)
                        )
                        (.mul
                        (.swap w885 w292)
                        (.refl w908)
                        )
                        )
                        (.assoc w907 w912 w908)
                        )
                        (.assoc w292 w885 w913)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w292 w292 w914)
                        )
                        (.mul
                        (.mul_self w292)
                        (.refl w914)
                        )
                        )
                        )
                        (.mul
                        (.refl w884)
                        (.mul
                        (.refl w885)
                        (.mul
                        (.refl w912)
                        (.mul
                        (.refl w292)
                        (.trans
                        (.swap w292 w885)
                        (.assoc w885 w292 w915)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w884)
                        (.mul
                        (.refl w885)
                        (.mul
                        (.refl w912)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w292 w885 w916)
                        )
                        (.mul
                        (.swap w292 w885)
                        (.refl w916)
                        )
                        )
                        (.assoc w903 w915 w916)
                        )
                        (.assoc w885 w292 w917)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w884)
                        (.mul
                        (.refl w885)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w912 w885 w918)
                        )
                        (.mul
                        (.swap w912 w885)
                        (.refl w918)
                        )
                        )
                        (.assoc w919 w920 w918)
                        )
                        (.assoc w885 w912 w921)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w884)
                        (.trans
                        (.symm
                        (.assoc w885 w885 w922)
                        )
                        (.mul
                        (.mul_self w885)
                        (.refl w922)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w884)
                        (.mul
                        (.refl w923)
                        (.mul
                        (.refl w912)
                        (.mul
                        (.refl w920)
                        (.mul
                        (.refl w292)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w915 w292 w915)
                        )
                        (.mul
                        (.swap w915 w292)
                        (.refl w915)
                        )
                        )
                        (.assoc w916 w924 w915)
                        )
                        (.assoc w292 w915 w925)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w884)
                      (.mul
                        (.refl w923)
                        (.mul
                        (.refl w912)
                        (.mul
                        (.refl w920)
                        (.trans
                        (.symm
                        (.assoc w292 w292 w926)
                        )
                        (.mul
                        (.mul_self w292)
                        (.refl w926)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w884)
                    (.mul
                      (.refl w923)
                      (.mul
                        (.refl w912)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w920 w884 w926)
                        )
                        (.mul
                        (.swap w920 w884)
                        (.refl w926)
                        )
                        )
                        (.assoc w927 w928 w926)
                        )
                        (.assoc w884 w920 w929)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w884)
                  (.mul
                    (.refl w923)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w912 w884 w930)
                        )
                        (.mul
                        (.swap w912 w884)
                        (.refl w930)
                        )
                        )
                        (.assoc w931 w932 w930)
                      )
                      (.assoc w884 w912 w933)
                    )
                  )
                )
              )
              (.mul
                (.refl w884)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w923 w884 w934)
                      )
                      (.mul
                        (.swap w923 w884)
                        (.refl w934)
                      )
                    )
                    (.assoc w935 w936 w934)
                  )
                  (.assoc w884 w923 w937)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w884 w884 w938)
              )
              (.mul
                (.mul_self w884)
                (.refl w938)
              )
            )
          )
          (.mul
            (.refl w939)
            (.mul
              (.refl w923)
              (.mul
                (.refl w936)
                (.mul
                  (.refl w912)
                  (.mul
                    (.refl w932)
                    (.mul
                      (.refl w920)
                      (.mul
                        (.refl w928)
                        (.mul
                        (.refl w915)
                        (.trans
                        (.swap w924 w915)
                        (.assoc w915 w924 w940)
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
          (.refl w939)
          (.mul
            (.refl w923)
            (.mul
              (.refl w936)
              (.mul
                (.refl w912)
                (.mul
                  (.refl w932)
                  (.mul
                    (.refl w920)
                    (.mul
                      (.refl w928)
                      (.trans
                        (.symm
                        (.assoc w915 w915 w941)
                        )
                        (.mul
                        (.mul_self w915)
                        (.refl w941)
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
    (.deep w950)
  )
)

private def rowFactors17 : List CWord :=
  [ w893, w887, w890 ]

private theorem rowTrace17_checked : rowTrace17.check = true := by decide

private theorem rowTrace17_sound :
    eval dmModel.val rowTrace17.lhs = eval dmModel.val rowTrace17.rhs :=
  Deriv.sound dmModel rowTrace17 rowTrace17_checked

private theorem rowTrace17_lhs :
    rowTrace17.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors17 := by decide

private theorem rowTrace17_rhs : rowTrace17.rhs = (.one : CWord) := by decide

private theorem rowTrace17_kill : evalList dmModel rowFactors17 = 1 := by
  calc
    evalList dmModel rowFactors17 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors17) :=
      (eval_rightProduct dmModel rowFactors17).symm
    _ = eval dmModel.val rowTrace17.lhs := by rw [rowTrace17_lhs]
    _ = eval dmModel.val rowTrace17.rhs := rowTrace17_sound
    _ = 1 := by rw [rowTrace17_rhs]; rfl

/- Row 18: source relation 3152, shape `restrict`. -/
def rowTrace18 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.sq
                  (.refl w1)
                )
              )
              (.sq
                (.refl w83)
              )
            )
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
          (.deep w952)
        )
        (.mul_one w955)
      )
      (.trans
        (.mul
          (.refl w953)
          (.refl w954)
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.sq
                  (.sq
                    (.refl w1)
                  )
                )
                (.sq
                  (.refl w83)
                )
              )
              (.symm
                (.inv_comm w328 w38)
              )
            )
            (.trans
              (.inv
                (.comm
                  (.sq
                    (.refl w83)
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
                        (.mul_one w957)
                        )
                        (.mul
                        (.refl w957)
                        (.symm
                        (.deep w958)
                        )
                        )
                      )
                      (.mul
                        (.refl w957)
                        (.symm
                        (.mul_self w956)
                        )
                      )
                    )
                    (.symm
                      (.assoc w957 w956 w956)
                    )
                  )
                  (.mul
                    (.inv_mul w956)
                    (.refl w956)
                  )
                )
                (.one_mul w956)
              )
            )
          )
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
                  (.mul_self w37)
                )
                (.refl w328)
              )
              (.comm_mul_left w37 w37 w328)
            )
            (.symm
              (.mul_self w951)
            )
          )
          (.refl w952)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w951)
                      (.refl w952)
                    )
                    (.refl w951)
                  )
                  (.trans
                    (.assoc w951 w952 w951)
                    (.mul
                      (.refl w951)
                      (.refl w959)
                    )
                  )
                )
                (.mul
                  (.refl w951)
                  (.refl w951)
                )
              )
              (.trans
                (.assoc w951 w959 w960)
                (.mul
                  (.refl w951)
                  (.trans
                    (.assoc w952 w951 w960)
                    (.mul
                      (.refl w952)
                      (.refl w961)
                    )
                  )
                )
              )
            )
            (.refl w952)
          )
          (.trans
            (.assoc w951 w962 w952)
            (.mul
              (.refl w951)
              (.trans
                (.assoc w952 w961 w952)
                (.mul
                  (.refl w952)
                  (.trans
                    (.assoc w951 w960 w952)
                    (.mul
                      (.refl w951)
                      (.trans
                        (.assoc w951 w951 w952)
                        (.mul
                        (.refl w951)
                        (.refl w963)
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
                        (.refl w967)
                        (.mul
                        (.refl w951)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w952 w951 w964)
                        )
                        (.mul
                        (.swap w952 w951)
                        (.refl w964)
                        )
                        )
                        (.assoc w963 w968 w964)
                        )
                        (.assoc w951 w952 w969)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w951 w951 w970)
                        )
                        (.mul
                        (.mul_self w951)
                        (.refl w970)
                        )
                        )
                        )
                        (.mul
                        (.refl w954)
                        (.mul
                        (.refl w952)
                        (.mul
                        (.refl w968)
                        (.mul
                        (.refl w951)
                        (.trans
                        (.swap w951 w952)
                        (.assoc w952 w951 w971)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w954)
                        (.mul
                        (.refl w952)
                        (.mul
                        (.refl w968)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w951 w952 w972)
                        )
                        (.mul
                        (.swap w951 w952)
                        (.refl w972)
                        )
                        )
                        (.assoc w959 w971 w972)
                        )
                        (.assoc w952 w951 w973)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w954)
                        (.mul
                        (.refl w952)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w968 w952 w974)
                        )
                        (.mul
                        (.swap w968 w952)
                        (.refl w974)
                        )
                        )
                        (.assoc w975 w976 w974)
                        )
                        (.assoc w952 w968 w977)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w954)
                        (.trans
                        (.symm
                        (.assoc w952 w952 w978)
                        )
                        (.mul
                        (.mul_self w952)
                        (.refl w978)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w954)
                        (.mul
                        (.refl w979)
                        (.mul
                        (.refl w968)
                        (.mul
                        (.refl w976)
                        (.mul
                        (.refl w951)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w971 w951 w971)
                        )
                        (.mul
                        (.swap w971 w951)
                        (.refl w971)
                        )
                        )
                        (.assoc w972 w980 w971)
                        )
                        (.assoc w951 w971 w981)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w954)
                      (.mul
                        (.refl w979)
                        (.mul
                        (.refl w968)
                        (.mul
                        (.refl w976)
                        (.trans
                        (.symm
                        (.assoc w951 w951 w982)
                        )
                        (.mul
                        (.mul_self w951)
                        (.refl w982)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w954)
                    (.mul
                      (.refl w979)
                      (.mul
                        (.refl w968)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w976 w954 w982)
                        )
                        (.mul
                        (.swap w976 w954)
                        (.refl w982)
                        )
                        )
                        (.assoc w983 w984 w982)
                        )
                        (.assoc w954 w976 w985)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w954)
                  (.mul
                    (.refl w979)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w968 w954 w986)
                        )
                        (.mul
                        (.swap w968 w954)
                        (.refl w986)
                        )
                        )
                        (.assoc w987 w988 w986)
                      )
                      (.assoc w954 w968 w989)
                    )
                  )
                )
              )
              (.mul
                (.refl w954)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w979 w954 w990)
                      )
                      (.mul
                        (.swap w979 w954)
                        (.refl w990)
                      )
                    )
                    (.assoc w991 w992 w990)
                  )
                  (.assoc w954 w979 w993)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w954 w954 w994)
              )
              (.mul
                (.mul_self w954)
                (.refl w994)
              )
            )
          )
          (.mul
            (.refl w995)
            (.mul
              (.refl w979)
              (.mul
                (.refl w992)
                (.mul
                  (.refl w968)
                  (.mul
                    (.refl w988)
                    (.mul
                      (.refl w976)
                      (.mul
                        (.refl w984)
                        (.mul
                        (.refl w971)
                        (.trans
                        (.swap w980 w971)
                        (.assoc w971 w980 w996)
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
          (.refl w995)
          (.mul
            (.refl w979)
            (.mul
              (.refl w992)
              (.mul
                (.refl w968)
                (.mul
                  (.refl w988)
                  (.mul
                    (.refl w976)
                    (.mul
                      (.refl w984)
                      (.trans
                        (.symm
                        (.assoc w971 w971 w997)
                        )
                        (.mul
                        (.mul_self w971)
                        (.refl w997)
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
    (.deep w1006)
  )
)

private def rowFactors18 : List CWord :=
  [ w956, w954 ]

private theorem rowTrace18_checked : rowTrace18.check = true := by decide

private theorem rowTrace18_sound :
    eval dmModel.val rowTrace18.lhs = eval dmModel.val rowTrace18.rhs :=
  Deriv.sound dmModel rowTrace18 rowTrace18_checked

private theorem rowTrace18_lhs :
    rowTrace18.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors18 := by decide

private theorem rowTrace18_rhs : rowTrace18.rhs = (.one : CWord) := by decide

private theorem rowTrace18_kill : evalList dmModel rowFactors18 = 1 := by
  calc
    evalList dmModel rowFactors18 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors18) :=
      (eval_rightProduct dmModel rowFactors18).symm
    _ = eval dmModel.val rowTrace18.lhs := by rw [rowTrace18_lhs]
    _ = eval dmModel.val rowTrace18.rhs := rowTrace18_sound
    _ = 1 := by rw [rowTrace18_rhs]; rfl

/- Row 19: source relation 3154, shape `restrict`. -/
def rowTrace19 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.sq
                  (.refl w1)
                )
              )
              (.comm
                (.refl w83)
                (.refl w2)
              )
            )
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
          )
          (.deep w1008)
        )
        (.mul_one w1011)
      )
      (.trans
        (.mul
          (.refl w1009)
          (.refl w1010)
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.sq
                  (.sq
                    (.refl w1)
                  )
                )
                (.comm
                  (.refl w83)
                  (.refl w2)
                )
              )
              (.symm
                (.inv_comm w90 w38)
              )
            )
            (.trans
              (.inv
                (.comm
                  (.comm
                    (.refl w83)
                    (.refl w2)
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
                        (.mul_one w1013)
                        )
                        (.mul
                        (.refl w1013)
                        (.symm
                        (.deep w1014)
                        )
                        )
                      )
                      (.mul
                        (.refl w1013)
                        (.symm
                        (.mul_self w1012)
                        )
                      )
                    )
                    (.symm
                      (.assoc w1013 w1012 w1012)
                    )
                  )
                  (.mul
                    (.inv_mul w1012)
                    (.refl w1012)
                  )
                )
                (.one_mul w1012)
              )
            )
          )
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
                  (.mul_self w37)
                )
                (.refl w90)
              )
              (.comm_mul_left w37 w37 w90)
            )
            (.symm
              (.mul_self w1007)
            )
          )
          (.refl w1008)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w1007)
                      (.refl w1008)
                    )
                    (.refl w1007)
                  )
                  (.trans
                    (.assoc w1007 w1008 w1007)
                    (.mul
                      (.refl w1007)
                      (.refl w1018)
                    )
                  )
                )
                (.mul
                  (.refl w1007)
                  (.refl w1007)
                )
              )
              (.trans
                (.assoc w1007 w1018 w1019)
                (.mul
                  (.refl w1007)
                  (.trans
                    (.assoc w1008 w1007 w1019)
                    (.mul
                      (.refl w1008)
                      (.refl w1020)
                    )
                  )
                )
              )
            )
            (.refl w1008)
          )
          (.trans
            (.assoc w1007 w1021 w1008)
            (.mul
              (.refl w1007)
              (.trans
                (.assoc w1008 w1020 w1008)
                (.mul
                  (.refl w1008)
                  (.trans
                    (.assoc w1007 w1019 w1008)
                    (.mul
                      (.refl w1007)
                      (.trans
                        (.assoc w1007 w1007 w1008)
                        (.mul
                        (.refl w1007)
                        (.refl w1022)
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
                        (.refl w1026)
                        (.mul
                        (.refl w1007)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1008 w1007 w1023)
                        )
                        (.mul
                        (.swap w1008 w1007)
                        (.refl w1023)
                        )
                        )
                        (.assoc w1022 w1027 w1023)
                        )
                        (.assoc w1007 w1008 w1028)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w1007 w1007 w1029)
                        )
                        (.mul
                        (.mul_self w1007)
                        (.refl w1029)
                        )
                        )
                        )
                        (.mul
                        (.refl w1010)
                        (.mul
                        (.refl w1008)
                        (.mul
                        (.refl w1027)
                        (.mul
                        (.refl w1007)
                        (.trans
                        (.swap w1007 w1008)
                        (.assoc w1008 w1007 w1030)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1010)
                        (.mul
                        (.refl w1008)
                        (.mul
                        (.refl w1027)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1007 w1008 w1031)
                        )
                        (.mul
                        (.swap w1007 w1008)
                        (.refl w1031)
                        )
                        )
                        (.assoc w1018 w1030 w1031)
                        )
                        (.assoc w1008 w1007 w1032)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1010)
                        (.mul
                        (.refl w1008)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1027 w1008 w1033)
                        )
                        (.mul
                        (.swap w1027 w1008)
                        (.refl w1033)
                        )
                        )
                        (.assoc w1034 w1035 w1033)
                        )
                        (.assoc w1008 w1027 w1036)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1010)
                        (.trans
                        (.symm
                        (.assoc w1008 w1008 w1037)
                        )
                        (.mul
                        (.mul_self w1008)
                        (.refl w1037)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1010)
                        (.mul
                        (.refl w1038)
                        (.mul
                        (.refl w1027)
                        (.mul
                        (.refl w1035)
                        (.mul
                        (.refl w1007)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1030 w1007 w1030)
                        )
                        (.mul
                        (.swap w1030 w1007)
                        (.refl w1030)
                        )
                        )
                        (.assoc w1031 w1039 w1030)
                        )
                        (.assoc w1007 w1030 w1040)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1010)
                      (.mul
                        (.refl w1038)
                        (.mul
                        (.refl w1027)
                        (.mul
                        (.refl w1035)
                        (.trans
                        (.symm
                        (.assoc w1007 w1007 w1041)
                        )
                        (.mul
                        (.mul_self w1007)
                        (.refl w1041)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1010)
                    (.mul
                      (.refl w1038)
                      (.mul
                        (.refl w1027)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1035 w1010 w1041)
                        )
                        (.mul
                        (.swap w1035 w1010)
                        (.refl w1041)
                        )
                        )
                        (.assoc w1042 w1043 w1041)
                        )
                        (.assoc w1010 w1035 w1044)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1010)
                  (.mul
                    (.refl w1038)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1027 w1010 w1045)
                        )
                        (.mul
                        (.swap w1027 w1010)
                        (.refl w1045)
                        )
                        )
                        (.assoc w1046 w1047 w1045)
                      )
                      (.assoc w1010 w1027 w1048)
                    )
                  )
                )
              )
              (.mul
                (.refl w1010)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1038 w1010 w1049)
                      )
                      (.mul
                        (.swap w1038 w1010)
                        (.refl w1049)
                      )
                    )
                    (.assoc w1050 w1051 w1049)
                  )
                  (.assoc w1010 w1038 w1052)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1010 w1010 w1053)
              )
              (.mul
                (.mul_self w1010)
                (.refl w1053)
              )
            )
          )
          (.mul
            (.refl w1054)
            (.mul
              (.refl w1038)
              (.mul
                (.refl w1051)
                (.mul
                  (.refl w1027)
                  (.mul
                    (.refl w1047)
                    (.mul
                      (.refl w1035)
                      (.mul
                        (.refl w1043)
                        (.mul
                        (.refl w1030)
                        (.trans
                        (.swap w1039 w1030)
                        (.assoc w1030 w1039 w1055)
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
          (.refl w1054)
          (.mul
            (.refl w1038)
            (.mul
              (.refl w1051)
              (.mul
                (.refl w1027)
                (.mul
                  (.refl w1047)
                  (.mul
                    (.refl w1035)
                    (.mul
                      (.refl w1043)
                      (.trans
                        (.symm
                        (.assoc w1030 w1030 w1056)
                        )
                        (.mul
                        (.mul_self w1030)
                        (.refl w1056)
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
    (.deep w1065)
  )
)

private def rowFactors19 : List CWord :=
  [ w1012, w1015 ]

private theorem rowTrace19_checked : rowTrace19.check = true := by decide

private theorem rowTrace19_sound :
    eval dmModel.val rowTrace19.lhs = eval dmModel.val rowTrace19.rhs :=
  Deriv.sound dmModel rowTrace19 rowTrace19_checked

private theorem rowTrace19_lhs :
    rowTrace19.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors19 := by decide

private theorem rowTrace19_rhs : rowTrace19.rhs = (.one : CWord) := by decide

private theorem rowTrace19_kill : evalList dmModel rowFactors19 = 1 := by
  calc
    evalList dmModel rowFactors19 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors19) :=
      (eval_rightProduct dmModel rowFactors19).symm
    _ = eval dmModel.val rowTrace19.lhs := by rw [rowTrace19_lhs]
    _ = eval dmModel.val rowTrace19.rhs := rowTrace19_sound
    _ = 1 := by rw [rowTrace19_rhs]; rfl

/- Row 20: source relation 3156, shape `restrict`. -/
def rowTrace20 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.sq
                  (.refl w1)
                )
              )
              (.comm
                (.refl w0)
                (.refl w1)
              )
            )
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
          )
          (.deep w1067)
        )
        (.mul_one w1070)
      )
      (.trans
        (.mul
          (.refl w1068)
          (.refl w1069)
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.sq
                  (.sq
                    (.refl w1)
                  )
                )
                (.comm
                  (.refl w0)
                  (.refl w1)
                )
              )
              (.symm
                (.inv_comm w30 w38)
              )
            )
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
          )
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
                  (.mul_self w37)
                )
                (.refl w30)
              )
              (.comm_mul_left w37 w37 w30)
            )
            (.symm
              (.mul_self w1066)
            )
          )
          (.refl w1067)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w1066)
                      (.refl w1067)
                    )
                    (.refl w1066)
                  )
                  (.trans
                    (.assoc w1066 w1067 w1066)
                    (.mul
                      (.refl w1066)
                      (.refl w1074)
                    )
                  )
                )
                (.mul
                  (.refl w1066)
                  (.refl w1066)
                )
              )
              (.trans
                (.assoc w1066 w1074 w1075)
                (.mul
                  (.refl w1066)
                  (.trans
                    (.assoc w1067 w1066 w1075)
                    (.mul
                      (.refl w1067)
                      (.refl w1076)
                    )
                  )
                )
              )
            )
            (.refl w1067)
          )
          (.trans
            (.assoc w1066 w1077 w1067)
            (.mul
              (.refl w1066)
              (.trans
                (.assoc w1067 w1076 w1067)
                (.mul
                  (.refl w1067)
                  (.trans
                    (.assoc w1066 w1075 w1067)
                    (.mul
                      (.refl w1066)
                      (.trans
                        (.assoc w1066 w1066 w1067)
                        (.mul
                        (.refl w1066)
                        (.refl w1078)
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
                        (.refl w1082)
                        (.mul
                        (.refl w1066)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1067 w1066 w1079)
                        )
                        (.mul
                        (.swap w1067 w1066)
                        (.refl w1079)
                        )
                        )
                        (.assoc w1078 w1083 w1079)
                        )
                        (.assoc w1066 w1067 w1084)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w1066 w1066 w1085)
                        )
                        (.mul
                        (.mul_self w1066)
                        (.refl w1085)
                        )
                        )
                        )
                        (.mul
                        (.refl w1069)
                        (.mul
                        (.refl w1067)
                        (.mul
                        (.refl w1083)
                        (.mul
                        (.refl w1066)
                        (.trans
                        (.swap w1066 w1067)
                        (.assoc w1067 w1066 w1086)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1069)
                        (.mul
                        (.refl w1067)
                        (.mul
                        (.refl w1083)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1066 w1067 w1087)
                        )
                        (.mul
                        (.swap w1066 w1067)
                        (.refl w1087)
                        )
                        )
                        (.assoc w1074 w1086 w1087)
                        )
                        (.assoc w1067 w1066 w1088)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1069)
                        (.mul
                        (.refl w1067)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1083 w1067 w1089)
                        )
                        (.mul
                        (.swap w1083 w1067)
                        (.refl w1089)
                        )
                        )
                        (.assoc w1090 w1091 w1089)
                        )
                        (.assoc w1067 w1083 w1092)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1069)
                        (.trans
                        (.symm
                        (.assoc w1067 w1067 w1093)
                        )
                        (.mul
                        (.mul_self w1067)
                        (.refl w1093)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1069)
                        (.mul
                        (.refl w1094)
                        (.mul
                        (.refl w1083)
                        (.mul
                        (.refl w1091)
                        (.mul
                        (.refl w1066)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1086 w1066 w1086)
                        )
                        (.mul
                        (.swap w1086 w1066)
                        (.refl w1086)
                        )
                        )
                        (.assoc w1087 w1095 w1086)
                        )
                        (.assoc w1066 w1086 w1096)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1069)
                      (.mul
                        (.refl w1094)
                        (.mul
                        (.refl w1083)
                        (.mul
                        (.refl w1091)
                        (.trans
                        (.symm
                        (.assoc w1066 w1066 w1097)
                        )
                        (.mul
                        (.mul_self w1066)
                        (.refl w1097)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1069)
                    (.mul
                      (.refl w1094)
                      (.mul
                        (.refl w1083)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1091 w1069 w1097)
                        )
                        (.mul
                        (.swap w1091 w1069)
                        (.refl w1097)
                        )
                        )
                        (.assoc w1098 w1099 w1097)
                        )
                        (.assoc w1069 w1091 w1100)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1069)
                  (.mul
                    (.refl w1094)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1083 w1069 w1101)
                        )
                        (.mul
                        (.swap w1083 w1069)
                        (.refl w1101)
                        )
                        )
                        (.assoc w1102 w1103 w1101)
                      )
                      (.assoc w1069 w1083 w1104)
                    )
                  )
                )
              )
              (.mul
                (.refl w1069)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1094 w1069 w1105)
                      )
                      (.mul
                        (.swap w1094 w1069)
                        (.refl w1105)
                      )
                    )
                    (.assoc w1106 w1107 w1105)
                  )
                  (.assoc w1069 w1094 w1108)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1069 w1069 w1109)
              )
              (.mul
                (.mul_self w1069)
                (.refl w1109)
              )
            )
          )
          (.mul
            (.refl w1110)
            (.mul
              (.refl w1094)
              (.mul
                (.refl w1107)
                (.mul
                  (.refl w1083)
                  (.mul
                    (.refl w1103)
                    (.mul
                      (.refl w1091)
                      (.mul
                        (.refl w1099)
                        (.mul
                        (.refl w1086)
                        (.trans
                        (.swap w1095 w1086)
                        (.assoc w1086 w1095 w1111)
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
          (.refl w1110)
          (.mul
            (.refl w1094)
            (.mul
              (.refl w1107)
              (.mul
                (.refl w1083)
                (.mul
                  (.refl w1103)
                  (.mul
                    (.refl w1091)
                    (.mul
                      (.refl w1099)
                      (.trans
                        (.symm
                        (.assoc w1086 w1086 w1112)
                        )
                        (.mul
                        (.mul_self w1086)
                        (.refl w1112)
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
    (.deep w1121)
  )
)

private def rowFactors20 : List CWord :=
  [ w278, w1071 ]

private theorem rowTrace20_checked : rowTrace20.check = true := by decide

private theorem rowTrace20_sound :
    eval dmModel.val rowTrace20.lhs = eval dmModel.val rowTrace20.rhs :=
  Deriv.sound dmModel rowTrace20 rowTrace20_checked

private theorem rowTrace20_lhs :
    rowTrace20.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors20 := by decide

private theorem rowTrace20_rhs : rowTrace20.rhs = (.one : CWord) := by decide

private theorem rowTrace20_kill : evalList dmModel rowFactors20 = 1 := by
  calc
    evalList dmModel rowFactors20 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors20) :=
      (eval_rightProduct dmModel rowFactors20).symm
    _ = eval dmModel.val rowTrace20.lhs := by rw [rowTrace20_lhs]
    _ = eval dmModel.val rowTrace20.rhs := rowTrace20_sound
    _ = 1 := by rw [rowTrace20_rhs]; rfl

/- Row 21: source relation 3157, shape `restrict`. -/
def rowTrace21 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.trans
            (.mul
              (.comm
                (.sq
                  (.sq
                    (.refl w1)
                  )
                )
                (.sq
                  (.refl w1)
                )
              )
              (.trans
                (.sq
                  (.comm_self w37)
                )
                (.deep w1123)
              )
            )
            (.mul_one w1124)
          )
          (.deep w1126)
        )
        (.mul_one w1124)
      )
      (.trans
        (.refl w1124)
        (.trans
          (.trans
            (.comm
              (.sq
                (.sq
                  (.refl w1)
                )
              )
              (.sq
                (.refl w1)
              )
            )
            (.symm
              (.inv_comm w37 w38)
            )
          )
          (.trans
            (.inv
              (.comm
                (.sq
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
                        (.mul_one w1128)
                      )
                      (.mul
                        (.refl w1128)
                        (.symm
                        (.deep w1129)
                        )
                      )
                    )
                    (.mul
                      (.refl w1128)
                      (.symm
                        (.mul_self w1127)
                      )
                    )
                  )
                  (.symm
                    (.assoc w1128 w1127 w1127)
                  )
                )
                (.mul
                  (.inv_mul w1127)
                  (.refl w1127)
                )
              )
              (.one_mul w1127)
            )
          )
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
                  (.mul_self w37)
                )
                (.refl w37)
              )
              (.comm_mul_left w37 w37 w37)
            )
            (.symm
              (.mul_self w1125)
            )
          )
          (.refl w1126)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w1125)
                      (.refl w1126)
                    )
                    (.refl w1125)
                  )
                  (.trans
                    (.assoc w1125 w1126 w1125)
                    (.mul
                      (.refl w1125)
                      (.refl w1130)
                    )
                  )
                )
                (.mul
                  (.refl w1125)
                  (.refl w1125)
                )
              )
              (.trans
                (.assoc w1125 w1130 w1131)
                (.mul
                  (.refl w1125)
                  (.trans
                    (.assoc w1126 w1125 w1131)
                    (.mul
                      (.refl w1126)
                      (.refl w1132)
                    )
                  )
                )
              )
            )
            (.refl w1126)
          )
          (.trans
            (.assoc w1125 w1133 w1126)
            (.mul
              (.refl w1125)
              (.trans
                (.assoc w1126 w1132 w1126)
                (.mul
                  (.refl w1126)
                  (.trans
                    (.assoc w1125 w1131 w1126)
                    (.mul
                      (.refl w1125)
                      (.trans
                        (.assoc w1125 w1125 w1126)
                        (.mul
                        (.refl w1125)
                        (.refl w1134)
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
                        (.refl w1138)
                        (.mul
                        (.refl w1125)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1126 w1125 w1135)
                        )
                        (.mul
                        (.swap w1126 w1125)
                        (.refl w1135)
                        )
                        )
                        (.assoc w1134 w1139 w1135)
                        )
                        (.assoc w1125 w1126 w1140)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w1125 w1125 w1141)
                        )
                        (.mul
                        (.mul_self w1125)
                        (.refl w1141)
                        )
                        )
                        )
                        (.mul
                        (.refl w1142)
                        (.mul
                        (.refl w1126)
                        (.mul
                        (.refl w1139)
                        (.mul
                        (.refl w1125)
                        (.trans
                        (.swap w1125 w1126)
                        (.assoc w1126 w1125 w1143)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1142)
                        (.mul
                        (.refl w1126)
                        (.mul
                        (.refl w1139)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1125 w1126 w1144)
                        )
                        (.mul
                        (.swap w1125 w1126)
                        (.refl w1144)
                        )
                        )
                        (.assoc w1130 w1143 w1144)
                        )
                        (.assoc w1126 w1125 w1145)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1142)
                        (.mul
                        (.refl w1126)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1139 w1126 w1146)
                        )
                        (.mul
                        (.swap w1139 w1126)
                        (.refl w1146)
                        )
                        )
                        (.assoc w1147 w1148 w1146)
                        )
                        (.assoc w1126 w1139 w1149)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1142)
                        (.trans
                        (.symm
                        (.assoc w1126 w1126 w1150)
                        )
                        (.mul
                        (.mul_self w1126)
                        (.refl w1150)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1142)
                        (.mul
                        (.refl w1151)
                        (.mul
                        (.refl w1139)
                        (.mul
                        (.refl w1148)
                        (.mul
                        (.refl w1125)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1143 w1125 w1143)
                        )
                        (.mul
                        (.swap w1143 w1125)
                        (.refl w1143)
                        )
                        )
                        (.assoc w1144 w1152 w1143)
                        )
                        (.assoc w1125 w1143 w1153)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1142)
                      (.mul
                        (.refl w1151)
                        (.mul
                        (.refl w1139)
                        (.mul
                        (.refl w1148)
                        (.trans
                        (.symm
                        (.assoc w1125 w1125 w1154)
                        )
                        (.mul
                        (.mul_self w1125)
                        (.refl w1154)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1142)
                    (.mul
                      (.refl w1151)
                      (.mul
                        (.refl w1139)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1148 w1142 w1154)
                        )
                        (.mul
                        (.swap w1148 w1142)
                        (.refl w1154)
                        )
                        )
                        (.assoc w1155 w1156 w1154)
                        )
                        (.assoc w1142 w1148 w1157)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1142)
                  (.mul
                    (.refl w1151)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1139 w1142 w1158)
                        )
                        (.mul
                        (.swap w1139 w1142)
                        (.refl w1158)
                        )
                        )
                        (.assoc w1159 w1160 w1158)
                      )
                      (.assoc w1142 w1139 w1161)
                    )
                  )
                )
              )
              (.mul
                (.refl w1142)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1151 w1142 w1162)
                      )
                      (.mul
                        (.swap w1151 w1142)
                        (.refl w1162)
                      )
                    )
                    (.assoc w1163 w1164 w1162)
                  )
                  (.assoc w1142 w1151 w1165)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1142 w1142 w1166)
              )
              (.mul
                (.mul_self w1142)
                (.refl w1166)
              )
            )
          )
          (.mul
            (.refl w1167)
            (.mul
              (.refl w1151)
              (.mul
                (.refl w1164)
                (.mul
                  (.refl w1139)
                  (.mul
                    (.refl w1160)
                    (.mul
                      (.refl w1148)
                      (.mul
                        (.refl w1156)
                        (.mul
                        (.refl w1143)
                        (.trans
                        (.swap w1152 w1143)
                        (.assoc w1143 w1152 w1168)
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
          (.refl w1167)
          (.mul
            (.refl w1151)
            (.mul
              (.refl w1164)
              (.mul
                (.refl w1139)
                (.mul
                  (.refl w1160)
                  (.mul
                    (.refl w1148)
                    (.mul
                      (.refl w1156)
                      (.trans
                        (.symm
                        (.assoc w1143 w1143 w1169)
                        )
                        (.mul
                        (.mul_self w1143)
                        (.refl w1169)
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
    (.deep w1178)
  )
)

private def rowFactors21 : List CWord :=
  [ w1127 ]

private theorem rowTrace21_checked : rowTrace21.check = true := by decide

private theorem rowTrace21_sound :
    eval dmModel.val rowTrace21.lhs = eval dmModel.val rowTrace21.rhs :=
  Deriv.sound dmModel rowTrace21 rowTrace21_checked

private theorem rowTrace21_lhs :
    rowTrace21.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors21 := by decide

private theorem rowTrace21_rhs : rowTrace21.rhs = (.one : CWord) := by decide

private theorem rowTrace21_kill : evalList dmModel rowFactors21 = 1 := by
  calc
    evalList dmModel rowFactors21 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors21) :=
      (eval_rightProduct dmModel rowFactors21).symm
    _ = eval dmModel.val rowTrace21.lhs := by rw [rowTrace21_lhs]
    _ = eval dmModel.val rowTrace21.rhs := rowTrace21_sound
    _ = 1 := by rw [rowTrace21_rhs]; rfl

/- Row 22: source relation 3159, shape `restrict`. -/
def rowTrace22 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.sq
                  (.refl w1)
                )
              )
              (.comm
                (.refl w1)
                (.refl w2)
              )
            )
            (.sq
              (.comm
                (.sq
                  (.refl w1)
                )
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
              )
            )
          )
          (.deep w1179)
        )
        (.mul_one w1182)
      )
      (.trans
        (.mul
          (.refl w1180)
          (.refl w1181)
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.sq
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
                (.inv_comm w3 w38)
              )
            )
            (.trans
              (.inv
                (.comm
                  (.comm
                    (.refl w1)
                    (.refl w2)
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
                        (.mul_one w40)
                        )
                        (.mul
                        (.refl w40)
                        (.symm
                        (.deep w41)
                        )
                        )
                      )
                      (.mul
                        (.refl w40)
                        (.symm
                        (.mul_self w39)
                        )
                      )
                    )
                    (.symm
                      (.assoc w40 w39 w39)
                    )
                  )
                  (.mul
                    (.inv_mul w39)
                    (.refl w39)
                  )
                )
                (.one_mul w39)
              )
            )
          )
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
                      (.refl w2)
                    )
                  )
                  (.symm
                    (.inv_comm w3 w37)
                  )
                )
              )
              (.symm
                (.inv_sq w405)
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
                        (.mul_one w1184)
                        )
                        (.mul
                        (.refl w1184)
                        (.symm
                        (.deep w1185)
                        )
                        )
                      )
                      (.mul
                        (.refl w1184)
                        (.symm
                        (.mul_self w1183)
                        )
                      )
                    )
                    (.symm
                      (.assoc w1184 w1183 w1183)
                    )
                  )
                  (.mul
                    (.inv_mul w1183)
                    (.refl w1183)
                  )
                )
                (.one_mul w1183)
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
        (.mul
          (.mul
            (.trans
              (.comm
                (.symm
                  (.mul_self w37)
                )
                (.refl w3)
              )
              (.comm_mul_left w37 w37 w3)
            )
            (.symm
              (.mul_self w397)
            )
          )
          (.refl w1179)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w397)
                      (.refl w1179)
                    )
                    (.refl w397)
                  )
                  (.trans
                    (.assoc w397 w1179 w397)
                    (.mul
                      (.refl w397)
                      (.refl w1186)
                    )
                  )
                )
                (.mul
                  (.refl w397)
                  (.refl w397)
                )
              )
              (.trans
                (.assoc w397 w1186 w1187)
                (.mul
                  (.refl w397)
                  (.trans
                    (.assoc w1179 w397 w1187)
                    (.mul
                      (.refl w1179)
                      (.refl w1188)
                    )
                  )
                )
              )
            )
            (.refl w1179)
          )
          (.trans
            (.assoc w397 w1189 w1179)
            (.mul
              (.refl w397)
              (.trans
                (.assoc w1179 w1188 w1179)
                (.mul
                  (.refl w1179)
                  (.trans
                    (.assoc w397 w1187 w1179)
                    (.mul
                      (.refl w397)
                      (.trans
                        (.assoc w397 w397 w1179)
                        (.mul
                        (.refl w397)
                        (.refl w1190)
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
                        (.refl w1194)
                        (.mul
                        (.refl w397)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1179 w397 w1191)
                        )
                        (.mul
                        (.swap w1179 w397)
                        (.refl w1191)
                        )
                        )
                        (.assoc w1190 w1195 w1191)
                        )
                        (.assoc w397 w1179 w1196)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w397 w397 w1197)
                        )
                        (.mul
                        (.mul_self w397)
                        (.refl w1197)
                        )
                        )
                        )
                        (.mul
                        (.refl w1181)
                        (.mul
                        (.refl w1179)
                        (.mul
                        (.refl w1195)
                        (.mul
                        (.refl w397)
                        (.trans
                        (.swap w397 w1179)
                        (.assoc w1179 w397 w1198)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1181)
                        (.mul
                        (.refl w1179)
                        (.mul
                        (.refl w1195)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w397 w1179 w1199)
                        )
                        (.mul
                        (.swap w397 w1179)
                        (.refl w1199)
                        )
                        )
                        (.assoc w1186 w1198 w1199)
                        )
                        (.assoc w1179 w397 w1200)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1181)
                        (.mul
                        (.refl w1179)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1195 w1179 w1201)
                        )
                        (.mul
                        (.swap w1195 w1179)
                        (.refl w1201)
                        )
                        )
                        (.assoc w1202 w1203 w1201)
                        )
                        (.assoc w1179 w1195 w1204)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1181)
                        (.trans
                        (.symm
                        (.assoc w1179 w1179 w1205)
                        )
                        (.mul
                        (.mul_self w1179)
                        (.refl w1205)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1181)
                        (.mul
                        (.refl w1206)
                        (.mul
                        (.refl w1195)
                        (.mul
                        (.refl w1203)
                        (.mul
                        (.refl w397)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1198 w397 w1198)
                        )
                        (.mul
                        (.swap w1198 w397)
                        (.refl w1198)
                        )
                        )
                        (.assoc w1199 w1207 w1198)
                        )
                        (.assoc w397 w1198 w1208)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1181)
                      (.mul
                        (.refl w1206)
                        (.mul
                        (.refl w1195)
                        (.mul
                        (.refl w1203)
                        (.trans
                        (.symm
                        (.assoc w397 w397 w1209)
                        )
                        (.mul
                        (.mul_self w397)
                        (.refl w1209)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1181)
                    (.mul
                      (.refl w1206)
                      (.mul
                        (.refl w1195)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1203 w1181 w1209)
                        )
                        (.mul
                        (.swap w1203 w1181)
                        (.refl w1209)
                        )
                        )
                        (.assoc w1210 w1211 w1209)
                        )
                        (.assoc w1181 w1203 w1212)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1181)
                  (.mul
                    (.refl w1206)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1195 w1181 w1213)
                        )
                        (.mul
                        (.swap w1195 w1181)
                        (.refl w1213)
                        )
                        )
                        (.assoc w1214 w1215 w1213)
                      )
                      (.assoc w1181 w1195 w1216)
                    )
                  )
                )
              )
              (.mul
                (.refl w1181)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1206 w1181 w1217)
                      )
                      (.mul
                        (.swap w1206 w1181)
                        (.refl w1217)
                      )
                    )
                    (.assoc w1218 w1219 w1217)
                  )
                  (.assoc w1181 w1206 w1220)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1181 w1181 w1221)
              )
              (.mul
                (.mul_self w1181)
                (.refl w1221)
              )
            )
          )
          (.mul
            (.refl w1222)
            (.mul
              (.refl w1206)
              (.mul
                (.refl w1219)
                (.mul
                  (.refl w1195)
                  (.mul
                    (.refl w1215)
                    (.mul
                      (.refl w1203)
                      (.mul
                        (.refl w1211)
                        (.mul
                        (.refl w1198)
                        (.trans
                        (.swap w1207 w1198)
                        (.assoc w1198 w1207 w1223)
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
          (.refl w1222)
          (.mul
            (.refl w1206)
            (.mul
              (.refl w1219)
              (.mul
                (.refl w1195)
                (.mul
                  (.refl w1215)
                  (.mul
                    (.refl w1203)
                    (.mul
                      (.refl w1211)
                      (.trans
                        (.symm
                        (.assoc w1198 w1198 w1224)
                        )
                        (.mul
                        (.mul_self w1198)
                        (.refl w1224)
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
    (.deep w1233)
  )
)

private def rowFactors22 : List CWord :=
  [ w39, w1183 ]

private theorem rowTrace22_checked : rowTrace22.check = true := by decide

private theorem rowTrace22_sound :
    eval dmModel.val rowTrace22.lhs = eval dmModel.val rowTrace22.rhs :=
  Deriv.sound dmModel rowTrace22 rowTrace22_checked

private theorem rowTrace22_lhs :
    rowTrace22.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors22 := by decide

private theorem rowTrace22_rhs : rowTrace22.rhs = (.one : CWord) := by decide

private theorem rowTrace22_kill : evalList dmModel rowFactors22 = 1 := by
  calc
    evalList dmModel rowFactors22 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors22) :=
      (eval_rightProduct dmModel rowFactors22).symm
    _ = eval dmModel.val rowTrace22.lhs := by rw [rowTrace22_lhs]
    _ = eval dmModel.val rowTrace22.rhs := rowTrace22_sound
    _ = 1 := by rw [rowTrace22_rhs]; rfl

/- Row 23: source relation 3167, shape `restrict`. -/
def rowTrace23 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.comm
                  (.refl w1)
                  (.refl w83)
                )
              )
              (.sq
                (.refl w1)
              )
            )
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
          (.deep w1235)
        )
        (.mul_one w1238)
      )
      (.trans
        (.mul
          (.refl w1236)
          (.refl w1237)
        )
        (.mul
          (.comm
            (.sq
              (.comm
                (.refl w1)
                (.refl w83)
              )
            )
            (.sq
              (.refl w1)
            )
          )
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
                  (.mul_self w155)
                )
                (.refl w37)
              )
              (.comm_mul_left w155 w155 w37)
            )
            (.symm
              (.mul_self w1234)
            )
          )
          (.refl w1235)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w1234)
                      (.refl w1235)
                    )
                    (.refl w1234)
                  )
                  (.trans
                    (.assoc w1234 w1235 w1234)
                    (.mul
                      (.refl w1234)
                      (.refl w1239)
                    )
                  )
                )
                (.mul
                  (.refl w1234)
                  (.refl w1234)
                )
              )
              (.trans
                (.assoc w1234 w1239 w1240)
                (.mul
                  (.refl w1234)
                  (.trans
                    (.assoc w1235 w1234 w1240)
                    (.mul
                      (.refl w1235)
                      (.refl w1241)
                    )
                  )
                )
              )
            )
            (.refl w1235)
          )
          (.trans
            (.assoc w1234 w1242 w1235)
            (.mul
              (.refl w1234)
              (.trans
                (.assoc w1235 w1241 w1235)
                (.mul
                  (.refl w1235)
                  (.trans
                    (.assoc w1234 w1240 w1235)
                    (.mul
                      (.refl w1234)
                      (.trans
                        (.assoc w1234 w1234 w1235)
                        (.mul
                        (.refl w1234)
                        (.refl w1243)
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
                        (.refl w1247)
                        (.mul
                        (.refl w1234)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1235 w1234 w1244)
                        )
                        (.mul
                        (.swap w1235 w1234)
                        (.refl w1244)
                        )
                        )
                        (.assoc w1243 w1248 w1244)
                        )
                        (.assoc w1234 w1235 w1249)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w1234 w1234 w1250)
                        )
                        (.mul
                        (.mul_self w1234)
                        (.refl w1250)
                        )
                        )
                        )
                        (.mul
                        (.refl w1237)
                        (.mul
                        (.refl w1235)
                        (.mul
                        (.refl w1248)
                        (.mul
                        (.refl w1234)
                        (.trans
                        (.swap w1234 w1235)
                        (.assoc w1235 w1234 w1251)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1237)
                        (.mul
                        (.refl w1235)
                        (.mul
                        (.refl w1248)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1234 w1235 w1252)
                        )
                        (.mul
                        (.swap w1234 w1235)
                        (.refl w1252)
                        )
                        )
                        (.assoc w1239 w1251 w1252)
                        )
                        (.assoc w1235 w1234 w1253)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1237)
                        (.mul
                        (.refl w1235)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1248 w1235 w1254)
                        )
                        (.mul
                        (.swap w1248 w1235)
                        (.refl w1254)
                        )
                        )
                        (.assoc w1255 w1256 w1254)
                        )
                        (.assoc w1235 w1248 w1257)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1237)
                        (.trans
                        (.symm
                        (.assoc w1235 w1235 w1258)
                        )
                        (.mul
                        (.mul_self w1235)
                        (.refl w1258)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1237)
                        (.mul
                        (.refl w1259)
                        (.mul
                        (.refl w1248)
                        (.mul
                        (.refl w1256)
                        (.mul
                        (.refl w1234)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1251 w1234 w1251)
                        )
                        (.mul
                        (.swap w1251 w1234)
                        (.refl w1251)
                        )
                        )
                        (.assoc w1252 w1260 w1251)
                        )
                        (.assoc w1234 w1251 w1261)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1237)
                      (.mul
                        (.refl w1259)
                        (.mul
                        (.refl w1248)
                        (.mul
                        (.refl w1256)
                        (.trans
                        (.symm
                        (.assoc w1234 w1234 w1262)
                        )
                        (.mul
                        (.mul_self w1234)
                        (.refl w1262)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1237)
                    (.mul
                      (.refl w1259)
                      (.mul
                        (.refl w1248)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1256 w1237 w1262)
                        )
                        (.mul
                        (.swap w1256 w1237)
                        (.refl w1262)
                        )
                        )
                        (.assoc w1263 w1264 w1262)
                        )
                        (.assoc w1237 w1256 w1265)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1237)
                  (.mul
                    (.refl w1259)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1248 w1237 w1266)
                        )
                        (.mul
                        (.swap w1248 w1237)
                        (.refl w1266)
                        )
                        )
                        (.assoc w1267 w1268 w1266)
                      )
                      (.assoc w1237 w1248 w1269)
                    )
                  )
                )
              )
              (.mul
                (.refl w1237)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1259 w1237 w1270)
                      )
                      (.mul
                        (.swap w1259 w1237)
                        (.refl w1270)
                      )
                    )
                    (.assoc w1271 w1272 w1270)
                  )
                  (.assoc w1237 w1259 w1273)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1237 w1237 w1274)
              )
              (.mul
                (.mul_self w1237)
                (.refl w1274)
              )
            )
          )
          (.mul
            (.refl w1275)
            (.mul
              (.refl w1259)
              (.mul
                (.refl w1272)
                (.mul
                  (.refl w1248)
                  (.mul
                    (.refl w1268)
                    (.mul
                      (.refl w1256)
                      (.mul
                        (.refl w1264)
                        (.mul
                        (.refl w1251)
                        (.trans
                        (.swap w1260 w1251)
                        (.assoc w1251 w1260 w1276)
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
          (.refl w1275)
          (.mul
            (.refl w1259)
            (.mul
              (.refl w1272)
              (.mul
                (.refl w1248)
                (.mul
                  (.refl w1268)
                  (.mul
                    (.refl w1256)
                    (.mul
                      (.refl w1264)
                      (.trans
                        (.symm
                        (.assoc w1251 w1251 w1277)
                        )
                        (.mul
                        (.mul_self w1251)
                        (.refl w1277)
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
    (.deep w1286)
  )
)

private def rowFactors23 : List CWord :=
  [ w1236, w1237 ]

private theorem rowTrace23_checked : rowTrace23.check = true := by decide

private theorem rowTrace23_sound :
    eval dmModel.val rowTrace23.lhs = eval dmModel.val rowTrace23.rhs :=
  Deriv.sound dmModel rowTrace23 rowTrace23_checked

private theorem rowTrace23_lhs :
    rowTrace23.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors23 := by decide

private theorem rowTrace23_rhs : rowTrace23.rhs = (.one : CWord) := by decide

private theorem rowTrace23_kill : evalList dmModel rowFactors23 = 1 := by
  calc
    evalList dmModel rowFactors23 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors23) :=
      (eval_rightProduct dmModel rowFactors23).symm
    _ = eval dmModel.val rowTrace23.lhs := by rw [rowTrace23_lhs]
    _ = eval dmModel.val rowTrace23.rhs := rowTrace23_sound
    _ = 1 := by rw [rowTrace23_rhs]; rfl

/- Row 24: source relation 3175, shape `restrict`. -/
def rowTrace24 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
              )
              (.sq
                (.refl w0)
              )
            )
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
          (.deep w1288)
        )
        (.mul_one w1291)
      )
      (.trans
        (.mul
          (.refl w1289)
          (.refl w1290)
        )
        (.mul
          (.comm
            (.sq
              (.comm
                (.refl w1)
                (.refl w2)
              )
            )
            (.sq
              (.refl w0)
            )
          )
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
                  (.mul_self w3)
                )
                (.refl w170)
              )
              (.comm_mul_left w3 w3 w170)
            )
            (.symm
              (.mul_self w1287)
            )
          )
          (.refl w1288)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w1287)
                      (.refl w1288)
                    )
                    (.refl w1287)
                  )
                  (.trans
                    (.assoc w1287 w1288 w1287)
                    (.mul
                      (.refl w1287)
                      (.refl w1292)
                    )
                  )
                )
                (.mul
                  (.refl w1287)
                  (.refl w1287)
                )
              )
              (.trans
                (.assoc w1287 w1292 w1293)
                (.mul
                  (.refl w1287)
                  (.trans
                    (.assoc w1288 w1287 w1293)
                    (.mul
                      (.refl w1288)
                      (.refl w1294)
                    )
                  )
                )
              )
            )
            (.refl w1288)
          )
          (.trans
            (.assoc w1287 w1295 w1288)
            (.mul
              (.refl w1287)
              (.trans
                (.assoc w1288 w1294 w1288)
                (.mul
                  (.refl w1288)
                  (.trans
                    (.assoc w1287 w1293 w1288)
                    (.mul
                      (.refl w1287)
                      (.trans
                        (.assoc w1287 w1287 w1288)
                        (.mul
                        (.refl w1287)
                        (.refl w1296)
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
                        (.refl w1300)
                        (.mul
                        (.refl w1287)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1288 w1287 w1297)
                        )
                        (.mul
                        (.swap w1288 w1287)
                        (.refl w1297)
                        )
                        )
                        (.assoc w1296 w1301 w1297)
                        )
                        (.assoc w1287 w1288 w1302)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w1287 w1287 w1303)
                        )
                        (.mul
                        (.mul_self w1287)
                        (.refl w1303)
                        )
                        )
                        )
                        (.mul
                        (.refl w1290)
                        (.mul
                        (.refl w1288)
                        (.mul
                        (.refl w1301)
                        (.mul
                        (.refl w1287)
                        (.trans
                        (.swap w1287 w1288)
                        (.assoc w1288 w1287 w1304)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1290)
                        (.mul
                        (.refl w1288)
                        (.mul
                        (.refl w1301)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1287 w1288 w1305)
                        )
                        (.mul
                        (.swap w1287 w1288)
                        (.refl w1305)
                        )
                        )
                        (.assoc w1292 w1304 w1305)
                        )
                        (.assoc w1288 w1287 w1306)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1290)
                        (.mul
                        (.refl w1288)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1301 w1288 w1307)
                        )
                        (.mul
                        (.swap w1301 w1288)
                        (.refl w1307)
                        )
                        )
                        (.assoc w1308 w1309 w1307)
                        )
                        (.assoc w1288 w1301 w1310)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1290)
                        (.trans
                        (.symm
                        (.assoc w1288 w1288 w1311)
                        )
                        (.mul
                        (.mul_self w1288)
                        (.refl w1311)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1290)
                        (.mul
                        (.refl w1312)
                        (.mul
                        (.refl w1301)
                        (.mul
                        (.refl w1309)
                        (.mul
                        (.refl w1287)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1304 w1287 w1304)
                        )
                        (.mul
                        (.swap w1304 w1287)
                        (.refl w1304)
                        )
                        )
                        (.assoc w1305 w1313 w1304)
                        )
                        (.assoc w1287 w1304 w1314)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1290)
                      (.mul
                        (.refl w1312)
                        (.mul
                        (.refl w1301)
                        (.mul
                        (.refl w1309)
                        (.trans
                        (.symm
                        (.assoc w1287 w1287 w1315)
                        )
                        (.mul
                        (.mul_self w1287)
                        (.refl w1315)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1290)
                    (.mul
                      (.refl w1312)
                      (.mul
                        (.refl w1301)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1309 w1290 w1315)
                        )
                        (.mul
                        (.swap w1309 w1290)
                        (.refl w1315)
                        )
                        )
                        (.assoc w1316 w1317 w1315)
                        )
                        (.assoc w1290 w1309 w1318)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1290)
                  (.mul
                    (.refl w1312)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1301 w1290 w1319)
                        )
                        (.mul
                        (.swap w1301 w1290)
                        (.refl w1319)
                        )
                        )
                        (.assoc w1320 w1321 w1319)
                      )
                      (.assoc w1290 w1301 w1322)
                    )
                  )
                )
              )
              (.mul
                (.refl w1290)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1312 w1290 w1323)
                      )
                      (.mul
                        (.swap w1312 w1290)
                        (.refl w1323)
                      )
                    )
                    (.assoc w1324 w1325 w1323)
                  )
                  (.assoc w1290 w1312 w1326)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1290 w1290 w1327)
              )
              (.mul
                (.mul_self w1290)
                (.refl w1327)
              )
            )
          )
          (.mul
            (.refl w1328)
            (.mul
              (.refl w1312)
              (.mul
                (.refl w1325)
                (.mul
                  (.refl w1301)
                  (.mul
                    (.refl w1321)
                    (.mul
                      (.refl w1309)
                      (.mul
                        (.refl w1317)
                        (.mul
                        (.refl w1304)
                        (.trans
                        (.swap w1313 w1304)
                        (.assoc w1304 w1313 w1329)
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
          (.refl w1328)
          (.mul
            (.refl w1312)
            (.mul
              (.refl w1325)
              (.mul
                (.refl w1301)
                (.mul
                  (.refl w1321)
                  (.mul
                    (.refl w1309)
                    (.mul
                      (.refl w1317)
                      (.trans
                        (.symm
                        (.assoc w1304 w1304 w1330)
                        )
                        (.mul
                        (.mul_self w1304)
                        (.refl w1330)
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
    (.deep w1339)
  )
)

private def rowFactors24 : List CWord :=
  [ w1289, w1290 ]

private theorem rowTrace24_checked : rowTrace24.check = true := by decide

private theorem rowTrace24_sound :
    eval dmModel.val rowTrace24.lhs = eval dmModel.val rowTrace24.rhs :=
  Deriv.sound dmModel rowTrace24 rowTrace24_checked

private theorem rowTrace24_lhs :
    rowTrace24.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors24 := by decide

private theorem rowTrace24_rhs : rowTrace24.rhs = (.one : CWord) := by decide

private theorem rowTrace24_kill : evalList dmModel rowFactors24 = 1 := by
  calc
    evalList dmModel rowFactors24 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors24) :=
      (eval_rightProduct dmModel rowFactors24).symm
    _ = eval dmModel.val rowTrace24.lhs := by rw [rowTrace24_lhs]
    _ = eval dmModel.val rowTrace24.rhs := rowTrace24_sound
    _ = 1 := by rw [rowTrace24_rhs]; rfl

/- Row 25: source relation 3176, shape `restrict`. -/
def rowTrace25 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
              )
              (.comm
                (.refl w0)
                (.refl w1)
              )
            )
            (.sq
              (.comm
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
                (.comm
                  (.refl w0)
                  (.refl w1)
                )
              )
            )
          )
          (.deep w1341)
        )
        (.mul_one w1344)
      )
      (.trans
        (.mul
          (.refl w1342)
          (.refl w1343)
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.sq
                  (.comm
                    (.refl w1)
                    (.refl w2)
                  )
                )
                (.comm
                  (.refl w0)
                  (.refl w1)
                )
              )
              (.symm
                (.inv_comm w30 w91)
              )
            )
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
          )
          (.trans
            (.trans
              (.sq
                (.trans
                  (.comm
                    (.comm
                      (.refl w1)
                      (.refl w2)
                    )
                    (.comm
                      (.refl w0)
                      (.refl w1)
                    )
                  )
                  (.symm
                    (.inv_comm w30 w3)
                  )
                )
              )
              (.symm
                (.inv_sq w31)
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
                        (.mul_one w35)
                        )
                        (.mul
                        (.refl w35)
                        (.symm
                        (.deep w36)
                        )
                        )
                      )
                      (.mul
                        (.refl w35)
                        (.symm
                        (.mul_self w34)
                        )
                      )
                    )
                    (.symm
                      (.assoc w35 w34 w34)
                    )
                  )
                  (.mul
                    (.inv_mul w34)
                    (.refl w34)
                  )
                )
                (.one_mul w34)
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
        (.mul
          (.mul
            (.trans
              (.comm
                (.symm
                  (.mul_self w3)
                )
                (.refl w30)
              )
              (.comm_mul_left w3 w3 w30)
            )
            (.symm
              (.mul_self w1340)
            )
          )
          (.refl w1341)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w1340)
                      (.refl w1341)
                    )
                    (.refl w1340)
                  )
                  (.trans
                    (.assoc w1340 w1341 w1340)
                    (.mul
                      (.refl w1340)
                      (.refl w1345)
                    )
                  )
                )
                (.mul
                  (.refl w1340)
                  (.refl w1340)
                )
              )
              (.trans
                (.assoc w1340 w1345 w1346)
                (.mul
                  (.refl w1340)
                  (.trans
                    (.assoc w1341 w1340 w1346)
                    (.mul
                      (.refl w1341)
                      (.refl w1347)
                    )
                  )
                )
              )
            )
            (.refl w1341)
          )
          (.trans
            (.assoc w1340 w1348 w1341)
            (.mul
              (.refl w1340)
              (.trans
                (.assoc w1341 w1347 w1341)
                (.mul
                  (.refl w1341)
                  (.trans
                    (.assoc w1340 w1346 w1341)
                    (.mul
                      (.refl w1340)
                      (.trans
                        (.assoc w1340 w1340 w1341)
                        (.mul
                        (.refl w1340)
                        (.refl w1349)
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
                        (.refl w1353)
                        (.mul
                        (.refl w1340)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1341 w1340 w1350)
                        )
                        (.mul
                        (.swap w1341 w1340)
                        (.refl w1350)
                        )
                        )
                        (.assoc w1349 w1354 w1350)
                        )
                        (.assoc w1340 w1341 w1355)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w1340 w1340 w1356)
                        )
                        (.mul
                        (.mul_self w1340)
                        (.refl w1356)
                        )
                        )
                        )
                        (.mul
                        (.refl w1343)
                        (.mul
                        (.refl w1341)
                        (.mul
                        (.refl w1354)
                        (.mul
                        (.refl w1340)
                        (.trans
                        (.swap w1340 w1341)
                        (.assoc w1341 w1340 w1357)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1343)
                        (.mul
                        (.refl w1341)
                        (.mul
                        (.refl w1354)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1340 w1341 w1358)
                        )
                        (.mul
                        (.swap w1340 w1341)
                        (.refl w1358)
                        )
                        )
                        (.assoc w1345 w1357 w1358)
                        )
                        (.assoc w1341 w1340 w1359)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1343)
                        (.mul
                        (.refl w1341)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1354 w1341 w1360)
                        )
                        (.mul
                        (.swap w1354 w1341)
                        (.refl w1360)
                        )
                        )
                        (.assoc w1361 w1362 w1360)
                        )
                        (.assoc w1341 w1354 w1363)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1343)
                        (.trans
                        (.symm
                        (.assoc w1341 w1341 w1364)
                        )
                        (.mul
                        (.mul_self w1341)
                        (.refl w1364)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1343)
                        (.mul
                        (.refl w1365)
                        (.mul
                        (.refl w1354)
                        (.mul
                        (.refl w1362)
                        (.mul
                        (.refl w1340)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1357 w1340 w1357)
                        )
                        (.mul
                        (.swap w1357 w1340)
                        (.refl w1357)
                        )
                        )
                        (.assoc w1358 w1366 w1357)
                        )
                        (.assoc w1340 w1357 w1367)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1343)
                      (.mul
                        (.refl w1365)
                        (.mul
                        (.refl w1354)
                        (.mul
                        (.refl w1362)
                        (.trans
                        (.symm
                        (.assoc w1340 w1340 w1368)
                        )
                        (.mul
                        (.mul_self w1340)
                        (.refl w1368)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1343)
                    (.mul
                      (.refl w1365)
                      (.mul
                        (.refl w1354)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1362 w1343 w1368)
                        )
                        (.mul
                        (.swap w1362 w1343)
                        (.refl w1368)
                        )
                        )
                        (.assoc w1369 w1370 w1368)
                        )
                        (.assoc w1343 w1362 w1371)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1343)
                  (.mul
                    (.refl w1365)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1354 w1343 w1372)
                        )
                        (.mul
                        (.swap w1354 w1343)
                        (.refl w1372)
                        )
                        )
                        (.assoc w1373 w1374 w1372)
                      )
                      (.assoc w1343 w1354 w1375)
                    )
                  )
                )
              )
              (.mul
                (.refl w1343)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1365 w1343 w1376)
                      )
                      (.mul
                        (.swap w1365 w1343)
                        (.refl w1376)
                      )
                    )
                    (.assoc w1377 w1378 w1376)
                  )
                  (.assoc w1343 w1365 w1379)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1343 w1343 w1380)
              )
              (.mul
                (.mul_self w1343)
                (.refl w1380)
              )
            )
          )
          (.mul
            (.refl w1381)
            (.mul
              (.refl w1365)
              (.mul
                (.refl w1378)
                (.mul
                  (.refl w1354)
                  (.mul
                    (.refl w1374)
                    (.mul
                      (.refl w1362)
                      (.mul
                        (.refl w1370)
                        (.mul
                        (.refl w1357)
                        (.trans
                        (.swap w1366 w1357)
                        (.assoc w1357 w1366 w1382)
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
          (.refl w1381)
          (.mul
            (.refl w1365)
            (.mul
              (.refl w1378)
              (.mul
                (.refl w1354)
                (.mul
                  (.refl w1374)
                  (.mul
                    (.refl w1362)
                    (.mul
                      (.refl w1370)
                      (.trans
                        (.symm
                        (.assoc w1357 w1357 w1383)
                        )
                        (.mul
                        (.mul_self w1357)
                        (.refl w1383)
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
    (.deep w1392)
  )
)

private def rowFactors25 : List CWord :=
  [ w97, w34 ]

private theorem rowTrace25_checked : rowTrace25.check = true := by decide

private theorem rowTrace25_sound :
    eval dmModel.val rowTrace25.lhs = eval dmModel.val rowTrace25.rhs :=
  Deriv.sound dmModel rowTrace25 rowTrace25_checked

private theorem rowTrace25_lhs :
    rowTrace25.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors25 := by decide

private theorem rowTrace25_rhs : rowTrace25.rhs = (.one : CWord) := by decide

private theorem rowTrace25_kill : evalList dmModel rowFactors25 = 1 := by
  calc
    evalList dmModel rowFactors25 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors25) :=
      (eval_rightProduct dmModel rowFactors25).symm
    _ = eval dmModel.val rowTrace25.lhs := by rw [rowTrace25_lhs]
    _ = eval dmModel.val rowTrace25.rhs := rowTrace25_sound
    _ = 1 := by rw [rowTrace25_rhs]; rfl

/- Row 26: source relation 3177, shape `restrict`. -/
def rowTrace26 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
              )
              (.sq
                (.refl w1)
              )
            )
            (.sq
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
          (.deep w1393)
        )
        (.mul_one w1395)
      )
      (.trans
        (.mul
          (.refl w1394)
          (.refl w1183)
        )
        (.mul
          (.comm
            (.sq
              (.comm
                (.refl w1)
                (.refl w2)
              )
            )
            (.sq
              (.refl w1)
            )
          )
          (.sq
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
                  (.mul_self w3)
                )
                (.refl w37)
              )
              (.comm_mul_left w3 w3 w37)
            )
            (.symm
              (.mul_self w405)
            )
          )
          (.refl w1393)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w405)
                      (.refl w1393)
                    )
                    (.refl w405)
                  )
                  (.trans
                    (.assoc w405 w1393 w405)
                    (.mul
                      (.refl w405)
                      (.refl w1396)
                    )
                  )
                )
                (.mul
                  (.refl w405)
                  (.refl w405)
                )
              )
              (.trans
                (.assoc w405 w1396 w1397)
                (.mul
                  (.refl w405)
                  (.trans
                    (.assoc w1393 w405 w1397)
                    (.mul
                      (.refl w1393)
                      (.refl w1398)
                    )
                  )
                )
              )
            )
            (.refl w1393)
          )
          (.trans
            (.assoc w405 w1399 w1393)
            (.mul
              (.refl w405)
              (.trans
                (.assoc w1393 w1398 w1393)
                (.mul
                  (.refl w1393)
                  (.trans
                    (.assoc w405 w1397 w1393)
                    (.mul
                      (.refl w405)
                      (.trans
                        (.assoc w405 w405 w1393)
                        (.mul
                        (.refl w405)
                        (.refl w1400)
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
                        (.refl w1404)
                        (.mul
                        (.refl w405)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1393 w405 w1401)
                        )
                        (.mul
                        (.swap w1393 w405)
                        (.refl w1401)
                        )
                        )
                        (.assoc w1400 w1405 w1401)
                        )
                        (.assoc w405 w1393 w1406)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w405 w405 w1407)
                        )
                        (.mul
                        (.mul_self w405)
                        (.refl w1407)
                        )
                        )
                        )
                        (.mul
                        (.refl w1183)
                        (.mul
                        (.refl w1393)
                        (.mul
                        (.refl w1405)
                        (.mul
                        (.refl w405)
                        (.trans
                        (.swap w405 w1393)
                        (.assoc w1393 w405 w1408)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1183)
                        (.mul
                        (.refl w1393)
                        (.mul
                        (.refl w1405)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w405 w1393 w1409)
                        )
                        (.mul
                        (.swap w405 w1393)
                        (.refl w1409)
                        )
                        )
                        (.assoc w1396 w1408 w1409)
                        )
                        (.assoc w1393 w405 w1410)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1183)
                        (.mul
                        (.refl w1393)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1405 w1393 w1411)
                        )
                        (.mul
                        (.swap w1405 w1393)
                        (.refl w1411)
                        )
                        )
                        (.assoc w1412 w1413 w1411)
                        )
                        (.assoc w1393 w1405 w1414)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1183)
                        (.trans
                        (.symm
                        (.assoc w1393 w1393 w1415)
                        )
                        (.mul
                        (.mul_self w1393)
                        (.refl w1415)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1183)
                        (.mul
                        (.refl w1416)
                        (.mul
                        (.refl w1405)
                        (.mul
                        (.refl w1413)
                        (.mul
                        (.refl w405)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1408 w405 w1408)
                        )
                        (.mul
                        (.swap w1408 w405)
                        (.refl w1408)
                        )
                        )
                        (.assoc w1409 w1417 w1408)
                        )
                        (.assoc w405 w1408 w1418)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1183)
                      (.mul
                        (.refl w1416)
                        (.mul
                        (.refl w1405)
                        (.mul
                        (.refl w1413)
                        (.trans
                        (.symm
                        (.assoc w405 w405 w1419)
                        )
                        (.mul
                        (.mul_self w405)
                        (.refl w1419)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1183)
                    (.mul
                      (.refl w1416)
                      (.mul
                        (.refl w1405)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1413 w1183 w1419)
                        )
                        (.mul
                        (.swap w1413 w1183)
                        (.refl w1419)
                        )
                        )
                        (.assoc w1420 w1421 w1419)
                        )
                        (.assoc w1183 w1413 w1422)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1183)
                  (.mul
                    (.refl w1416)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1405 w1183 w1423)
                        )
                        (.mul
                        (.swap w1405 w1183)
                        (.refl w1423)
                        )
                        )
                        (.assoc w1424 w1425 w1423)
                      )
                      (.assoc w1183 w1405 w1426)
                    )
                  )
                )
              )
              (.mul
                (.refl w1183)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1416 w1183 w1427)
                      )
                      (.mul
                        (.swap w1416 w1183)
                        (.refl w1427)
                      )
                    )
                    (.assoc w1428 w1429 w1427)
                  )
                  (.assoc w1183 w1416 w1430)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1183 w1183 w1431)
              )
              (.mul
                (.mul_self w1183)
                (.refl w1431)
              )
            )
          )
          (.mul
            (.refl w1185)
            (.mul
              (.refl w1416)
              (.mul
                (.refl w1429)
                (.mul
                  (.refl w1405)
                  (.mul
                    (.refl w1425)
                    (.mul
                      (.refl w1413)
                      (.mul
                        (.refl w1421)
                        (.mul
                        (.refl w1408)
                        (.trans
                        (.swap w1417 w1408)
                        (.assoc w1408 w1417 w1432)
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
          (.refl w1185)
          (.mul
            (.refl w1416)
            (.mul
              (.refl w1429)
              (.mul
                (.refl w1405)
                (.mul
                  (.refl w1425)
                  (.mul
                    (.refl w1413)
                    (.mul
                      (.refl w1421)
                      (.trans
                        (.symm
                        (.assoc w1408 w1408 w1433)
                        )
                        (.mul
                        (.mul_self w1408)
                        (.refl w1433)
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
    (.deep w1442)
  )
)

private def rowFactors26 : List CWord :=
  [ w1394, w1183 ]

private theorem rowTrace26_checked : rowTrace26.check = true := by decide

private theorem rowTrace26_sound :
    eval dmModel.val rowTrace26.lhs = eval dmModel.val rowTrace26.rhs :=
  Deriv.sound dmModel rowTrace26 rowTrace26_checked

private theorem rowTrace26_lhs :
    rowTrace26.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors26 := by decide

private theorem rowTrace26_rhs : rowTrace26.rhs = (.one : CWord) := by decide

private theorem rowTrace26_kill : evalList dmModel rowFactors26 = 1 := by
  calc
    evalList dmModel rowFactors26 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors26) :=
      (eval_rightProduct dmModel rowFactors26).symm
    _ = eval dmModel.val rowTrace26.lhs := by rw [rowTrace26_lhs]
    _ = eval dmModel.val rowTrace26.rhs := rowTrace26_sound
    _ = 1 := by rw [rowTrace26_rhs]; rfl

/- Row 27: source relation 3179, shape `restrict`. -/
def rowTrace27 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.trans
            (.mul
              (.comm
                (.sq
                  (.comm
                    (.refl w1)
                    (.refl w2)
                  )
                )
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
              )
              (.trans
                (.sq
                  (.comm_self w3)
                )
                (.deep w1123)
              )
            )
            (.mul_one w1443)
          )
          (.deep w1445)
        )
        (.mul_one w1443)
      )
      (.trans
        (.refl w1443)
        (.trans
          (.trans
            (.comm
              (.sq
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
              )
              (.comm
                (.refl w1)
                (.refl w2)
              )
            )
            (.symm
              (.inv_comm w3 w91)
            )
          )
          (.trans
            (.inv
              (.comm
                (.comm
                  (.refl w1)
                  (.refl w2)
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
                        (.mul_one w1447)
                      )
                      (.mul
                        (.refl w1447)
                        (.symm
                        (.deep w1448)
                        )
                      )
                    )
                    (.mul
                      (.refl w1447)
                      (.symm
                        (.mul_self w1446)
                      )
                    )
                  )
                  (.symm
                    (.assoc w1447 w1446 w1446)
                  )
                )
                (.mul
                  (.inv_mul w1446)
                  (.refl w1446)
                )
              )
              (.one_mul w1446)
            )
          )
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
                  (.mul_self w3)
                )
                (.refl w3)
              )
              (.comm_mul_left w3 w3 w3)
            )
            (.symm
              (.mul_self w1444)
            )
          )
          (.refl w1445)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w1444)
                      (.refl w1445)
                    )
                    (.refl w1444)
                  )
                  (.trans
                    (.assoc w1444 w1445 w1444)
                    (.mul
                      (.refl w1444)
                      (.refl w1449)
                    )
                  )
                )
                (.mul
                  (.refl w1444)
                  (.refl w1444)
                )
              )
              (.trans
                (.assoc w1444 w1449 w1450)
                (.mul
                  (.refl w1444)
                  (.trans
                    (.assoc w1445 w1444 w1450)
                    (.mul
                      (.refl w1445)
                      (.refl w1451)
                    )
                  )
                )
              )
            )
            (.refl w1445)
          )
          (.trans
            (.assoc w1444 w1452 w1445)
            (.mul
              (.refl w1444)
              (.trans
                (.assoc w1445 w1451 w1445)
                (.mul
                  (.refl w1445)
                  (.trans
                    (.assoc w1444 w1450 w1445)
                    (.mul
                      (.refl w1444)
                      (.trans
                        (.assoc w1444 w1444 w1445)
                        (.mul
                        (.refl w1444)
                        (.refl w1453)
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
                        (.refl w1457)
                        (.mul
                        (.refl w1444)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1445 w1444 w1454)
                        )
                        (.mul
                        (.swap w1445 w1444)
                        (.refl w1454)
                        )
                        )
                        (.assoc w1453 w1458 w1454)
                        )
                        (.assoc w1444 w1445 w1459)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w1444 w1444 w1460)
                        )
                        (.mul
                        (.mul_self w1444)
                        (.refl w1460)
                        )
                        )
                        )
                        (.mul
                        (.refl w1461)
                        (.mul
                        (.refl w1445)
                        (.mul
                        (.refl w1458)
                        (.mul
                        (.refl w1444)
                        (.trans
                        (.swap w1444 w1445)
                        (.assoc w1445 w1444 w1462)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1461)
                        (.mul
                        (.refl w1445)
                        (.mul
                        (.refl w1458)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1444 w1445 w1463)
                        )
                        (.mul
                        (.swap w1444 w1445)
                        (.refl w1463)
                        )
                        )
                        (.assoc w1449 w1462 w1463)
                        )
                        (.assoc w1445 w1444 w1464)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1461)
                        (.mul
                        (.refl w1445)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1458 w1445 w1465)
                        )
                        (.mul
                        (.swap w1458 w1445)
                        (.refl w1465)
                        )
                        )
                        (.assoc w1466 w1467 w1465)
                        )
                        (.assoc w1445 w1458 w1468)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1461)
                        (.trans
                        (.symm
                        (.assoc w1445 w1445 w1469)
                        )
                        (.mul
                        (.mul_self w1445)
                        (.refl w1469)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1461)
                        (.mul
                        (.refl w1470)
                        (.mul
                        (.refl w1458)
                        (.mul
                        (.refl w1467)
                        (.mul
                        (.refl w1444)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1462 w1444 w1462)
                        )
                        (.mul
                        (.swap w1462 w1444)
                        (.refl w1462)
                        )
                        )
                        (.assoc w1463 w1471 w1462)
                        )
                        (.assoc w1444 w1462 w1472)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1461)
                      (.mul
                        (.refl w1470)
                        (.mul
                        (.refl w1458)
                        (.mul
                        (.refl w1467)
                        (.trans
                        (.symm
                        (.assoc w1444 w1444 w1473)
                        )
                        (.mul
                        (.mul_self w1444)
                        (.refl w1473)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1461)
                    (.mul
                      (.refl w1470)
                      (.mul
                        (.refl w1458)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1467 w1461 w1473)
                        )
                        (.mul
                        (.swap w1467 w1461)
                        (.refl w1473)
                        )
                        )
                        (.assoc w1474 w1475 w1473)
                        )
                        (.assoc w1461 w1467 w1476)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1461)
                  (.mul
                    (.refl w1470)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1458 w1461 w1477)
                        )
                        (.mul
                        (.swap w1458 w1461)
                        (.refl w1477)
                        )
                        )
                        (.assoc w1478 w1479 w1477)
                      )
                      (.assoc w1461 w1458 w1480)
                    )
                  )
                )
              )
              (.mul
                (.refl w1461)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1470 w1461 w1481)
                      )
                      (.mul
                        (.swap w1470 w1461)
                        (.refl w1481)
                      )
                    )
                    (.assoc w1482 w1483 w1481)
                  )
                  (.assoc w1461 w1470 w1484)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1461 w1461 w1485)
              )
              (.mul
                (.mul_self w1461)
                (.refl w1485)
              )
            )
          )
          (.mul
            (.refl w1486)
            (.mul
              (.refl w1470)
              (.mul
                (.refl w1483)
                (.mul
                  (.refl w1458)
                  (.mul
                    (.refl w1479)
                    (.mul
                      (.refl w1467)
                      (.mul
                        (.refl w1475)
                        (.mul
                        (.refl w1462)
                        (.trans
                        (.swap w1471 w1462)
                        (.assoc w1462 w1471 w1487)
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
          (.refl w1486)
          (.mul
            (.refl w1470)
            (.mul
              (.refl w1483)
              (.mul
                (.refl w1458)
                (.mul
                  (.refl w1479)
                  (.mul
                    (.refl w1467)
                    (.mul
                      (.refl w1475)
                      (.trans
                        (.symm
                        (.assoc w1462 w1462 w1488)
                        )
                        (.mul
                        (.mul_self w1462)
                        (.refl w1488)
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
    (.deep w1497)
  )
)

private def rowFactors27 : List CWord :=
  [ w1446 ]

private theorem rowTrace27_checked : rowTrace27.check = true := by decide

private theorem rowTrace27_sound :
    eval dmModel.val rowTrace27.lhs = eval dmModel.val rowTrace27.rhs :=
  Deriv.sound dmModel rowTrace27 rowTrace27_checked

private theorem rowTrace27_lhs :
    rowTrace27.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors27 := by decide

private theorem rowTrace27_rhs : rowTrace27.rhs = (.one : CWord) := by decide

private theorem rowTrace27_kill : evalList dmModel rowFactors27 = 1 := by
  calc
    evalList dmModel rowFactors27 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors27) :=
      (eval_rightProduct dmModel rowFactors27).symm
    _ = eval dmModel.val rowTrace27.lhs := by rw [rowTrace27_lhs]
    _ = eval dmModel.val rowTrace27.rhs := rowTrace27_sound
    _ = 1 := by rw [rowTrace27_rhs]; rfl

/- Row 28: source relation 3183, shape `restrict`. -/
def rowTrace28 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.sq
                  (.sq
                    (.refl w1)
                  )
                )
              )
              (.refl w0)
            )
            (.sq
              (.comm
                (.sq
                  (.sq
                    (.refl w1)
                  )
                )
                (.refl w0)
              )
            )
          )
          (.deep w1499)
        )
        (.mul_one w1503)
      )
      (.trans
        (.mul
          (.refl w1501)
          (.refl w1502)
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.sq
                  (.sq
                    (.sq
                      (.refl w1)
                    )
                  )
                )
                (.refl w0)
              )
              (.symm
                (.inv_comm w0 w1500)
              )
            )
            (.trans
              (.inv
                (.comm
                  (.refl w0)
                  (.sq
                    (.sq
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
                        (.mul_one w1505)
                        )
                        (.mul
                        (.refl w1505)
                        (.symm
                        (.deep w1506)
                        )
                        )
                      )
                      (.mul
                        (.refl w1505)
                        (.symm
                        (.mul_self w1504)
                        )
                      )
                    )
                    (.symm
                      (.assoc w1505 w1504 w1504)
                    )
                  )
                  (.mul
                    (.inv_mul w1504)
                    (.refl w1504)
                  )
                )
                (.one_mul w1504)
              )
            )
          )
          (.trans
            (.trans
              (.sq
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
              )
              (.symm
                (.inv_sq w273)
              )
            )
            (.trans
              (.inv
                (.sq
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
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.mul_one w1508)
                        )
                        (.mul
                        (.refl w1508)
                        (.symm
                        (.deep w1509)
                        )
                        )
                      )
                      (.mul
                        (.refl w1508)
                        (.symm
                        (.mul_self w1507)
                        )
                      )
                    )
                    (.symm
                      (.assoc w1508 w1507 w1507)
                    )
                  )
                  (.mul
                    (.inv_mul w1507)
                    (.refl w1507)
                  )
                )
                (.one_mul w1507)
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
        (.mul
          (.mul
            (.trans
              (.comm
                (.symm
                  (.mul_self w38)
                )
                (.refl w0)
              )
              (.comm_mul_left w38 w38 w0)
            )
            (.symm
              (.mul_self w1498)
            )
          )
          (.refl w1499)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w1498)
                      (.refl w1499)
                    )
                    (.refl w1498)
                  )
                  (.trans
                    (.assoc w1498 w1499 w1498)
                    (.mul
                      (.refl w1498)
                      (.refl w1510)
                    )
                  )
                )
                (.mul
                  (.refl w1498)
                  (.refl w1498)
                )
              )
              (.trans
                (.assoc w1498 w1510 w1511)
                (.mul
                  (.refl w1498)
                  (.trans
                    (.assoc w1499 w1498 w1511)
                    (.mul
                      (.refl w1499)
                      (.refl w1512)
                    )
                  )
                )
              )
            )
            (.refl w1499)
          )
          (.trans
            (.assoc w1498 w1513 w1499)
            (.mul
              (.refl w1498)
              (.trans
                (.assoc w1499 w1512 w1499)
                (.mul
                  (.refl w1499)
                  (.trans
                    (.assoc w1498 w1511 w1499)
                    (.mul
                      (.refl w1498)
                      (.trans
                        (.assoc w1498 w1498 w1499)
                        (.mul
                        (.refl w1498)
                        (.refl w1514)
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
                        (.refl w1518)
                        (.mul
                        (.refl w1498)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1499 w1498 w1515)
                        )
                        (.mul
                        (.swap w1499 w1498)
                        (.refl w1515)
                        )
                        )
                        (.assoc w1514 w1519 w1515)
                        )
                        (.assoc w1498 w1499 w1520)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w1498 w1498 w1521)
                        )
                        (.mul
                        (.mul_self w1498)
                        (.refl w1521)
                        )
                        )
                        )
                        (.mul
                        (.refl w1502)
                        (.mul
                        (.refl w1499)
                        (.mul
                        (.refl w1519)
                        (.mul
                        (.refl w1498)
                        (.trans
                        (.swap w1498 w1499)
                        (.assoc w1499 w1498 w1522)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1502)
                        (.mul
                        (.refl w1499)
                        (.mul
                        (.refl w1519)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1498 w1499 w1523)
                        )
                        (.mul
                        (.swap w1498 w1499)
                        (.refl w1523)
                        )
                        )
                        (.assoc w1510 w1522 w1523)
                        )
                        (.assoc w1499 w1498 w1524)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1502)
                        (.mul
                        (.refl w1499)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1519 w1499 w1525)
                        )
                        (.mul
                        (.swap w1519 w1499)
                        (.refl w1525)
                        )
                        )
                        (.assoc w1526 w1527 w1525)
                        )
                        (.assoc w1499 w1519 w1528)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1502)
                        (.trans
                        (.symm
                        (.assoc w1499 w1499 w1529)
                        )
                        (.mul
                        (.mul_self w1499)
                        (.refl w1529)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1502)
                        (.mul
                        (.refl w1530)
                        (.mul
                        (.refl w1519)
                        (.mul
                        (.refl w1527)
                        (.mul
                        (.refl w1498)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1522 w1498 w1522)
                        )
                        (.mul
                        (.swap w1522 w1498)
                        (.refl w1522)
                        )
                        )
                        (.assoc w1523 w1531 w1522)
                        )
                        (.assoc w1498 w1522 w1532)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1502)
                      (.mul
                        (.refl w1530)
                        (.mul
                        (.refl w1519)
                        (.mul
                        (.refl w1527)
                        (.trans
                        (.symm
                        (.assoc w1498 w1498 w1533)
                        )
                        (.mul
                        (.mul_self w1498)
                        (.refl w1533)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1502)
                    (.mul
                      (.refl w1530)
                      (.mul
                        (.refl w1519)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1527 w1502 w1533)
                        )
                        (.mul
                        (.swap w1527 w1502)
                        (.refl w1533)
                        )
                        )
                        (.assoc w1534 w1535 w1533)
                        )
                        (.assoc w1502 w1527 w1536)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1502)
                  (.mul
                    (.refl w1530)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1519 w1502 w1537)
                        )
                        (.mul
                        (.swap w1519 w1502)
                        (.refl w1537)
                        )
                        )
                        (.assoc w1538 w1539 w1537)
                      )
                      (.assoc w1502 w1519 w1540)
                    )
                  )
                )
              )
              (.mul
                (.refl w1502)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1530 w1502 w1541)
                      )
                      (.mul
                        (.swap w1530 w1502)
                        (.refl w1541)
                      )
                    )
                    (.assoc w1542 w1543 w1541)
                  )
                  (.assoc w1502 w1530 w1544)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1502 w1502 w1545)
              )
              (.mul
                (.mul_self w1502)
                (.refl w1545)
              )
            )
          )
          (.mul
            (.refl w1546)
            (.mul
              (.refl w1530)
              (.mul
                (.refl w1543)
                (.mul
                  (.refl w1519)
                  (.mul
                    (.refl w1539)
                    (.mul
                      (.refl w1527)
                      (.mul
                        (.refl w1535)
                        (.mul
                        (.refl w1522)
                        (.trans
                        (.swap w1531 w1522)
                        (.assoc w1522 w1531 w1547)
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
          (.refl w1546)
          (.mul
            (.refl w1530)
            (.mul
              (.refl w1543)
              (.mul
                (.refl w1519)
                (.mul
                  (.refl w1539)
                  (.mul
                    (.refl w1527)
                    (.mul
                      (.refl w1535)
                      (.trans
                        (.symm
                        (.assoc w1522 w1522 w1548)
                        )
                        (.mul
                        (.mul_self w1522)
                        (.refl w1548)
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
    (.deep w1557)
  )
)

private def rowFactors28 : List CWord :=
  [ w1504, w1507 ]

private theorem rowTrace28_checked : rowTrace28.check = true := by decide

private theorem rowTrace28_sound :
    eval dmModel.val rowTrace28.lhs = eval dmModel.val rowTrace28.rhs :=
  Deriv.sound dmModel rowTrace28 rowTrace28_checked

private theorem rowTrace28_lhs :
    rowTrace28.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors28 := by decide

private theorem rowTrace28_rhs : rowTrace28.rhs = (.one : CWord) := by decide

end GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal
