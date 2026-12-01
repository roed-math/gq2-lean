/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using OpenAI Codex
-/
module

public import GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part5
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part1
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part2
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part3
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part4
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part5

@[expose] public section

/-!
Part 6 of 8 of `GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal`,
which documents the whole.  The parts share their private declarations through `import all`.
-/

namespace GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal

open GQ2 GQ2.Roe.Labute
open GQ2.Dyadic.Instances.MpcC6WeightedChecker
open GQ2.Dyadic.Instances.MpcC6WeightedChecker.CWord
open GQ2.Dyadic.Instances.MpcMk
open GQ2.Dyadic.Instances.MpcMkC6

private theorem rowTrace40_kill : evalList dmModel rowFactors40 = 1 := by
  calc
    evalList dmModel rowFactors40 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors40) :=
      (eval_rightProduct dmModel rowFactors40).symm
    _ = eval dmModel.val rowTrace40.lhs := by rw [rowTrace40_lhs]
    _ = eval dmModel.val rowTrace40.rhs := rowTrace40_sound
    _ = 1 := by rw [rowTrace40_rhs]; rfl

/- Row 41: source relation 3686, shape `br(restrict)`. -/
def rowTrace41 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm_mul_left w2107 w46 w30)
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w356 w91 w30)
                  (.mul
                    (.trans
                      (.mul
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
                        (.deep w2174)
                      )
                      (.mul_one w384)
                    )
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
                  )
                )
                (.deep w2176)
              )
              (.mul_one w2177)
            )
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
        )
        (.trans
          (.mul
            (.mul
              (.refl w384)
              (.refl w1342)
            )
            (.refl w297)
          )
          (.trans
            (.assoc w384 w1342 w297)
            (.mul
              (.refl w384)
              (.refl w2178)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w384)
              (.mul
                (.refl w1342)
                (.refl w297)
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
            )
          )
          (.mul
            (.refl w392)
            (.trans
              (.swap w97 w297)
              (.trans
                (.mul
                  (.mul
                    (.refl w297)
                    (.refl w97)
                  )
                  (.deep w2179)
                )
                (.mul_one w2180)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w392 w297 w97)
              )
              (.mul
                (.swap w392 w297)
                (.refl w97)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w297)
                    (.refl w392)
                  )
                  (.deep w2181)
                )
                (.mul_one w2182)
              )
              (.refl w97)
            )
          )
          (.assoc w297 w392 w97)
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
                    (.mul_self w1)
                  )
                  (.refl w2)
                )
                (.comm_mul_left w1 w1 w2)
              )
              (.symm
                (.mul_self w3)
              )
            )
            (.refl w46)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w3)
                        (.refl w46)
                      )
                      (.refl w3)
                    )
                    (.trans
                      (.assoc w3 w46 w3)
                      (.mul
                        (.refl w3)
                        (.refl w2118)
                      )
                    )
                  )
                  (.mul
                    (.refl w3)
                    (.refl w3)
                  )
                )
                (.trans
                  (.assoc w3 w2118 w2119)
                  (.mul
                    (.refl w3)
                    (.trans
                      (.assoc w46 w3 w2119)
                      (.mul
                        (.refl w46)
                        (.refl w2120)
                      )
                    )
                  )
                )
              )
              (.refl w46)
            )
            (.trans
              (.assoc w3 w2121 w46)
              (.mul
                (.refl w3)
                (.trans
                  (.assoc w46 w2120 w46)
                  (.mul
                    (.refl w46)
                    (.trans
                      (.assoc w3 w2119 w46)
                      (.mul
                        (.refl w3)
                        (.trans
                        (.assoc w3 w3 w46)
                        (.mul
                        (.refl w3)
                        (.refl w2122)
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
                        (.refl w2126)
                        (.mul
                        (.refl w3)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w46 w3 w2123)
                        )
                        (.mul
                        (.swap w46 w3)
                        (.refl w2123)
                        )
                        )
                        (.assoc w2122 w49 w2123)
                        )
                        (.assoc w3 w46 w2127)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w3 w3 w2128)
                        )
                        (.mul
                        (.mul_self w3)
                        (.refl w2128)
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.mul
                        (.refl w46)
                        (.mul
                        (.refl w49)
                        (.mul
                        (.refl w3)
                        (.trans
                        (.swap w3 w46)
                        (.assoc w46 w3 w52)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.mul
                        (.refl w46)
                        (.mul
                        (.refl w49)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3 w46 w2129)
                        )
                        (.mul
                        (.swap w3 w46)
                        (.refl w2129)
                        )
                        )
                        (.assoc w2118 w52 w2129)
                        )
                        (.assoc w46 w3 w2130)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.mul
                        (.refl w46)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w49 w46 w2131)
                        )
                        (.mul
                        (.swap w49 w46)
                        (.refl w2131)
                        )
                        )
                        (.assoc w2132 w2133 w2131)
                        )
                        (.assoc w46 w49 w2134)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.trans
                        (.symm
                        (.assoc w46 w46 w2135)
                        )
                        (.mul
                        (.mul_self w46)
                        (.refl w2135)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.mul
                        (.refl w161)
                        (.mul
                        (.refl w49)
                        (.mul
                        (.refl w2133)
                        (.mul
                        (.refl w3)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w52 w3 w52)
                        )
                        (.mul
                        (.swap w52 w3)
                        (.refl w52)
                        )
                        )
                        (.assoc w2129 w2136 w52)
                        )
                        (.assoc w3 w52 w2137)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w91)
                        (.mul
                        (.refl w161)
                        (.mul
                        (.refl w49)
                        (.mul
                        (.refl w2133)
                        (.trans
                        (.symm
                        (.assoc w3 w3 w2138)
                        )
                        (.mul
                        (.mul_self w3)
                        (.refl w2138)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w91)
                      (.mul
                        (.refl w161)
                        (.mul
                        (.refl w49)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2133 w91 w2138)
                        )
                        (.mul
                        (.swap w2133 w91)
                        (.refl w2138)
                        )
                        )
                        (.assoc w2139 w2140 w2138)
                        )
                        (.assoc w91 w2133 w2141)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w91)
                    (.mul
                      (.refl w161)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w49 w91 w2142)
                        )
                        (.mul
                        (.swap w49 w91)
                        (.refl w2142)
                        )
                        )
                        (.assoc w2143 w2144 w2142)
                        )
                        (.assoc w91 w49 w2145)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w91)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w161 w91 w2146)
                        )
                        (.mul
                        (.swap w161 w91)
                        (.refl w2146)
                        )
                      )
                      (.assoc w2147 w2148 w2146)
                    )
                    (.assoc w91 w161 w2149)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w91 w91 w2150)
                )
                (.mul
                  (.mul_self w91)
                  (.refl w2150)
                )
              )
            )
            (.mul
              (.refl w2151)
              (.mul
                (.refl w161)
                (.mul
                  (.refl w2148)
                  (.mul
                    (.refl w49)
                    (.mul
                      (.refl w2144)
                      (.mul
                        (.refl w2133)
                        (.mul
                        (.refl w2140)
                        (.mul
                        (.refl w52)
                        (.trans
                        (.swap w2136 w52)
                        (.assoc w52 w2136 w2152)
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
            (.refl w2151)
            (.mul
              (.refl w161)
              (.mul
                (.refl w2148)
                (.mul
                  (.refl w49)
                  (.mul
                    (.refl w2144)
                    (.mul
                      (.refl w2133)
                      (.mul
                        (.refl w2140)
                        (.trans
                        (.symm
                        (.assoc w52 w52 w2153)
                        )
                        (.mul
                        (.mul_self w52)
                        (.refl w2153)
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
      (.refl w30)
    )
    (.deep w2183)
  )
)

private def rowFactors41 : List CWord :=
  [ w297, w392, w97 ]

private theorem rowTrace41_checked : rowTrace41.check = true := by decide

private theorem rowTrace41_sound :
    eval dmModel.val rowTrace41.lhs = eval dmModel.val rowTrace41.rhs :=
  Deriv.sound dmModel rowTrace41 rowTrace41_checked

private theorem rowTrace41_lhs :
    rowTrace41.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors41 := by decide

private theorem rowTrace41_rhs : rowTrace41.rhs = (.one : CWord) := by decide

private theorem rowTrace41_kill : evalList dmModel rowFactors41 = 1 := by
  calc
    evalList dmModel rowFactors41 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors41) :=
      (eval_rightProduct dmModel rowFactors41).symm
    _ = eval dmModel.val rowTrace41.lhs := by rw [rowTrace41_lhs]
    _ = eval dmModel.val rowTrace41.rhs := rowTrace41_sound
    _ = 1 := by rw [rowTrace41_rhs]; rfl

/- Row 42: source relation 3687, shape `br(restrict)`. -/
def rowTrace42 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm_mul_left w2107 w46 w37)
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w356 w91 w37)
                  (.mul
                    (.trans
                      (.mul
                        (.comm
                        (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.refl w2)
                        )
                        (.sq
                        (.refl w1)
                        )
                        )
                        (.deep w2185)
                      )
                      (.mul_one w2184)
                    )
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
                  )
                )
                (.deep w2187)
              )
              (.mul_one w2188)
            )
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
        )
        (.trans
          (.mul
            (.mul
              (.refl w2184)
              (.refl w1394)
            )
            (.refl w553)
          )
          (.trans
            (.assoc w2184 w1394 w553)
            (.mul
              (.refl w2184)
              (.refl w2189)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w2184)
              (.mul
                (.refl w1394)
                (.refl w553)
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
                        (.refl w2)
                      )
                      (.symm
                        (.inv_comm w2 w37)
                      )
                    )
                    (.sq
                      (.refl w1)
                    )
                  )
                  (.comm_inv_left w84 w37)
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
                        (.mul_one w87)
                        )
                        (.mul
                        (.refl w87)
                        (.symm
                        (.deep w88)
                        )
                        )
                        )
                        (.mul
                        (.refl w87)
                        (.symm
                        (.mul_self w86)
                        )
                        )
                        )
                        (.symm
                        (.assoc w87 w86 w86)
                        )
                        )
                        (.mul
                        (.inv_mul w86)
                        (.refl w86)
                        )
                        )
                        (.one_mul w86)
                      )
                    )
                    (.deep w89)
                  )
                  (.mul_one w86)
                )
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
            )
          )
          (.mul
            (.refl w86)
            (.trans
              (.swap w1394 w553)
              (.trans
                (.mul
                  (.mul
                    (.refl w553)
                    (.refl w1394)
                  )
                  (.deep w2190)
                )
                (.mul_one w2191)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w86 w553 w1394)
              )
              (.mul
                (.swap w86 w553)
                (.refl w1394)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w553)
                    (.refl w86)
                  )
                  (.deep w2192)
                )
                (.mul_one w2193)
              )
              (.refl w1394)
            )
          )
          (.assoc w553 w86 w1394)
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
                    (.mul_self w1)
                  )
                  (.refl w2)
                )
                (.comm_mul_left w1 w1 w2)
              )
              (.symm
                (.mul_self w3)
              )
            )
            (.refl w46)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w3)
                        (.refl w46)
                      )
                      (.refl w3)
                    )
                    (.trans
                      (.assoc w3 w46 w3)
                      (.mul
                        (.refl w3)
                        (.refl w2118)
                      )
                    )
                  )
                  (.mul
                    (.refl w3)
                    (.refl w3)
                  )
                )
                (.trans
                  (.assoc w3 w2118 w2119)
                  (.mul
                    (.refl w3)
                    (.trans
                      (.assoc w46 w3 w2119)
                      (.mul
                        (.refl w46)
                        (.refl w2120)
                      )
                    )
                  )
                )
              )
              (.refl w46)
            )
            (.trans
              (.assoc w3 w2121 w46)
              (.mul
                (.refl w3)
                (.trans
                  (.assoc w46 w2120 w46)
                  (.mul
                    (.refl w46)
                    (.trans
                      (.assoc w3 w2119 w46)
                      (.mul
                        (.refl w3)
                        (.trans
                        (.assoc w3 w3 w46)
                        (.mul
                        (.refl w3)
                        (.refl w2122)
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
                        (.refl w2126)
                        (.mul
                        (.refl w3)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w46 w3 w2123)
                        )
                        (.mul
                        (.swap w46 w3)
                        (.refl w2123)
                        )
                        )
                        (.assoc w2122 w49 w2123)
                        )
                        (.assoc w3 w46 w2127)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w3 w3 w2128)
                        )
                        (.mul
                        (.mul_self w3)
                        (.refl w2128)
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.mul
                        (.refl w46)
                        (.mul
                        (.refl w49)
                        (.mul
                        (.refl w3)
                        (.trans
                        (.swap w3 w46)
                        (.assoc w46 w3 w52)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.mul
                        (.refl w46)
                        (.mul
                        (.refl w49)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3 w46 w2129)
                        )
                        (.mul
                        (.swap w3 w46)
                        (.refl w2129)
                        )
                        )
                        (.assoc w2118 w52 w2129)
                        )
                        (.assoc w46 w3 w2130)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.mul
                        (.refl w46)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w49 w46 w2131)
                        )
                        (.mul
                        (.swap w49 w46)
                        (.refl w2131)
                        )
                        )
                        (.assoc w2132 w2133 w2131)
                        )
                        (.assoc w46 w49 w2134)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.trans
                        (.symm
                        (.assoc w46 w46 w2135)
                        )
                        (.mul
                        (.mul_self w46)
                        (.refl w2135)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.mul
                        (.refl w161)
                        (.mul
                        (.refl w49)
                        (.mul
                        (.refl w2133)
                        (.mul
                        (.refl w3)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w52 w3 w52)
                        )
                        (.mul
                        (.swap w52 w3)
                        (.refl w52)
                        )
                        )
                        (.assoc w2129 w2136 w52)
                        )
                        (.assoc w3 w52 w2137)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w91)
                        (.mul
                        (.refl w161)
                        (.mul
                        (.refl w49)
                        (.mul
                        (.refl w2133)
                        (.trans
                        (.symm
                        (.assoc w3 w3 w2138)
                        )
                        (.mul
                        (.mul_self w3)
                        (.refl w2138)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w91)
                      (.mul
                        (.refl w161)
                        (.mul
                        (.refl w49)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2133 w91 w2138)
                        )
                        (.mul
                        (.swap w2133 w91)
                        (.refl w2138)
                        )
                        )
                        (.assoc w2139 w2140 w2138)
                        )
                        (.assoc w91 w2133 w2141)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w91)
                    (.mul
                      (.refl w161)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w49 w91 w2142)
                        )
                        (.mul
                        (.swap w49 w91)
                        (.refl w2142)
                        )
                        )
                        (.assoc w2143 w2144 w2142)
                        )
                        (.assoc w91 w49 w2145)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w91)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w161 w91 w2146)
                        )
                        (.mul
                        (.swap w161 w91)
                        (.refl w2146)
                        )
                      )
                      (.assoc w2147 w2148 w2146)
                    )
                    (.assoc w91 w161 w2149)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w91 w91 w2150)
                )
                (.mul
                  (.mul_self w91)
                  (.refl w2150)
                )
              )
            )
            (.mul
              (.refl w2151)
              (.mul
                (.refl w161)
                (.mul
                  (.refl w2148)
                  (.mul
                    (.refl w49)
                    (.mul
                      (.refl w2144)
                      (.mul
                        (.refl w2133)
                        (.mul
                        (.refl w2140)
                        (.mul
                        (.refl w52)
                        (.trans
                        (.swap w2136 w52)
                        (.assoc w52 w2136 w2152)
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
            (.refl w2151)
            (.mul
              (.refl w161)
              (.mul
                (.refl w2148)
                (.mul
                  (.refl w49)
                  (.mul
                    (.refl w2144)
                    (.mul
                      (.refl w2133)
                      (.mul
                        (.refl w2140)
                        (.trans
                        (.symm
                        (.assoc w52 w52 w2153)
                        )
                        (.mul
                        (.mul_self w52)
                        (.refl w2153)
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
      (.refl w37)
    )
    (.deep w2194)
  )
)

private def rowFactors42 : List CWord :=
  [ w553, w86, w1394 ]

private theorem rowTrace42_checked : rowTrace42.check = true := by decide

private theorem rowTrace42_sound :
    eval dmModel.val rowTrace42.lhs = eval dmModel.val rowTrace42.rhs :=
  Deriv.sound dmModel rowTrace42 rowTrace42_checked

private theorem rowTrace42_lhs :
    rowTrace42.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors42 := by decide

private theorem rowTrace42_rhs : rowTrace42.rhs = (.one : CWord) := by decide

private theorem rowTrace42_kill : evalList dmModel rowFactors42 = 1 := by
  calc
    evalList dmModel rowFactors42 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors42) :=
      (eval_rightProduct dmModel rowFactors42).symm
    _ = eval dmModel.val rowTrace42.lhs := by rw [rowTrace42_lhs]
    _ = eval dmModel.val rowTrace42.rhs := rowTrace42_sound
    _ = 1 := by rw [rowTrace42_rhs]; rfl

/- Row 43: source relation 3689, shape `br(restrict)`. -/
def rowTrace43 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm_mul_left w2107 w46 w3)
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w356 w91 w3)
                  (.mul
                    (.trans
                      (.mul
                        (.comm
                        (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.refl w2)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.deep w2196)
                      )
                      (.mul_one w2195)
                    )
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
                  )
                )
                (.deep w2198)
              )
              (.mul_one w2199)
            )
            (.comm
              (.comm
                (.comm
                  (.refl w1)
                  (.refl w2)
                )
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
          (.mul
            (.mul
              (.refl w2195)
              (.refl w1443)
            )
            (.refl w49)
          )
          (.trans
            (.assoc w2195 w1443 w49)
            (.mul
              (.refl w2195)
              (.refl w2200)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w2195)
              (.mul
                (.refl w1443)
                (.refl w49)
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
                        (.refl w2)
                      )
                      (.symm
                        (.inv_comm w2 w37)
                      )
                    )
                    (.comm
                      (.refl w1)
                      (.refl w2)
                    )
                  )
                  (.symm
                    (.inv_comm w3 w85)
                  )
                )
                (.trans
                  (.inv
                    (.trans
                      (.trans
                        (.comm
                        (.comm
                        (.refl w1)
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
                        (.comm_inv_right w3 w84)
                      )
                      (.trans
                        (.mul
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
                        (.deep w2201)
                        )
                        (.mul_one w402)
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
                (.comm
                  (.comm
                    (.comm
                      (.refl w1)
                      (.refl w2)
                    )
                    (.refl w1)
                  )
                  (.comm
                    (.refl w1)
                    (.refl w2)
                  )
                )
              )
            )
          )
          (.mul
            (.refl w402)
            (.trans
              (.swap w1446 w49)
              (.trans
                (.mul
                  (.mul
                    (.refl w49)
                    (.refl w1446)
                  )
                  (.deep w2202)
                )
                (.mul_one w2203)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w402 w49 w1446)
              )
              (.mul
                (.swap w402 w49)
                (.refl w1446)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w49)
                    (.refl w402)
                  )
                  (.deep w2204)
                )
                (.mul_one w2205)
              )
              (.refl w1446)
            )
          )
          (.assoc w49 w402 w1446)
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
                    (.mul_self w1)
                  )
                  (.refl w2)
                )
                (.comm_mul_left w1 w1 w2)
              )
              (.symm
                (.mul_self w3)
              )
            )
            (.refl w46)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w3)
                        (.refl w46)
                      )
                      (.refl w3)
                    )
                    (.trans
                      (.assoc w3 w46 w3)
                      (.mul
                        (.refl w3)
                        (.refl w2118)
                      )
                    )
                  )
                  (.mul
                    (.refl w3)
                    (.refl w3)
                  )
                )
                (.trans
                  (.assoc w3 w2118 w2119)
                  (.mul
                    (.refl w3)
                    (.trans
                      (.assoc w46 w3 w2119)
                      (.mul
                        (.refl w46)
                        (.refl w2120)
                      )
                    )
                  )
                )
              )
              (.refl w46)
            )
            (.trans
              (.assoc w3 w2121 w46)
              (.mul
                (.refl w3)
                (.trans
                  (.assoc w46 w2120 w46)
                  (.mul
                    (.refl w46)
                    (.trans
                      (.assoc w3 w2119 w46)
                      (.mul
                        (.refl w3)
                        (.trans
                        (.assoc w3 w3 w46)
                        (.mul
                        (.refl w3)
                        (.refl w2122)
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
                        (.refl w2126)
                        (.mul
                        (.refl w3)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w46 w3 w2123)
                        )
                        (.mul
                        (.swap w46 w3)
                        (.refl w2123)
                        )
                        )
                        (.assoc w2122 w49 w2123)
                        )
                        (.assoc w3 w46 w2127)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w3 w3 w2128)
                        )
                        (.mul
                        (.mul_self w3)
                        (.refl w2128)
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.mul
                        (.refl w46)
                        (.mul
                        (.refl w49)
                        (.mul
                        (.refl w3)
                        (.trans
                        (.swap w3 w46)
                        (.assoc w46 w3 w52)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.mul
                        (.refl w46)
                        (.mul
                        (.refl w49)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w3 w46 w2129)
                        )
                        (.mul
                        (.swap w3 w46)
                        (.refl w2129)
                        )
                        )
                        (.assoc w2118 w52 w2129)
                        )
                        (.assoc w46 w3 w2130)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.mul
                        (.refl w46)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w49 w46 w2131)
                        )
                        (.mul
                        (.swap w49 w46)
                        (.refl w2131)
                        )
                        )
                        (.assoc w2132 w2133 w2131)
                        )
                        (.assoc w46 w49 w2134)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.trans
                        (.symm
                        (.assoc w46 w46 w2135)
                        )
                        (.mul
                        (.mul_self w46)
                        (.refl w2135)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w91)
                        (.mul
                        (.refl w161)
                        (.mul
                        (.refl w49)
                        (.mul
                        (.refl w2133)
                        (.mul
                        (.refl w3)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w52 w3 w52)
                        )
                        (.mul
                        (.swap w52 w3)
                        (.refl w52)
                        )
                        )
                        (.assoc w2129 w2136 w52)
                        )
                        (.assoc w3 w52 w2137)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w91)
                        (.mul
                        (.refl w161)
                        (.mul
                        (.refl w49)
                        (.mul
                        (.refl w2133)
                        (.trans
                        (.symm
                        (.assoc w3 w3 w2138)
                        )
                        (.mul
                        (.mul_self w3)
                        (.refl w2138)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w91)
                      (.mul
                        (.refl w161)
                        (.mul
                        (.refl w49)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2133 w91 w2138)
                        )
                        (.mul
                        (.swap w2133 w91)
                        (.refl w2138)
                        )
                        )
                        (.assoc w2139 w2140 w2138)
                        )
                        (.assoc w91 w2133 w2141)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w91)
                    (.mul
                      (.refl w161)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w49 w91 w2142)
                        )
                        (.mul
                        (.swap w49 w91)
                        (.refl w2142)
                        )
                        )
                        (.assoc w2143 w2144 w2142)
                        )
                        (.assoc w91 w49 w2145)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w91)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w161 w91 w2146)
                        )
                        (.mul
                        (.swap w161 w91)
                        (.refl w2146)
                        )
                      )
                      (.assoc w2147 w2148 w2146)
                    )
                    (.assoc w91 w161 w2149)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w91 w91 w2150)
                )
                (.mul
                  (.mul_self w91)
                  (.refl w2150)
                )
              )
            )
            (.mul
              (.refl w2151)
              (.mul
                (.refl w161)
                (.mul
                  (.refl w2148)
                  (.mul
                    (.refl w49)
                    (.mul
                      (.refl w2144)
                      (.mul
                        (.refl w2133)
                        (.mul
                        (.refl w2140)
                        (.mul
                        (.refl w52)
                        (.trans
                        (.swap w2136 w52)
                        (.assoc w52 w2136 w2152)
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
            (.refl w2151)
            (.mul
              (.refl w161)
              (.mul
                (.refl w2148)
                (.mul
                  (.refl w49)
                  (.mul
                    (.refl w2144)
                    (.mul
                      (.refl w2133)
                      (.mul
                        (.refl w2140)
                        (.trans
                        (.symm
                        (.assoc w52 w52 w2153)
                        )
                        (.mul
                        (.mul_self w52)
                        (.refl w2153)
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
      (.refl w3)
    )
    (.deep w2206)
  )
)

private def rowFactors43 : List CWord :=
  [ w49, w402, w1446 ]

private theorem rowTrace43_checked : rowTrace43.check = true := by decide

private theorem rowTrace43_sound :
    eval dmModel.val rowTrace43.lhs = eval dmModel.val rowTrace43.rhs :=
  Deriv.sound dmModel rowTrace43 rowTrace43_checked

private theorem rowTrace43_lhs :
    rowTrace43.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors43 := by decide

private theorem rowTrace43_rhs : rowTrace43.rhs = (.one : CWord) := by decide

private theorem rowTrace43_kill : evalList dmModel rowFactors43 = 1 := by
  calc
    evalList dmModel rowFactors43 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors43) :=
      (eval_rightProduct dmModel rowFactors43).symm
    _ = eval dmModel.val rowTrace43.lhs := by rw [rowTrace43_lhs]
    _ = eval dmModel.val rowTrace43.rhs := rowTrace43_sound
    _ = 1 := by rw [rowTrace43_rhs]; rfl

/- Row 44: source relation 5253, shape `br(restrict)`. -/
def rowTrace44 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm_mul_left w2209 w2210 w1)
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w331 w2208 w1)
                  (.mul
                    (.trans
                      (.mul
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
                        (.deep w2211)
                      )
                      (.mul_one w332)
                    )
                    (.comm
                      (.sq
                        (.comm
                        (.refl w83)
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                      )
                      (.refl w1)
                    )
                  )
                )
                (.deep w2213)
              )
              (.mul_one w2215)
            )
            (.comm
              (.comm
                (.comm
                  (.refl w83)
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
        )
        (.trans
          (.mul
            (.mul
              (.refl w332)
              (.refl w2214)
            )
            (.refl w2216)
          )
          (.trans
            (.assoc w332 w2214 w2216)
            (.mul
              (.refl w332)
              (.refl w2217)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w332)
              (.mul
                (.refl w2214)
                (.refl w2216)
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
              (.mul
                (.trans
                  (.trans
                    (.comm
                      (.trans
                        (.sq
                        (.trans
                        (.comm
                        (.refl w83)
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        (.symm
                        (.inv_comm w155 w83)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w165)
                        )
                      )
                      (.refl w1)
                    )
                    (.symm
                      (.inv_comm w1 w2219)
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
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w83)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w1 w2218)
                        )
                        (.trans
                        (.mul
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
                        (.deep w2223)
                        )
                        (.mul_one w2220)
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
                (.trans
                  (.trans
                    (.comm
                      (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.comm
                        (.refl w83)
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        (.symm
                        (.inv_comm w155 w83)
                        )
                        )
                        (.refl w83)
                        )
                        (.symm
                        (.inv_comm w83 w1956)
                        )
                        )
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w83)
                        (.inv
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w83)
                        )
                        )
                        )
                        (.comm_inv_right w83 w165)
                        )
                        (.trans
                        (.mul
                        (.inv
                        (.trans
                        (.comm
                        (.refl w83)
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.refl w83)
                        )
                        )
                        (.symm
                        (.inv_comm w165 w83)
                        )
                        )
                        )
                        (.deep w2226)
                        )
                        (.mul_one w2228)
                        )
                        )
                        )
                      )
                      (.refl w1)
                    )
                    (.symm
                      (.inv_comm w1 w2229)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.inv
                        (.inv
                        (.inv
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
                        )
                        )
                        )
                        )
                        (.comm_inv_right w1 w2228)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.inv
                        (.inv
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
                        )
                        )
                        )
                        (.comm_inv_right w1 w2227)
                        )
                        (.trans
                        (.mul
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
                        (.refl w83)
                        )
                        (.refl w83)
                        )
                        )
                        )
                        (.comm_inv_right w1 w256)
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
                        (.refl w83)
                        )
                        (.refl w83)
                        )
                        )
                        (.symm
                        (.inv_comm w256 w1)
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
                        (.refl w83)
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
                        (.mul_one w2230)
                        )
                        (.mul
                        (.refl w2230)
                        (.symm
                        (.deep w2231)
                        )
                        )
                        )
                        (.mul
                        (.refl w2230)
                        (.symm
                        (.mul_self w257)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2230 w257 w257)
                        )
                        )
                        (.mul
                        (.inv_mul w257)
                        (.refl w257)
                        )
                        )
                        (.one_mul w257)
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
                        (.mul_one w2230)
                        )
                        (.mul
                        (.refl w2230)
                        (.symm
                        (.deep w2231)
                        )
                        )
                        )
                        (.mul
                        (.refl w2230)
                        (.symm
                        (.mul_self w257)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2230 w257 w257)
                        )
                        )
                        (.mul
                        (.inv_mul w257)
                        (.refl w257)
                        )
                        )
                        (.one_mul w257)
                        )
                        )
                        (.deep w2234)
                        )
                        (.mul_one w257)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2230)
                        )
                        (.mul
                        (.refl w2230)
                        (.symm
                        (.deep w2231)
                        )
                        )
                        )
                        (.mul
                        (.refl w2230)
                        (.symm
                        (.mul_self w257)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2230 w257 w257)
                        )
                        )
                        (.mul
                        (.inv_mul w257)
                        (.refl w257)
                        )
                        )
                        (.one_mul w257)
                        )
                        )
                        (.deep w2237)
                        )
                        (.mul_one w257)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2230)
                        )
                        (.mul
                        (.refl w2230)
                        (.symm
                        (.deep w2231)
                        )
                        )
                        )
                        (.mul
                        (.refl w2230)
                        (.symm
                        (.mul_self w257)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2230 w257 w257)
                        )
                        )
                        (.mul
                        (.inv_mul w257)
                        (.refl w257)
                        )
                        )
                        (.one_mul w257)
                        )
                        )
                        (.deep w2240)
                        )
                        (.mul_one w257)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2230)
                        )
                        (.mul
                        (.refl w2230)
                        (.symm
                        (.deep w2231)
                        )
                        )
                        )
                        (.mul
                        (.refl w2230)
                        (.symm
                        (.mul_self w257)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2230 w257 w257)
                        )
                        )
                        (.mul
                        (.inv_mul w257)
                        (.refl w257)
                        )
                      )
                      (.one_mul w257)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w340)
            (.trans
              (.swap w2220 w257)
              (.trans
                (.mul
                  (.mul
                    (.refl w257)
                    (.refl w2220)
                  )
                  (.deep w2241)
                )
                (.mul_one w2242)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w340 w257 w2220)
              )
              (.mul
                (.swap w340 w257)
                (.refl w2220)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w257)
                    (.refl w340)
                  )
                  (.deep w2243)
                )
                (.mul_one w2244)
              )
              (.refl w2220)
            )
          )
          (.assoc w257 w340 w2220)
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
                    (.mul_self w83)
                  )
                  (.refl w155)
                )
                (.comm_mul_left w83 w83 w155)
              )
              (.symm
                (.mul_self w2207)
              )
            )
            (.refl w2210)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w2207)
                        (.refl w2210)
                      )
                      (.refl w2207)
                    )
                    (.trans
                      (.assoc w2207 w2210 w2207)
                      (.mul
                        (.refl w2207)
                        (.refl w2245)
                      )
                    )
                  )
                  (.mul
                    (.refl w2207)
                    (.refl w2207)
                  )
                )
                (.trans
                  (.assoc w2207 w2245 w2246)
                  (.mul
                    (.refl w2207)
                    (.trans
                      (.assoc w2210 w2207 w2246)
                      (.mul
                        (.refl w2210)
                        (.refl w2247)
                      )
                    )
                  )
                )
              )
              (.refl w2210)
            )
            (.trans
              (.assoc w2207 w2248 w2210)
              (.mul
                (.refl w2207)
                (.trans
                  (.assoc w2210 w2247 w2210)
                  (.mul
                    (.refl w2210)
                    (.trans
                      (.assoc w2207 w2246 w2210)
                      (.mul
                        (.refl w2207)
                        (.trans
                        (.assoc w2207 w2207 w2210)
                        (.mul
                        (.refl w2207)
                        (.refl w2249)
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
                        (.refl w2253)
                        (.mul
                        (.refl w2207)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2210 w2207 w2250)
                        )
                        (.mul
                        (.swap w2210 w2207)
                        (.refl w2250)
                        )
                        )
                        (.assoc w2249 w2254 w2250)
                        )
                        (.assoc w2207 w2210 w2255)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w2207 w2207 w2256)
                        )
                        (.mul
                        (.mul_self w2207)
                        (.refl w2256)
                        )
                        )
                        )
                        (.mul
                        (.refl w2208)
                        (.mul
                        (.refl w2210)
                        (.mul
                        (.refl w2254)
                        (.mul
                        (.refl w2207)
                        (.trans
                        (.swap w2207 w2210)
                        (.assoc w2210 w2207 w2257)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2208)
                        (.mul
                        (.refl w2210)
                        (.mul
                        (.refl w2254)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2207 w2210 w2258)
                        )
                        (.mul
                        (.swap w2207 w2210)
                        (.refl w2258)
                        )
                        )
                        (.assoc w2245 w2257 w2258)
                        )
                        (.assoc w2210 w2207 w2259)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2208)
                        (.mul
                        (.refl w2210)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2254 w2210 w2260)
                        )
                        (.mul
                        (.swap w2254 w2210)
                        (.refl w2260)
                        )
                        )
                        (.assoc w2261 w2262 w2260)
                        )
                        (.assoc w2210 w2254 w2263)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2208)
                        (.trans
                        (.symm
                        (.assoc w2210 w2210 w2264)
                        )
                        (.mul
                        (.mul_self w2210)
                        (.refl w2264)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2208)
                        (.mul
                        (.refl w2265)
                        (.mul
                        (.refl w2254)
                        (.mul
                        (.refl w2262)
                        (.mul
                        (.refl w2207)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2257 w2207 w2257)
                        )
                        (.mul
                        (.swap w2257 w2207)
                        (.refl w2257)
                        )
                        )
                        (.assoc w2258 w2266 w2257)
                        )
                        (.assoc w2207 w2257 w2267)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w2208)
                        (.mul
                        (.refl w2265)
                        (.mul
                        (.refl w2254)
                        (.mul
                        (.refl w2262)
                        (.trans
                        (.symm
                        (.assoc w2207 w2207 w2268)
                        )
                        (.mul
                        (.mul_self w2207)
                        (.refl w2268)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w2208)
                      (.mul
                        (.refl w2265)
                        (.mul
                        (.refl w2254)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2262 w2208 w2268)
                        )
                        (.mul
                        (.swap w2262 w2208)
                        (.refl w2268)
                        )
                        )
                        (.assoc w2269 w2270 w2268)
                        )
                        (.assoc w2208 w2262 w2271)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w2208)
                    (.mul
                      (.refl w2265)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2254 w2208 w2272)
                        )
                        (.mul
                        (.swap w2254 w2208)
                        (.refl w2272)
                        )
                        )
                        (.assoc w2273 w2274 w2272)
                        )
                        (.assoc w2208 w2254 w2275)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w2208)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w2265 w2208 w2276)
                        )
                        (.mul
                        (.swap w2265 w2208)
                        (.refl w2276)
                        )
                      )
                      (.assoc w2277 w2278 w2276)
                    )
                    (.assoc w2208 w2265 w2279)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w2208 w2208 w2280)
                )
                (.mul
                  (.mul_self w2208)
                  (.refl w2280)
                )
              )
            )
            (.mul
              (.refl w2281)
              (.mul
                (.refl w2265)
                (.mul
                  (.refl w2278)
                  (.mul
                    (.refl w2254)
                    (.mul
                      (.refl w2274)
                      (.mul
                        (.refl w2262)
                        (.mul
                        (.refl w2270)
                        (.mul
                        (.refl w2257)
                        (.trans
                        (.swap w2266 w2257)
                        (.assoc w2257 w2266 w2282)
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
            (.refl w2281)
            (.mul
              (.refl w2265)
              (.mul
                (.refl w2278)
                (.mul
                  (.refl w2254)
                  (.mul
                    (.refl w2274)
                    (.mul
                      (.refl w2262)
                      (.mul
                        (.refl w2270)
                        (.trans
                        (.symm
                        (.assoc w2257 w2257 w2283)
                        )
                        (.mul
                        (.mul_self w2257)
                        (.refl w2283)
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
    (.deep w2293)
  )
)

private def rowFactors44 : List CWord :=
  [ w257, w340, w2220 ]

private theorem rowTrace44_checked : rowTrace44.check = true := by decide

private theorem rowTrace44_sound :
    eval dmModel.val rowTrace44.lhs = eval dmModel.val rowTrace44.rhs :=
  Deriv.sound dmModel rowTrace44 rowTrace44_checked

private theorem rowTrace44_lhs :
    rowTrace44.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors44 := by decide

private theorem rowTrace44_rhs : rowTrace44.rhs = (.one : CWord) := by decide

private theorem rowTrace44_kill : evalList dmModel rowFactors44 = 1 := by
  calc
    evalList dmModel rowFactors44 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors44) :=
      (eval_rightProduct dmModel rowFactors44).symm
    _ = eval dmModel.val rowTrace44.lhs := by rw [rowTrace44_lhs]
    _ = eval dmModel.val rowTrace44.rhs := rowTrace44_sound
    _ = 1 := by rw [rowTrace44_rhs]; rfl

/- Row 45: source relation 5278, shape `br(restrict)`. -/
def rowTrace45 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm_mul_left w2296 w2297 w2)
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w1007 w2295 w2)
                  (.mul
                    (.trans
                      (.mul
                        (.comm
                        (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        (.refl w2)
                        )
                        (.deep w2299)
                      )
                      (.mul_one w2298)
                    )
                    (.comm
                      (.sq
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                      )
                      (.refl w2)
                    )
                  )
                )
                (.deep w2301)
              )
              (.mul_one w2303)
            )
            (.comm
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
              (.refl w2)
            )
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w2298)
              (.refl w2302)
            )
            (.refl w2304)
          )
          (.trans
            (.assoc w2298 w2302 w2304)
            (.mul
              (.refl w2298)
              (.refl w2305)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w2298)
              (.mul
                (.refl w2302)
                (.refl w2304)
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
                        (.refl w83)
                        (.refl w2)
                        )
                      )
                      (.symm
                        (.inv_comm w90 w37)
                      )
                    )
                    (.refl w2)
                  )
                  (.symm
                    (.inv_comm w2 w2306)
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
                        (.refl w83)
                        (.refl w2)
                        )
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w2 w354)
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
                        (.refl w83)
                        (.refl w2)
                        )
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w354 w2)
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
                        (.mul_one w2307)
                        )
                        (.mul
                        (.refl w2307)
                        (.symm
                        (.deep w2308)
                        )
                        )
                        )
                        (.mul
                        (.refl w2307)
                        (.symm
                        (.mul_self w355)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2307 w355 w355)
                        )
                        )
                        (.mul
                        (.inv_mul w355)
                        (.refl w355)
                        )
                        )
                        (.one_mul w355)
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
                        (.mul_one w2307)
                        )
                        (.mul
                        (.refl w2307)
                        (.symm
                        (.deep w2308)
                        )
                        )
                        )
                        (.mul
                        (.refl w2307)
                        (.symm
                        (.mul_self w355)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2307 w355 w355)
                        )
                        )
                        (.mul
                        (.inv_mul w355)
                        (.refl w355)
                        )
                        )
                        (.one_mul w355)
                        )
                        )
                        (.deep w2311)
                        )
                        (.mul_one w355)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2307)
                        )
                        (.mul
                        (.refl w2307)
                        (.symm
                        (.deep w2308)
                        )
                        )
                        )
                        (.mul
                        (.refl w2307)
                        (.symm
                        (.mul_self w355)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2307 w355 w355)
                        )
                      )
                      (.mul
                        (.inv_mul w355)
                        (.refl w355)
                      )
                    )
                    (.one_mul w355)
                  )
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.comm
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
                      (.refl w2)
                    )
                    (.symm
                      (.inv_comm w2 w2312)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.refl w2)
                        (.inv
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
                        (.comm_inv_right w2 w1832)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.comm
                        (.refl w2)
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
                        (.mul_one w1837)
                        )
                        (.mul
                        (.refl w1837)
                        (.symm
                        (.deep w1838)
                        )
                        )
                        )
                        (.mul
                        (.refl w1837)
                        (.symm
                        (.mul_self w1836)
                        )
                        )
                        )
                        (.symm
                        (.assoc w1837 w1836 w1836)
                        )
                        )
                        (.mul
                        (.inv_mul w1836)
                        (.refl w1836)
                        )
                        )
                        (.one_mul w1836)
                        )
                        )
                        (.deep w2313)
                        )
                        (.mul_one w1836)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w1837)
                        )
                        (.mul
                        (.refl w1837)
                        (.symm
                        (.deep w1838)
                        )
                        )
                        )
                        (.mul
                        (.refl w1837)
                        (.symm
                        (.mul_self w1836)
                        )
                        )
                        )
                        (.symm
                        (.assoc w1837 w1836 w1836)
                        )
                        )
                        (.mul
                        (.inv_mul w1836)
                        (.refl w1836)
                        )
                      )
                      (.one_mul w1836)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.comm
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
                      (.refl w2)
                    )
                    (.symm
                      (.inv_comm w2 w2321)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.refl w2)
                        (.inv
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
                        )
                        (.comm_inv_right w2 w2320)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w2)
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
                        (.comm_inv_right w2 w2319)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w2)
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
                        (.comm_inv_right w2 w2318)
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
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w2318 w2)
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
                        (.refl w1)
                        )
                        (.refl w1)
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
                        (.mul_one w2323)
                        )
                        (.mul
                        (.refl w2323)
                        (.symm
                        (.deep w2324)
                        )
                        )
                        )
                        (.mul
                        (.refl w2323)
                        (.symm
                        (.mul_self w2322)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2323 w2322 w2322)
                        )
                        )
                        (.mul
                        (.inv_mul w2322)
                        (.refl w2322)
                        )
                        )
                        (.one_mul w2322)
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
                        (.mul_one w2323)
                        )
                        (.mul
                        (.refl w2323)
                        (.symm
                        (.deep w2324)
                        )
                        )
                        )
                        (.mul
                        (.refl w2323)
                        (.symm
                        (.mul_self w2322)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2323 w2322 w2322)
                        )
                        )
                        (.mul
                        (.inv_mul w2322)
                        (.refl w2322)
                        )
                        )
                        (.one_mul w2322)
                        )
                        )
                        (.deep w2327)
                        )
                        (.mul_one w2322)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2323)
                        )
                        (.mul
                        (.refl w2323)
                        (.symm
                        (.deep w2324)
                        )
                        )
                        )
                        (.mul
                        (.refl w2323)
                        (.symm
                        (.mul_self w2322)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2323 w2322 w2322)
                        )
                        )
                        (.mul
                        (.inv_mul w2322)
                        (.refl w2322)
                        )
                        )
                        (.one_mul w2322)
                        )
                        )
                        (.deep w2330)
                        )
                        (.mul_one w2322)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2323)
                        )
                        (.mul
                        (.refl w2323)
                        (.symm
                        (.deep w2324)
                        )
                        )
                        )
                        (.mul
                        (.refl w2323)
                        (.symm
                        (.mul_self w2322)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2323 w2322 w2322)
                        )
                        )
                        (.mul
                        (.inv_mul w2322)
                        (.refl w2322)
                        )
                        )
                        (.one_mul w2322)
                        )
                        )
                        (.deep w2333)
                        )
                        (.mul_one w2322)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2323)
                        )
                        (.mul
                        (.refl w2323)
                        (.symm
                        (.deep w2324)
                        )
                        )
                        )
                        (.mul
                        (.refl w2323)
                        (.symm
                        (.mul_self w2322)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2323 w2322 w2322)
                        )
                        )
                        (.mul
                        (.inv_mul w2322)
                        (.refl w2322)
                        )
                      )
                      (.one_mul w2322)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w355)
            (.trans
              (.swap w1836 w2322)
              (.trans
                (.mul
                  (.mul
                    (.refl w2322)
                    (.refl w1836)
                  )
                  (.deep w2334)
                )
                (.mul_one w2335)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w355 w2322 w1836)
              )
              (.mul
                (.swap w355 w2322)
                (.refl w1836)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w2322)
                    (.refl w355)
                  )
                  (.deep w2336)
                )
                (.mul_one w2337)
              )
              (.refl w1836)
            )
          )
          (.assoc w2322 w355 w1836)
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
      (.refl w2)
    )
    (.deep w2386)
  )
)

private def rowFactors45 : List CWord :=
  [ w2322, w355, w1836 ]

private theorem rowTrace45_checked : rowTrace45.check = true := by decide

private theorem rowTrace45_sound :
    eval dmModel.val rowTrace45.lhs = eval dmModel.val rowTrace45.rhs :=
  Deriv.sound dmModel rowTrace45 rowTrace45_checked

private theorem rowTrace45_lhs :
    rowTrace45.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors45 := by decide

private theorem rowTrace45_rhs : rowTrace45.rhs = (.one : CWord) := by decide

private theorem rowTrace45_kill : evalList dmModel rowFactors45 = 1 := by
  calc
    evalList dmModel rowFactors45 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors45) :=
      (eval_rightProduct dmModel rowFactors45).symm
    _ = eval dmModel.val rowTrace45.lhs := by rw [rowTrace45_lhs]
    _ = eval dmModel.val rowTrace45.rhs := rowTrace45_sound
    _ = 1 := by rw [rowTrace45_rhs]; rfl

/- Row 46: source relation 5282, shape `br(restrict)`. -/
def rowTrace46 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm_mul_left w2388 w180 w2)
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w2387 w172 w2)
                  (.mul
                    (.trans
                      (.mul
                        (.comm
                        (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.sq
                        (.refl w0)
                        )
                        )
                        (.refl w2)
                        )
                        (.deep w2390)
                      )
                      (.mul_one w2389)
                    )
                    (.comm
                      (.sq
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w0)
                        )
                        )
                      )
                      (.refl w2)
                    )
                  )
                )
                (.deep w2392)
              )
              (.mul_one w2393)
            )
            (.comm
              (.comm
                (.comm
                  (.refl w1)
                  (.sq
                    (.refl w0)
                  )
                )
                (.refl w1)
              )
              (.refl w2)
            )
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w2389)
              (.refl w1888)
            )
            (.refl w220)
          )
          (.trans
            (.assoc w2389 w1888 w220)
            (.mul
              (.refl w2389)
              (.refl w2394)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w2389)
              (.mul
                (.refl w1888)
                (.refl w220)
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
                        (.sq
                        (.refl w0)
                        )
                      )
                      (.symm
                        (.inv_comm w170 w37)
                      )
                    )
                    (.refl w2)
                  )
                  (.symm
                    (.inv_comm w2 w2395)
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
                        (.sq
                        (.refl w0)
                        )
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w2 w370)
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
                        (.sq
                        (.refl w0)
                        )
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w370 w2)
                        )
                        )
                        (.trans
                        (.inv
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
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2396)
                        )
                        (.mul
                        (.refl w2396)
                        (.symm
                        (.deep w2397)
                        )
                        )
                        )
                        (.mul
                        (.refl w2396)
                        (.symm
                        (.mul_self w371)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2396 w371 w371)
                        )
                        )
                        (.mul
                        (.inv_mul w371)
                        (.refl w371)
                        )
                        )
                        (.one_mul w371)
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
                        (.mul_one w2396)
                        )
                        (.mul
                        (.refl w2396)
                        (.symm
                        (.deep w2397)
                        )
                        )
                        )
                        (.mul
                        (.refl w2396)
                        (.symm
                        (.mul_self w371)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2396 w371 w371)
                        )
                        )
                        (.mul
                        (.inv_mul w371)
                        (.refl w371)
                        )
                        )
                        (.one_mul w371)
                        )
                        )
                        (.deep w2400)
                        )
                        (.mul_one w371)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2396)
                        )
                        (.mul
                        (.refl w2396)
                        (.symm
                        (.deep w2397)
                        )
                        )
                        )
                        (.mul
                        (.refl w2396)
                        (.symm
                        (.mul_self w371)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2396 w371 w371)
                        )
                      )
                      (.mul
                        (.inv_mul w371)
                        (.refl w371)
                      )
                    )
                    (.one_mul w371)
                  )
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.comm
                      (.sq
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w0)
                        )
                        )
                      )
                      (.refl w2)
                    )
                    (.symm
                      (.inv_comm w2 w172)
                    )
                  )
                  (.trans
                    (.inv
                      (.comm
                        (.refl w2)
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
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w1891)
                        )
                        (.mul
                        (.refl w1891)
                        (.symm
                        (.deep w1892)
                        )
                        )
                        )
                        (.mul
                        (.refl w1891)
                        (.symm
                        (.mul_self w1890)
                        )
                        )
                        )
                        (.symm
                        (.assoc w1891 w1890 w1890)
                        )
                        )
                        (.mul
                        (.inv_mul w1890)
                        (.refl w1890)
                        )
                      )
                      (.one_mul w1890)
                    )
                  )
                )
                (.comm
                  (.comm
                    (.comm
                      (.refl w1)
                      (.sq
                        (.refl w0)
                      )
                    )
                    (.refl w1)
                  )
                  (.refl w2)
                )
              )
            )
          )
          (.mul
            (.refl w371)
            (.trans
              (.swap w1890 w220)
              (.trans
                (.mul
                  (.mul
                    (.refl w220)
                    (.refl w1890)
                  )
                  (.deep w2401)
                )
                (.mul_one w2402)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w371 w220 w1890)
              )
              (.mul
                (.swap w371 w220)
                (.refl w1890)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w220)
                    (.refl w371)
                  )
                  (.deep w2403)
                )
                (.mul_one w2404)
              )
              (.refl w1890)
            )
          )
          (.assoc w220 w371 w1890)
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
      (.refl w2)
    )
    (.deep w2451)
  )
)

private def rowFactors46 : List CWord :=
  [ w220, w371, w1890 ]

private theorem rowTrace46_checked : rowTrace46.check = true := by decide

private theorem rowTrace46_sound :
    eval dmModel.val rowTrace46.lhs = eval dmModel.val rowTrace46.rhs :=
  Deriv.sound dmModel rowTrace46 rowTrace46_checked

private theorem rowTrace46_lhs :
    rowTrace46.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors46 := by decide

private theorem rowTrace46_rhs : rowTrace46.rhs = (.one : CWord) := by decide

private theorem rowTrace46_kill : evalList dmModel rowFactors46 = 1 := by
  calc
    evalList dmModel rowFactors46 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors46) :=
      (eval_rightProduct dmModel rowFactors46).symm
    _ = eval dmModel.val rowTrace46.lhs := by rw [rowTrace46_lhs]
    _ = eval dmModel.val rowTrace46.rhs := rowTrace46_sound
    _ = 1 := by rw [rowTrace46_rhs]; rfl

/- Row 47: source relation 5286, shape `br(restrict)`. -/
def rowTrace47 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm_mul_left w2454 w2455 w2)
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w1066 w2453 w2)
                  (.mul
                    (.trans
                      (.mul
                        (.comm
                        (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        )
                        (.refl w2)
                        )
                        (.deep w2457)
                      )
                      (.mul_one w2456)
                    )
                    (.comm
                      (.sq
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        )
                      )
                      (.refl w2)
                    )
                  )
                )
                (.deep w2459)
              )
              (.mul_one w2461)
            )
            (.comm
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
              (.refl w2)
            )
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w2456)
              (.refl w2460)
            )
            (.refl w2462)
          )
          (.trans
            (.assoc w2456 w2460 w2462)
            (.mul
              (.refl w2456)
              (.refl w2463)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w2456)
              (.mul
                (.refl w2460)
                (.refl w2462)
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
                        (.refl w0)
                        (.refl w1)
                        )
                      )
                      (.symm
                        (.inv_comm w30 w37)
                      )
                    )
                    (.refl w2)
                  )
                  (.symm
                    (.inv_comm w2 w2464)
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
                        (.refl w0)
                        (.refl w1)
                        )
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w2 w382)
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
                        (.refl w0)
                        (.refl w1)
                        )
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w382 w2)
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
                        (.mul_one w2465)
                        )
                        (.mul
                        (.refl w2465)
                        (.symm
                        (.deep w2466)
                        )
                        )
                        )
                        (.mul
                        (.refl w2465)
                        (.symm
                        (.mul_self w383)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2465 w383 w383)
                        )
                        )
                        (.mul
                        (.inv_mul w383)
                        (.refl w383)
                        )
                        )
                        (.one_mul w383)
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
                        (.mul_one w2465)
                        )
                        (.mul
                        (.refl w2465)
                        (.symm
                        (.deep w2466)
                        )
                        )
                        )
                        (.mul
                        (.refl w2465)
                        (.symm
                        (.mul_self w383)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2465 w383 w383)
                        )
                        )
                        (.mul
                        (.inv_mul w383)
                        (.refl w383)
                        )
                        )
                        (.one_mul w383)
                        )
                        )
                        (.deep w2469)
                        )
                        (.mul_one w383)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2465)
                        )
                        (.mul
                        (.refl w2465)
                        (.symm
                        (.deep w2466)
                        )
                        )
                        )
                        (.mul
                        (.refl w2465)
                        (.symm
                        (.mul_self w383)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2465 w383 w383)
                        )
                      )
                      (.mul
                        (.inv_mul w383)
                        (.refl w383)
                      )
                    )
                    (.one_mul w383)
                  )
                )
              )
              (.mul
                (.trans
                  (.trans
                    (.comm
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
                      (.refl w2)
                    )
                    (.symm
                      (.inv_comm w2 w2470)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.refl w2)
                        (.inv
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
                        (.comm_inv_right w2 w1774)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.comm
                        (.refl w2)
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
                        (.mul_one w1779)
                        )
                        (.mul
                        (.refl w1779)
                        (.symm
                        (.deep w1780)
                        )
                        )
                        )
                        (.mul
                        (.refl w1779)
                        (.symm
                        (.mul_self w1778)
                        )
                        )
                        )
                        (.symm
                        (.assoc w1779 w1778 w1778)
                        )
                        )
                        (.mul
                        (.inv_mul w1778)
                        (.refl w1778)
                        )
                        )
                        (.one_mul w1778)
                        )
                        )
                        (.deep w2471)
                        )
                        (.mul_one w1778)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w1779)
                        )
                        (.mul
                        (.refl w1779)
                        (.symm
                        (.deep w1780)
                        )
                        )
                        )
                        (.mul
                        (.refl w1779)
                        (.symm
                        (.mul_self w1778)
                        )
                        )
                        )
                        (.symm
                        (.assoc w1779 w1778 w1778)
                        )
                        )
                        (.mul
                        (.inv_mul w1778)
                        (.refl w1778)
                        )
                      )
                      (.one_mul w1778)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.comm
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
                      (.refl w2)
                    )
                    (.symm
                      (.inv_comm w2 w2479)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.refl w2)
                        (.inv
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
                        )
                        (.comm_inv_right w2 w2478)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w2)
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
                        (.comm_inv_right w2 w2477)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w2)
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
                        (.comm_inv_right w2 w2476)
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
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w2476 w2)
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
                        (.refl w1)
                        )
                        (.refl w1)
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
                        (.mul_one w2481)
                        )
                        (.mul
                        (.refl w2481)
                        (.symm
                        (.deep w2482)
                        )
                        )
                        )
                        (.mul
                        (.refl w2481)
                        (.symm
                        (.mul_self w2480)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2481 w2480 w2480)
                        )
                        )
                        (.mul
                        (.inv_mul w2480)
                        (.refl w2480)
                        )
                        )
                        (.one_mul w2480)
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
                        (.mul_one w2481)
                        )
                        (.mul
                        (.refl w2481)
                        (.symm
                        (.deep w2482)
                        )
                        )
                        )
                        (.mul
                        (.refl w2481)
                        (.symm
                        (.mul_self w2480)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2481 w2480 w2480)
                        )
                        )
                        (.mul
                        (.inv_mul w2480)
                        (.refl w2480)
                        )
                        )
                        (.one_mul w2480)
                        )
                        )
                        (.deep w2485)
                        )
                        (.mul_one w2480)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2481)
                        )
                        (.mul
                        (.refl w2481)
                        (.symm
                        (.deep w2482)
                        )
                        )
                        )
                        (.mul
                        (.refl w2481)
                        (.symm
                        (.mul_self w2480)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2481 w2480 w2480)
                        )
                        )
                        (.mul
                        (.inv_mul w2480)
                        (.refl w2480)
                        )
                        )
                        (.one_mul w2480)
                        )
                        )
                        (.deep w2488)
                        )
                        (.mul_one w2480)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2481)
                        )
                        (.mul
                        (.refl w2481)
                        (.symm
                        (.deep w2482)
                        )
                        )
                        )
                        (.mul
                        (.refl w2481)
                        (.symm
                        (.mul_self w2480)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2481 w2480 w2480)
                        )
                        )
                        (.mul
                        (.inv_mul w2480)
                        (.refl w2480)
                        )
                        )
                        (.one_mul w2480)
                        )
                        )
                        (.deep w2491)
                        )
                        (.mul_one w2480)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2481)
                        )
                        (.mul
                        (.refl w2481)
                        (.symm
                        (.deep w2482)
                        )
                        )
                        )
                        (.mul
                        (.refl w2481)
                        (.symm
                        (.mul_self w2480)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2481 w2480 w2480)
                        )
                        )
                        (.mul
                        (.inv_mul w2480)
                        (.refl w2480)
                        )
                      )
                      (.one_mul w2480)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w383)
            (.trans
              (.swap w1778 w2480)
              (.trans
                (.mul
                  (.mul
                    (.refl w2480)
                    (.refl w1778)
                  )
                  (.deep w2492)
                )
                (.mul_one w2493)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w383 w2480 w1778)
              )
              (.mul
                (.swap w383 w2480)
                (.refl w1778)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w2480)
                    (.refl w383)
                  )
                  (.deep w2494)
                )
                (.mul_one w2495)
              )
              (.refl w1778)
            )
          )
          (.assoc w2480 w383 w1778)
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
      (.refl w2)
    )
    (.deep w2544)
  )
)

private def rowFactors47 : List CWord :=
  [ w2480, w383, w1778 ]

private theorem rowTrace47_checked : rowTrace47.check = true := by decide

private theorem rowTrace47_sound :
    eval dmModel.val rowTrace47.lhs = eval dmModel.val rowTrace47.rhs :=
  Deriv.sound dmModel rowTrace47 rowTrace47_checked

private theorem rowTrace47_lhs :
    rowTrace47.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors47 := by decide

private theorem rowTrace47_rhs : rowTrace47.rhs = (.one : CWord) := by decide

private theorem rowTrace47_kill : evalList dmModel rowFactors47 = 1 := by
  calc
    evalList dmModel rowFactors47 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors47) :=
      (eval_rightProduct dmModel rowFactors47).symm
    _ = eval dmModel.val rowTrace47.lhs := by rw [rowTrace47_lhs]
    _ = eval dmModel.val rowTrace47.rhs := rowTrace47_sound
    _ = 1 := by rw [rowTrace47_rhs]; rfl

/- Row 48: source relation 5291, shape `br(restrict)`. -/
def rowTrace48 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm
            (.mul
              (.trans
                (.mul
                  (.comm_self w37)
                  (.sq
                    (.comm
                      (.refl w1)
                      (.sq
                        (.refl w1)
                      )
                    )
                  )
                )
                (.one_mul w2546)
              )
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
            (.refl w0)
          )
          (.comm_mul_left w2546 w2547 w0)
        )
        (.mul
          (.trans
            (.mul
              (.comm
                (.sq
                  (.comm
                    (.refl w1)
                    (.sq
                      (.refl w1)
                    )
                  )
                )
                (.refl w0)
              )
              (.deep w2549)
            )
            (.mul_one w2548)
          )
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
      )
      (.trans
        (.trans
          (.mul
            (.refl w2548)
            (.refl w2550)
          )
          (.mul
            (.trans
              (.trans
                (.comm
                  (.sq
                    (.comm
                      (.refl w1)
                      (.sq
                        (.refl w1)
                      )
                    )
                  )
                  (.refl w0)
                )
                (.symm
                  (.inv_comm w0 w2546)
                )
              )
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
            )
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
        )
        (.trans
          (.swap w2551 w2550)
          (.trans
            (.mul
              (.mul
                (.refl w2550)
                (.refl w2551)
              )
              (.deep w2554)
            )
            (.mul_one w2555)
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
                    (.mul_self w1)
                  )
                  (.refl w37)
                )
                (.comm_mul_left w1 w1 w37)
              )
              (.symm
                (.mul_self w2545)
              )
            )
            (.refl w2547)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w2545)
                        (.refl w2547)
                      )
                      (.refl w2545)
                    )
                    (.trans
                      (.assoc w2545 w2547 w2545)
                      (.mul
                        (.refl w2545)
                        (.refl w2556)
                      )
                    )
                  )
                  (.mul
                    (.refl w2545)
                    (.refl w2545)
                  )
                )
                (.trans
                  (.assoc w2545 w2556 w2557)
                  (.mul
                    (.refl w2545)
                    (.trans
                      (.assoc w2547 w2545 w2557)
                      (.mul
                        (.refl w2547)
                        (.refl w2558)
                      )
                    )
                  )
                )
              )
              (.refl w2547)
            )
            (.trans
              (.assoc w2545 w2559 w2547)
              (.mul
                (.refl w2545)
                (.trans
                  (.assoc w2547 w2558 w2547)
                  (.mul
                    (.refl w2547)
                    (.trans
                      (.assoc w2545 w2557 w2547)
                      (.mul
                        (.refl w2545)
                        (.trans
                        (.assoc w2545 w2545 w2547)
                        (.mul
                        (.refl w2545)
                        (.refl w2560)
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
                        (.refl w2564)
                        (.mul
                        (.refl w2545)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2547 w2545 w2561)
                        )
                        (.mul
                        (.swap w2547 w2545)
                        (.refl w2561)
                        )
                        )
                        (.assoc w2560 w2565 w2561)
                        )
                        (.assoc w2545 w2547 w2566)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w2545 w2545 w2567)
                        )
                        (.mul
                        (.mul_self w2545)
                        (.refl w2567)
                        )
                        )
                        )
                        (.mul
                        (.refl w2546)
                        (.mul
                        (.refl w2547)
                        (.mul
                        (.refl w2565)
                        (.mul
                        (.refl w2545)
                        (.trans
                        (.swap w2545 w2547)
                        (.assoc w2547 w2545 w2568)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2546)
                        (.mul
                        (.refl w2547)
                        (.mul
                        (.refl w2565)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2545 w2547 w2569)
                        )
                        (.mul
                        (.swap w2545 w2547)
                        (.refl w2569)
                        )
                        )
                        (.assoc w2556 w2568 w2569)
                        )
                        (.assoc w2547 w2545 w2570)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2546)
                        (.mul
                        (.refl w2547)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2565 w2547 w2571)
                        )
                        (.mul
                        (.swap w2565 w2547)
                        (.refl w2571)
                        )
                        )
                        (.assoc w2572 w2573 w2571)
                        )
                        (.assoc w2547 w2565 w2574)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2546)
                        (.trans
                        (.symm
                        (.assoc w2547 w2547 w2575)
                        )
                        (.mul
                        (.mul_self w2547)
                        (.refl w2575)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2546)
                        (.mul
                        (.refl w2576)
                        (.mul
                        (.refl w2565)
                        (.mul
                        (.refl w2573)
                        (.mul
                        (.refl w2545)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2568 w2545 w2568)
                        )
                        (.mul
                        (.swap w2568 w2545)
                        (.refl w2568)
                        )
                        )
                        (.assoc w2569 w2577 w2568)
                        )
                        (.assoc w2545 w2568 w2578)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w2546)
                        (.mul
                        (.refl w2576)
                        (.mul
                        (.refl w2565)
                        (.mul
                        (.refl w2573)
                        (.trans
                        (.symm
                        (.assoc w2545 w2545 w2579)
                        )
                        (.mul
                        (.mul_self w2545)
                        (.refl w2579)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w2546)
                      (.mul
                        (.refl w2576)
                        (.mul
                        (.refl w2565)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2573 w2546 w2579)
                        )
                        (.mul
                        (.swap w2573 w2546)
                        (.refl w2579)
                        )
                        )
                        (.assoc w2580 w2581 w2579)
                        )
                        (.assoc w2546 w2573 w2582)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w2546)
                    (.mul
                      (.refl w2576)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2565 w2546 w2583)
                        )
                        (.mul
                        (.swap w2565 w2546)
                        (.refl w2583)
                        )
                        )
                        (.assoc w2584 w2585 w2583)
                        )
                        (.assoc w2546 w2565 w2586)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w2546)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w2576 w2546 w2587)
                        )
                        (.mul
                        (.swap w2576 w2546)
                        (.refl w2587)
                        )
                      )
                      (.assoc w2588 w2589 w2587)
                    )
                    (.assoc w2546 w2576 w2590)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w2546 w2546 w2591)
                )
                (.mul
                  (.mul_self w2546)
                  (.refl w2591)
                )
              )
            )
            (.mul
              (.refl w2592)
              (.mul
                (.refl w2576)
                (.mul
                  (.refl w2589)
                  (.mul
                    (.refl w2565)
                    (.mul
                      (.refl w2585)
                      (.mul
                        (.refl w2573)
                        (.mul
                        (.refl w2581)
                        (.mul
                        (.refl w2568)
                        (.trans
                        (.swap w2577 w2568)
                        (.assoc w2568 w2577 w2593)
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
            (.refl w2592)
            (.mul
              (.refl w2576)
              (.mul
                (.refl w2589)
                (.mul
                  (.refl w2565)
                  (.mul
                    (.refl w2585)
                    (.mul
                      (.refl w2573)
                      (.mul
                        (.refl w2581)
                        (.trans
                        (.symm
                        (.assoc w2568 w2568 w2594)
                        )
                        (.mul
                        (.mul_self w2568)
                        (.refl w2594)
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
    (.deep w2604)
  )
)

private def rowFactors48 : List CWord :=
  [ w2550, w2551 ]

private theorem rowTrace48_checked : rowTrace48.check = true := by decide

private theorem rowTrace48_sound :
    eval dmModel.val rowTrace48.lhs = eval dmModel.val rowTrace48.rhs :=
  Deriv.sound dmModel rowTrace48 rowTrace48_checked

private theorem rowTrace48_lhs :
    rowTrace48.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors48 := by decide

private theorem rowTrace48_rhs : rowTrace48.rhs = (.one : CWord) := by decide

private theorem rowTrace48_kill : evalList dmModel rowFactors48 = 1 := by
  calc
    evalList dmModel rowFactors48 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors48) :=
      (eval_rightProduct dmModel rowFactors48).symm
    _ = eval dmModel.val rowTrace48.lhs := by rw [rowTrace48_lhs]
    _ = eval dmModel.val rowTrace48.rhs := rowTrace48_sound
    _ = 1 := by rw [rowTrace48_rhs]; rfl

/- Row 49: source relation 5298, shape `br(restrict)`. -/
def rowTrace49 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm_mul_left w2607 w2608 w2)
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w397 w2606 w2)
                  (.mul
                    (.trans
                      (.mul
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
                        (.deep w2609)
                      )
                      (.mul_one w398)
                    )
                    (.comm
                      (.sq
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                      )
                      (.refl w2)
                    )
                  )
                )
                (.deep w2611)
              )
              (.mul_one w2613)
            )
            (.comm
              (.comm
                (.comm
                  (.refl w1)
                  (.comm
                    (.refl w1)
                    (.refl w2)
                  )
                )
                (.refl w1)
              )
              (.refl w2)
            )
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w398)
              (.refl w2612)
            )
            (.refl w2614)
          )
          (.trans
            (.assoc w398 w2612 w2614)
            (.mul
              (.refl w398)
              (.refl w2615)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w398)
              (.mul
                (.refl w2612)
                (.refl w2614)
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
              (.mul
                (.trans
                  (.trans
                    (.comm
                      (.trans
                        (.sq
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w3 w1)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w46)
                        )
                      )
                      (.refl w2)
                    )
                    (.symm
                      (.inv_comm w2 w2616)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.refl w2)
                        (.inv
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
                        (.comm_inv_right w2 w161)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.comm
                        (.refl w2)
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
                        (.mul_one w163)
                        )
                        (.mul
                        (.refl w163)
                        (.symm
                        (.deep w164)
                        )
                        )
                        )
                        (.mul
                        (.refl w163)
                        (.symm
                        (.mul_self w162)
                        )
                        )
                        )
                        (.symm
                        (.assoc w163 w162 w162)
                        )
                        )
                        (.mul
                        (.inv_mul w162)
                        (.refl w162)
                        )
                        )
                        (.one_mul w162)
                        )
                        )
                        (.deep w2617)
                        )
                        (.mul_one w162)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w163)
                        )
                        (.mul
                        (.refl w163)
                        (.symm
                        (.deep w164)
                        )
                        )
                        )
                        (.mul
                        (.refl w163)
                        (.symm
                        (.mul_self w162)
                        )
                        )
                        )
                        (.symm
                        (.assoc w163 w162 w162)
                        )
                        )
                        (.mul
                        (.inv_mul w162)
                        (.refl w162)
                        )
                      )
                      (.one_mul w162)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.comm
                      (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.comm
                        (.refl w1)
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w3 w1)
                        )
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w47)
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
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w1 w46)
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
                        (.deep w2619)
                        )
                        (.mul_one w2620)
                        )
                        )
                        )
                      )
                      (.refl w2)
                    )
                    (.symm
                      (.inv_comm w2 w2621)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.refl w2)
                        (.inv
                        (.inv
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
                        )
                        )
                        (.comm_inv_right w2 w2620)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w2)
                        (.inv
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
                        )
                        (.comm_inv_right w2 w559)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w2)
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
                        (.comm_inv_right w2 w294)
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
                        (.inv_comm w294 w2)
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
                        (.refl w2)
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2623)
                        )
                        (.mul
                        (.refl w2623)
                        (.symm
                        (.deep w2624)
                        )
                        )
                        )
                        (.mul
                        (.refl w2623)
                        (.symm
                        (.mul_self w2622)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2623 w2622 w2622)
                        )
                        )
                        (.mul
                        (.inv_mul w2622)
                        (.refl w2622)
                        )
                        )
                        (.one_mul w2622)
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
                        (.mul_one w2623)
                        )
                        (.mul
                        (.refl w2623)
                        (.symm
                        (.deep w2624)
                        )
                        )
                        )
                        (.mul
                        (.refl w2623)
                        (.symm
                        (.mul_self w2622)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2623 w2622 w2622)
                        )
                        )
                        (.mul
                        (.inv_mul w2622)
                        (.refl w2622)
                        )
                        )
                        (.one_mul w2622)
                        )
                        )
                        (.deep w2627)
                        )
                        (.mul_one w2622)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2623)
                        )
                        (.mul
                        (.refl w2623)
                        (.symm
                        (.deep w2624)
                        )
                        )
                        )
                        (.mul
                        (.refl w2623)
                        (.symm
                        (.mul_self w2622)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2623 w2622 w2622)
                        )
                        )
                        (.mul
                        (.inv_mul w2622)
                        (.refl w2622)
                        )
                        )
                        (.one_mul w2622)
                        )
                        )
                        (.deep w2630)
                        )
                        (.mul_one w2622)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2623)
                        )
                        (.mul
                        (.refl w2623)
                        (.symm
                        (.deep w2624)
                        )
                        )
                        )
                        (.mul
                        (.refl w2623)
                        (.symm
                        (.mul_self w2622)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2623 w2622 w2622)
                        )
                        )
                        (.mul
                        (.inv_mul w2622)
                        (.refl w2622)
                        )
                        )
                        (.one_mul w2622)
                        )
                        )
                        (.deep w2633)
                        )
                        (.mul_one w2622)
                        )
                      )
                    )
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2623)
                        )
                        (.mul
                        (.refl w2623)
                        (.symm
                        (.deep w2624)
                        )
                        )
                        )
                        (.mul
                        (.refl w2623)
                        (.symm
                        (.mul_self w2622)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2623 w2622 w2622)
                        )
                        )
                        (.mul
                        (.inv_mul w2622)
                        (.refl w2622)
                        )
                      )
                      (.one_mul w2622)
                    )
                  )
                )
              )
            )
          )
          (.mul
            (.refl w407)
            (.trans
              (.swap w162 w2622)
              (.trans
                (.mul
                  (.mul
                    (.refl w2622)
                    (.refl w162)
                  )
                  (.deep w2634)
                )
                (.mul_one w2635)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w407 w2622 w162)
              )
              (.mul
                (.swap w407 w2622)
                (.refl w162)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w2622)
                    (.refl w407)
                  )
                  (.deep w2636)
                )
                (.mul_one w2637)
              )
              (.refl w162)
            )
          )
          (.assoc w2622 w407 w162)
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
                    (.mul_self w1)
                  )
                  (.refl w3)
                )
                (.comm_mul_left w1 w1 w3)
              )
              (.symm
                (.mul_self w2605)
              )
            )
            (.refl w2608)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w2605)
                        (.refl w2608)
                      )
                      (.refl w2605)
                    )
                    (.trans
                      (.assoc w2605 w2608 w2605)
                      (.mul
                        (.refl w2605)
                        (.refl w2638)
                      )
                    )
                  )
                  (.mul
                    (.refl w2605)
                    (.refl w2605)
                  )
                )
                (.trans
                  (.assoc w2605 w2638 w2639)
                  (.mul
                    (.refl w2605)
                    (.trans
                      (.assoc w2608 w2605 w2639)
                      (.mul
                        (.refl w2608)
                        (.refl w2640)
                      )
                    )
                  )
                )
              )
              (.refl w2608)
            )
            (.trans
              (.assoc w2605 w2641 w2608)
              (.mul
                (.refl w2605)
                (.trans
                  (.assoc w2608 w2640 w2608)
                  (.mul
                    (.refl w2608)
                    (.trans
                      (.assoc w2605 w2639 w2608)
                      (.mul
                        (.refl w2605)
                        (.trans
                        (.assoc w2605 w2605 w2608)
                        (.mul
                        (.refl w2605)
                        (.refl w2642)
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
                        (.refl w2646)
                        (.mul
                        (.refl w2605)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2608 w2605 w2643)
                        )
                        (.mul
                        (.swap w2608 w2605)
                        (.refl w2643)
                        )
                        )
                        (.assoc w2642 w2647 w2643)
                        )
                        (.assoc w2605 w2608 w2648)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w2605 w2605 w2649)
                        )
                        (.mul
                        (.mul_self w2605)
                        (.refl w2649)
                        )
                        )
                        )
                        (.mul
                        (.refl w2606)
                        (.mul
                        (.refl w2608)
                        (.mul
                        (.refl w2647)
                        (.mul
                        (.refl w2605)
                        (.trans
                        (.swap w2605 w2608)
                        (.assoc w2608 w2605 w2650)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2606)
                        (.mul
                        (.refl w2608)
                        (.mul
                        (.refl w2647)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2605 w2608 w2651)
                        )
                        (.mul
                        (.swap w2605 w2608)
                        (.refl w2651)
                        )
                        )
                        (.assoc w2638 w2650 w2651)
                        )
                        (.assoc w2608 w2605 w2652)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2606)
                        (.mul
                        (.refl w2608)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2647 w2608 w2653)
                        )
                        (.mul
                        (.swap w2647 w2608)
                        (.refl w2653)
                        )
                        )
                        (.assoc w2654 w2655 w2653)
                        )
                        (.assoc w2608 w2647 w2656)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2606)
                        (.trans
                        (.symm
                        (.assoc w2608 w2608 w2657)
                        )
                        (.mul
                        (.mul_self w2608)
                        (.refl w2657)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w2606)
                        (.mul
                        (.refl w2658)
                        (.mul
                        (.refl w2647)
                        (.mul
                        (.refl w2655)
                        (.mul
                        (.refl w2605)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2650 w2605 w2650)
                        )
                        (.mul
                        (.swap w2650 w2605)
                        (.refl w2650)
                        )
                        )
                        (.assoc w2651 w2659 w2650)
                        )
                        (.assoc w2605 w2650 w2660)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w2606)
                        (.mul
                        (.refl w2658)
                        (.mul
                        (.refl w2647)
                        (.mul
                        (.refl w2655)
                        (.trans
                        (.symm
                        (.assoc w2605 w2605 w2661)
                        )
                        (.mul
                        (.mul_self w2605)
                        (.refl w2661)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w2606)
                      (.mul
                        (.refl w2658)
                        (.mul
                        (.refl w2647)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2655 w2606 w2661)
                        )
                        (.mul
                        (.swap w2655 w2606)
                        (.refl w2661)
                        )
                        )
                        (.assoc w2662 w2663 w2661)
                        )
                        (.assoc w2606 w2655 w2664)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w2606)
                    (.mul
                      (.refl w2658)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2647 w2606 w2665)
                        )
                        (.mul
                        (.swap w2647 w2606)
                        (.refl w2665)
                        )
                        )
                        (.assoc w2666 w2667 w2665)
                        )
                        (.assoc w2606 w2647 w2668)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w2606)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w2658 w2606 w2669)
                        )
                        (.mul
                        (.swap w2658 w2606)
                        (.refl w2669)
                        )
                      )
                      (.assoc w2670 w2671 w2669)
                    )
                    (.assoc w2606 w2658 w2672)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w2606 w2606 w2673)
                )
                (.mul
                  (.mul_self w2606)
                  (.refl w2673)
                )
              )
            )
            (.mul
              (.refl w2674)
              (.mul
                (.refl w2658)
                (.mul
                  (.refl w2671)
                  (.mul
                    (.refl w2647)
                    (.mul
                      (.refl w2667)
                      (.mul
                        (.refl w2655)
                        (.mul
                        (.refl w2663)
                        (.mul
                        (.refl w2650)
                        (.trans
                        (.swap w2659 w2650)
                        (.assoc w2650 w2659 w2675)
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
            (.refl w2674)
            (.mul
              (.refl w2658)
              (.mul
                (.refl w2671)
                (.mul
                  (.refl w2647)
                  (.mul
                    (.refl w2667)
                    (.mul
                      (.refl w2655)
                      (.mul
                        (.refl w2663)
                        (.trans
                        (.symm
                        (.assoc w2650 w2650 w2676)
                        )
                        (.mul
                        (.mul_self w2650)
                        (.refl w2676)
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
      (.refl w2)
    )
    (.deep w2686)
  )
)

private def rowFactors49 : List CWord :=
  [ w2622, w407, w162 ]

private theorem rowTrace49_checked : rowTrace49.check = true := by decide

private theorem rowTrace49_sound :
    eval dmModel.val rowTrace49.lhs = eval dmModel.val rowTrace49.rhs :=
  Deriv.sound dmModel rowTrace49 rowTrace49_checked

private theorem rowTrace49_lhs :
    rowTrace49.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors49 := by decide

private theorem rowTrace49_rhs : rowTrace49.rhs = (.one : CWord) := by decide

end GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal
