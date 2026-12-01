/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using OpenAI Codex
-/
module

public import GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part1
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part1

@[expose] public section

/-!
Part 2 of 8 of `GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal`,
which documents the whole.  The parts share their private declarations through `import all`.
-/

namespace GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal

open GQ2 GQ2.Roe.Labute
open GQ2.Dyadic.Instances.MpcC6WeightedChecker
open GQ2.Dyadic.Instances.MpcC6WeightedChecker.CWord
open GQ2.Dyadic.Instances.MpcMk
open GQ2.Dyadic.Instances.MpcMkC6

private def w3496 : CWord := (.comm w3488 w2)

/-! The original 65 factors are normalized individually, without global collection. -/

private def endpointTrace : Deriv :=
  (.mul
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
  (.mul
    (.trans
      (.trans
        (.comm
          (.trans
            (.trans
              (.comm
                (.trans
                  (.comm
                    (.refl w2)
                    (.refl w1)
                  )
                  (.symm
                    (.inv_comm w1 w2)
                  )
                )
                (.refl w0)
              )
              (.symm
                (.inv_comm w0 w4)
              )
            )
            (.inv
              (.trans
                (.trans
                  (.comm
                    (.refl w0)
                    (.inv
                      (.comm
                        (.refl w1)
                        (.refl w2)
                      )
                    )
                  )
                  (.comm_inv_right w0 w3)
                )
                (.mul
                  (.inv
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
                  (.trans
                    (.trans
                      (.comm
                        (.inv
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
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                      )
                      (.symm
                        (.inv_comm w4 w7)
                      )
                    )
                    (.trans
                      (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.inv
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
                        )
                        (.comm_inv_left w3 w7)
                        )
                        (.trans
                        (.mul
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
                        )
                        (.comm_inv_right w3 w6)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w3 w5)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w5 w3)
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
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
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
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w13)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w16)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w19)
                        )
                        (.mul_one w8)
                        )
                        )
                      )
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                      )
                    )
                  )
                )
              )
            )
          )
          (.trans
            (.comm
              (.refl w2)
              (.refl w1)
            )
            (.symm
              (.inv_comm w1 w2)
            )
          )
        )
        (.symm
          (.inv_comm w4 w21)
        )
      )
      (.trans
        (.inv
          (.trans
            (.trans
              (.comm
                (.inv
                  (.comm
                    (.refl w1)
                    (.refl w2)
                  )
                )
                (.inv
                  (.mul
                    (.inv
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
                    (.comm
                      (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                      )
                      (.comm
                        (.refl w1)
                        (.refl w2)
                      )
                    )
                  )
                )
              )
              (.comm_inv_left w3 w21)
            )
            (.trans
              (.mul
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
                        (.mul
                        (.inv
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
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        )
                        (.comm_inv_right w3 w20)
                      )
                      (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.mul
                        (.inv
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
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        (.comm_mul_right w3 w7 w8)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.deep w22)
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.inv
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
                        )
                        (.comm_inv_right w3 w6)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w3 w5)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w5 w3)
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
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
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
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w13)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w16)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.one_mul w8)
                        )
                        (.deep w23)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w26)
                        )
                        (.mul_one w8)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                      )
                      (.mul
                        (.inv_mul w8)
                        (.refl w8)
                      )
                    )
                    (.one_mul w8)
                  )
                )
                (.deep w29)
              )
              (.mul_one w8)
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.trans
                (.trans
                  (.symm
                    (.mul_one w9)
                  )
                  (.mul
                    (.refl w9)
                    (.symm
                      (.deep w10)
                    )
                  )
                )
                (.mul
                  (.refl w9)
                  (.symm
                    (.mul_self w8)
                  )
                )
              )
              (.symm
                (.assoc w9 w8 w8)
              )
            )
            (.mul
              (.inv_mul w8)
              (.refl w8)
            )
          )
          (.one_mul w8)
        )
      )
    )
    (.mul
      (.trans
        (.trans
          (.sq
            (.trans
              (.trans
                (.comm
                  (.comm
                    (.refl w0)
                    (.refl w1)
                  )
                  (.trans
                    (.comm
                      (.refl w2)
                      (.refl w1)
                    )
                    (.symm
                      (.inv_comm w1 w2)
                    )
                  )
                )
                (.comm_inv_right w30 w3)
              )
              (.trans
                (.mul
                  (.inv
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
                  (.deep w33)
                )
                (.mul_one w32)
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
      (.mul
        (.trans
          (.trans
            (.comm
              (.trans
                (.comm
                  (.refl w2)
                  (.refl w1)
                )
                (.symm
                  (.inv_comm w1 w2)
                )
              )
              (.sq
                (.sq
                  (.refl w1)
                )
              )
            )
            (.comm_inv_left w3 w38)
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
              (.deep w42)
            )
            (.mul_one w39)
          )
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.trans
                  (.trans
                    (.comm
                      (.refl w0)
                      (.trans
                        (.comm
                        (.refl w2)
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w2)
                        )
                      )
                    )
                    (.comm_inv_right w0 w3)
                  )
                  (.mul
                    (.inv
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
                    (.trans
                      (.trans
                        (.comm
                        (.inv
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
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w4 w7)
                        )
                      )
                      (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.inv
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
                        )
                        (.comm_inv_left w3 w7)
                        )
                        (.trans
                        (.mul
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
                        )
                        (.comm_inv_right w3 w6)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w3 w5)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w5 w3)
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
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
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
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w13)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w16)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w19)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                      )
                    )
                  )
                )
                (.trans
                  (.comm
                    (.refl w2)
                    (.refl w1)
                  )
                  (.symm
                    (.inv_comm w1 w2)
                  )
                )
              )
              (.symm
                (.inv_comm w4 w20)
              )
            )
            (.trans
              (.inv
                (.trans
                  (.trans
                    (.comm
                      (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                      )
                      (.mul
                        (.inv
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
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                      )
                    )
                    (.comm_mul_right w4 w7 w8)
                  )
                  (.trans
                    (.mul
                      (.trans
                        (.mul
                        (.deep w43)
                        (.trans
                        (.trans
                        (.comm
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.inv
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
                        )
                        (.comm_inv_left w3 w7)
                        )
                        (.trans
                        (.mul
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
                        )
                        (.comm_inv_right w3 w6)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w3 w5)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w5 w3)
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
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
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
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w13)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w16)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w19)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.one_mul w8)
                      )
                      (.deep w45)
                    )
                    (.mul_one w8)
                  )
                )
              )
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                      )
                      (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                      )
                    )
                    (.symm
                      (.assoc w9 w8 w8)
                    )
                  )
                  (.mul
                    (.inv_mul w8)
                    (.refl w8)
                  )
                )
                (.one_mul w8)
              )
            )
          )
          (.mul
            (.trans
              (.trans
                (.comm
                  (.trans
                    (.trans
                      (.comm
                        (.trans
                        (.comm
                        (.refl w2)
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w2)
                        )
                        )
                        (.refl w1)
                      )
                      (.symm
                        (.inv_comm w1 w4)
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
                        (.refl w2)
                        )
                        )
                        )
                        (.comm_inv_right w1 w3)
                        )
                        (.mul
                        (.inv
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
                        (.trans
                        (.trans
                        (.comm
                        (.inv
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
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w4 w48)
                        )
                        )
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.inv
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
                        )
                        (.comm_inv_left w3 w48)
                        )
                        (.trans
                        (.mul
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
                        )
                        (.comm_inv_right w3 w47)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w3 w46)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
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
                        (.inv_comm w46 w3)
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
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
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
                        )
                        )
                        (.deep w54)
                        )
                        (.mul_one w49)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
                        )
                        )
                        (.deep w57)
                        )
                        (.mul_one w49)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
                        )
                        )
                        (.deep w60)
                        )
                        (.mul_one w49)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.trans
                    (.comm
                      (.refl w2)
                      (.refl w1)
                    )
                    (.symm
                      (.inv_comm w1 w2)
                    )
                  )
                )
                (.symm
                  (.inv_comm w4 w62)
                )
              )
              (.trans
                (.inv
                  (.trans
                    (.trans
                      (.comm
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.inv
                        (.mul
                        (.inv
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
                      (.comm_inv_left w3 w62)
                    )
                    (.trans
                      (.mul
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
                        (.mul
                        (.inv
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
                        (.comm_inv_right w3 w61)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.mul
                        (.inv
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
                        (.comm_mul_right w3 w48 w49)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.deep w63)
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.inv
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
                        )
                        (.comm_inv_right w3 w47)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w3 w46)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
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
                        (.inv_comm w46 w3)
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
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
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
                        )
                        )
                        (.deep w54)
                        )
                        (.mul_one w49)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
                        )
                        )
                        (.deep w57)
                        )
                        (.mul_one w49)
                        )
                        )
                        )
                        (.one_mul w49)
                        )
                        (.deep w64)
                        )
                        (.mul_one w49)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
                        )
                        )
                        (.deep w67)
                        )
                        (.mul_one w49)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
                        )
                        )
                        (.deep w70)
                      )
                      (.mul_one w49)
                    )
                  )
                )
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                      )
                      (.symm
                        (.assoc w50 w49 w49)
                      )
                    )
                    (.mul
                      (.inv_mul w49)
                      (.refl w49)
                    )
                  )
                  (.one_mul w49)
                )
              )
            )
            (.mul
              (.trans
                (.trans
                  (.comm
                    (.trans
                      (.trans
                        (.comm
                        (.refl w0)
                        (.trans
                        (.comm
                        (.refl w2)
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w2)
                        )
                        )
                        )
                        (.comm_inv_right w0 w3)
                      )
                      (.mul
                        (.inv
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
                        (.trans
                        (.trans
                        (.comm
                        (.inv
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
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w4 w7)
                        )
                        )
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.inv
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
                        )
                        (.comm_inv_left w3 w7)
                        )
                        (.trans
                        (.mul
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
                        )
                        (.comm_inv_right w3 w6)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w3 w5)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w5 w3)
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
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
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
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w13)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w16)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w19)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        )
                      )
                    )
                    (.comm
                      (.refl w0)
                      (.refl w1)
                    )
                  )
                  (.symm
                    (.inv_comm w30 w20)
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
                        (.mul
                        (.inv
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
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        (.comm_mul_right w30 w7 w8)
                      )
                      (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.deep w71)
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.inv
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
                        )
                        (.comm_inv_right w30 w6)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w30 w5)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w5 w30)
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
                        (.refl w0)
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
                        (.mul_one w73)
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.deep w74)
                        )
                        )
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.mul_self w72)
                        )
                        )
                        )
                        (.symm
                        (.assoc w73 w72 w72)
                        )
                        )
                        (.mul
                        (.inv_mul w72)
                        (.refl w72)
                        )
                        )
                        (.one_mul w72)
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
                        (.mul_one w73)
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.deep w74)
                        )
                        )
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.mul_self w72)
                        )
                        )
                        )
                        (.symm
                        (.assoc w73 w72 w72)
                        )
                        )
                        (.mul
                        (.inv_mul w72)
                        (.refl w72)
                        )
                        )
                        (.one_mul w72)
                        )
                        )
                        (.deep w77)
                        )
                        (.mul_one w72)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w73)
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.deep w74)
                        )
                        )
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.mul_self w72)
                        )
                        )
                        )
                        (.symm
                        (.assoc w73 w72 w72)
                        )
                        )
                        (.mul
                        (.inv_mul w72)
                        (.refl w72)
                        )
                        )
                        (.one_mul w72)
                        )
                        )
                        (.deep w80)
                        )
                        (.mul_one w72)
                        )
                        )
                        )
                        (.one_mul w72)
                        )
                        (.deep w82)
                        )
                        (.mul_one w72)
                      )
                    )
                  )
                  (.trans
                    (.trans
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w73)
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.deep w74)
                        )
                        )
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.mul_self w72)
                        )
                        )
                        )
                        (.symm
                        (.assoc w73 w72 w72)
                        )
                      )
                      (.mul
                        (.inv_mul w72)
                        (.refl w72)
                      )
                    )
                    (.one_mul w72)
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
                (.mul
                  (.comm
                    (.comm
                      (.refl w83)
                      (.sq
                        (.refl w1)
                      )
                    )
                    (.sq
                      (.refl w1)
                    )
                  )
                  (.mul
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
                    (.mul
                      (.comm
                        (.comm
                        (.refl w83)
                        (.sq
                        (.refl w1)
                        )
                        )
                        (.sq
                        (.refl w83)
                        )
                      )
                      (.mul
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
                        (.mul
                        (.trans
                        (.trans
                        (.comm
                        (.sq
                        (.refl w1)
                        )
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
                        )
                        (.symm
                        (.inv_comm w85 w37)
                        )
                        )
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.inv
                        (.comm
                        (.refl w2)
                        (.sq
                        (.refl w1)
                        )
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
                        )
                        (.mul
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
                        (.mul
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
                        (.mul
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.sq
                        (.trans
                        (.comm
                        (.refl w2)
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w2)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w3)
                        )
                        )
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w90 w92)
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
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w90 w91)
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
                        (.mul_one w94)
                        )
                        (.mul
                        (.refl w94)
                        (.symm
                        (.deep w95)
                        )
                        )
                        )
                        (.mul
                        (.refl w94)
                        (.symm
                        (.mul_self w93)
                        )
                        )
                        )
                        (.symm
                        (.assoc w94 w93 w93)
                        )
                        )
                        (.mul
                        (.inv_mul w93)
                        (.refl w93)
                        )
                        )
                        (.one_mul w93)
                        )
                        )
                        (.deep w96)
                        )
                        (.mul_one w93)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w94)
                        )
                        (.mul
                        (.refl w94)
                        (.symm
                        (.deep w95)
                        )
                        )
                        )
                        (.mul
                        (.refl w94)
                        (.symm
                        (.mul_self w93)
                        )
                        )
                        )
                        (.symm
                        (.assoc w94 w93 w93)
                        )
                        )
                        (.mul
                        (.inv_mul w93)
                        (.refl w93)
                        )
                        )
                        (.one_mul w93)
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
                        (.refl w2)
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w2)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w3)
                        )
                        )
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w30 w92)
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
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w30 w91)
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
                        (.deep w100)
                        )
                        (.mul_one w97)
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
                        (.mul
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.comm
                        (.refl w2)
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w2)
                        )
                        )
                        (.refl w0)
                        )
                        (.symm
                        (.inv_comm w0 w4)
                        )
                        )
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w0)
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.comm_inv_right w0 w3)
                        )
                        (.mul
                        (.inv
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
                        (.trans
                        (.trans
                        (.comm
                        (.inv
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
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w4 w7)
                        )
                        )
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.inv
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
                        )
                        (.comm_inv_left w3 w7)
                        )
                        (.trans
                        (.mul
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
                        )
                        (.comm_inv_right w3 w6)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w3 w5)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w5 w3)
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
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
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
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w13)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w16)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w19)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        )
                        )
                        )
                        )
                        )
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w90 w21)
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
                        (.mul
                        (.inv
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
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        )
                        (.comm_inv_right w90 w20)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        (.mul
                        (.inv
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
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        (.comm_mul_right w90 w7 w8)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.deep w101)
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        (.inv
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
                        )
                        (.comm_inv_right w90 w6)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w90 w5)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w5 w90)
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
                        (.refl w0)
                        )
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w103)
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.deep w104)
                        )
                        )
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.mul_self w102)
                        )
                        )
                        )
                        (.symm
                        (.assoc w103 w102 w102)
                        )
                        )
                        (.mul
                        (.inv_mul w102)
                        (.refl w102)
                        )
                        )
                        (.one_mul w102)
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
                        (.mul_one w103)
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.deep w104)
                        )
                        )
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.mul_self w102)
                        )
                        )
                        )
                        (.symm
                        (.assoc w103 w102 w102)
                        )
                        )
                        (.mul
                        (.inv_mul w102)
                        (.refl w102)
                        )
                        )
                        (.one_mul w102)
                        )
                        )
                        (.deep w107)
                        )
                        (.mul_one w102)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w103)
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.deep w104)
                        )
                        )
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.mul_self w102)
                        )
                        )
                        )
                        (.symm
                        (.assoc w103 w102 w102)
                        )
                        )
                        (.mul
                        (.inv_mul w102)
                        (.refl w102)
                        )
                        )
                        (.one_mul w102)
                        )
                        )
                        (.deep w110)
                        )
                        (.mul_one w102)
                        )
                        )
                        )
                        (.one_mul w102)
                        )
                        (.deep w112)
                        )
                        (.mul_one w102)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w103)
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.deep w104)
                        )
                        )
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.mul_self w102)
                        )
                        )
                        )
                        (.symm
                        (.assoc w103 w102 w102)
                        )
                        )
                        (.mul
                        (.inv_mul w102)
                        (.refl w102)
                        )
                        )
                        (.one_mul w102)
                        )
                        )
                        (.deep w115)
                        )
                        (.mul_one w102)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w103)
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.deep w104)
                        )
                        )
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.mul_self w102)
                        )
                        )
                        )
                        (.symm
                        (.assoc w103 w102 w102)
                        )
                        )
                        (.mul
                        (.inv_mul w102)
                        (.refl w102)
                        )
                        )
                        (.one_mul w102)
                        )
                        )
                        )
                        (.mul
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.comm
                        (.refl w2)
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w2)
                        )
                        )
                        (.refl w0)
                        )
                        (.symm
                        (.inv_comm w0 w4)
                        )
                        )
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w0)
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.comm_inv_right w0 w3)
                        )
                        (.mul
                        (.inv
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
                        (.trans
                        (.trans
                        (.comm
                        (.inv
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
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w4 w7)
                        )
                        )
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.inv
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
                        )
                        (.comm_inv_left w3 w7)
                        )
                        (.trans
                        (.mul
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
                        )
                        (.comm_inv_right w3 w6)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w3 w5)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w5 w3)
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
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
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
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w13)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w16)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w19)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        )
                        )
                        )
                        )
                        )
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w30 w21)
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
                        (.mul
                        (.inv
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
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        )
                        (.comm_inv_right w30 w20)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.mul
                        (.inv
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
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        (.comm_mul_right w30 w7 w8)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.deep w71)
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.inv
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
                        )
                        (.comm_inv_right w30 w6)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w30 w5)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w5 w30)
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
                        (.refl w0)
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
                        (.mul_one w73)
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.deep w74)
                        )
                        )
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.mul_self w72)
                        )
                        )
                        )
                        (.symm
                        (.assoc w73 w72 w72)
                        )
                        )
                        (.mul
                        (.inv_mul w72)
                        (.refl w72)
                        )
                        )
                        (.one_mul w72)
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
                        (.mul_one w73)
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.deep w74)
                        )
                        )
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.mul_self w72)
                        )
                        )
                        )
                        (.symm
                        (.assoc w73 w72 w72)
                        )
                        )
                        (.mul
                        (.inv_mul w72)
                        (.refl w72)
                        )
                        )
                        (.one_mul w72)
                        )
                        )
                        (.deep w77)
                        )
                        (.mul_one w72)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w73)
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.deep w74)
                        )
                        )
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.mul_self w72)
                        )
                        )
                        )
                        (.symm
                        (.assoc w73 w72 w72)
                        )
                        )
                        (.mul
                        (.inv_mul w72)
                        (.refl w72)
                        )
                        )
                        (.one_mul w72)
                        )
                        )
                        (.deep w80)
                        )
                        (.mul_one w72)
                        )
                        )
                        )
                        (.one_mul w72)
                        )
                        (.deep w82)
                        )
                        (.mul_one w72)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w73)
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.deep w74)
                        )
                        )
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.mul_self w72)
                        )
                        )
                        )
                        (.symm
                        (.assoc w73 w72 w72)
                        )
                        )
                        (.mul
                        (.inv_mul w72)
                        (.refl w72)
                        )
                        )
                        (.one_mul w72)
                        )
                        )
                        (.deep w118)
                        )
                        (.mul_one w72)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w73)
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.deep w74)
                        )
                        )
                        )
                        (.mul
                        (.refl w73)
                        (.symm
                        (.mul_self w72)
                        )
                        )
                        )
                        (.symm
                        (.assoc w73 w72 w72)
                        )
                        )
                        (.mul
                        (.inv_mul w72)
                        (.refl w72)
                        )
                        )
                        (.one_mul w72)
                        )
                        )
                        )
                        (.mul
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.trans
                        (.comm
                        (.refl w0)
                        (.trans
                        (.comm
                        (.refl w2)
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w2)
                        )
                        )
                        )
                        (.comm_inv_right w0 w3)
                        )
                        (.mul
                        (.inv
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
                        (.trans
                        (.trans
                        (.comm
                        (.inv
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
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w4 w7)
                        )
                        )
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.inv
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
                        )
                        (.comm_inv_left w3 w7)
                        )
                        (.trans
                        (.mul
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
                        )
                        (.comm_inv_right w3 w6)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w3 w5)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w5 w3)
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
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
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
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w13)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w16)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        (.deep w19)
                        )
                        (.mul_one w8)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w9)
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.deep w10)
                        )
                        )
                        )
                        (.mul
                        (.refl w9)
                        (.symm
                        (.mul_self w8)
                        )
                        )
                        )
                        (.symm
                        (.assoc w9 w8 w8)
                        )
                        )
                        (.mul
                        (.inv_mul w8)
                        (.refl w8)
                        )
                        )
                        (.one_mul w8)
                        )
                        )
                        )
                        )
                        )
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w90 w20)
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
                        (.mul
                        (.inv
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
                        (.comm
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        )
                        (.comm_mul_right w90 w7 w8)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.deep w101)
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        (.inv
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
                        )
                        (.comm_inv_right w90 w6)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        )
                        (.comm_inv_right w90 w5)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w0)
                        )
                        )
                        (.symm
                        (.inv_comm w5 w90)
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
                        (.refl w0)
                        )
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w103)
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.deep w104)
                        )
                        )
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.mul_self w102)
                        )
                        )
                        )
                        (.symm
                        (.assoc w103 w102 w102)
                        )
                        )
                        (.mul
                        (.inv_mul w102)
                        (.refl w102)
                        )
                        )
                        (.one_mul w102)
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
                        (.mul_one w103)
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.deep w104)
                        )
                        )
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.mul_self w102)
                        )
                        )
                        )
                        (.symm
                        (.assoc w103 w102 w102)
                        )
                        )
                        (.mul
                        (.inv_mul w102)
                        (.refl w102)
                        )
                        )
                        (.one_mul w102)
                        )
                        )
                        (.deep w107)
                        )
                        (.mul_one w102)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w103)
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.deep w104)
                        )
                        )
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.mul_self w102)
                        )
                        )
                        )
                        (.symm
                        (.assoc w103 w102 w102)
                        )
                        )
                        (.mul
                        (.inv_mul w102)
                        (.refl w102)
                        )
                        )
                        (.one_mul w102)
                        )
                        )
                        (.deep w110)
                        )
                        (.mul_one w102)
                        )
                        )
                        )
                        (.one_mul w102)
                        )
                        (.deep w112)
                        )
                        (.mul_one w102)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w103)
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.deep w104)
                        )
                        )
                        )
                        (.mul
                        (.refl w103)
                        (.symm
                        (.mul_self w102)
                        )
                        )
                        )
                        (.symm
                        (.assoc w103 w102 w102)
                        )
                        )
                        (.mul
                        (.inv_mul w102)
                        (.refl w102)
                        )
                        )
                        (.one_mul w102)
                        )
                        )
                        )
                        (.mul
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.comm
                        (.refl w2)
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w2)
                        )
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w4)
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
                        (.refl w2)
                        )
                        )
                        )
                        (.comm_inv_right w1 w3)
                        )
                        (.mul
                        (.inv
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
                        (.trans
                        (.trans
                        (.comm
                        (.inv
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
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w4 w48)
                        )
                        )
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        (.inv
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
                        )
                        (.comm_inv_left w3 w48)
                        )
                        (.trans
                        (.mul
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
                        )
                        (.comm_inv_right w3 w47)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w3 w46)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w2)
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
                        (.inv_comm w46 w3)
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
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
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
                        )
                        )
                        (.deep w54)
                        )
                        (.mul_one w49)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
                        )
                        )
                        (.deep w57)
                        )
                        (.mul_one w49)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
                        )
                        )
                        (.deep w60)
                        )
                        (.mul_one w49)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w50)
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.deep w51)
                        )
                        )
                        )
                        (.mul
                        (.refl w50)
                        (.symm
                        (.mul_self w49)
                        )
                        )
                        )
                        (.symm
                        (.assoc w50 w49 w49)
                        )
                        )
                        (.mul
                        (.inv_mul w49)
                        (.refl w49)
                        )
                        )
                        (.one_mul w49)
                        )
                        )
                        )
                        )
                        )
                        )
                        )
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        (.symm
                        (.inv_comm w90 w62)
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
                        (.mul
                        (.inv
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
                        (.comm_inv_right w90 w61)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        (.mul
                        (.inv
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
                        (.comm_mul_right w90 w48 w49)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.deep w119)
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        (.inv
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
                        )
                        (.comm_inv_right w90 w47)
                        )
                        (.trans
                        (.mul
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
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w90 w46)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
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
                        (.inv_comm w46 w90)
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
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w121)
                        )
                        (.mul
                        (.refl w121)
                        (.symm
                        (.deep w122)
                        )
                        )
                        )
                        (.mul
                        (.refl w121)
                        (.symm
                        (.mul_self w120)
                        )
                        )
                        )
                        (.symm
                        (.assoc w121 w120 w120)
                        )
                        )
                        (.mul
                        (.inv_mul w120)
                        (.refl w120)
                        )
                        )
                        (.one_mul w120)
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
                        (.mul_one w121)
                        )
                        (.mul
                        (.refl w121)
                        (.symm
                        (.deep w122)
                        )
                        )
                        )
                        (.mul
                        (.refl w121)
                        (.symm
                        (.mul_self w120)
                        )
                        )
                        )
                        (.symm
                        (.assoc w121 w120 w120)
                        )
                        )
                        (.mul
                        (.inv_mul w120)
                        (.refl w120)
                        )
                        )
                        (.one_mul w120)
                        )
                        )
                        (.deep w125)
                        )
                        (.mul_one w120)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w121)
                        )
                        (.mul
                        (.refl w121)
                        (.symm
                        (.deep w122)
                        )
                        )
                        )
                        (.mul
                        (.refl w121)
                        (.symm
                        (.mul_self w120)
                        )
                        )
                        )
                        (.symm
                        (.assoc w121 w120 w120)
                        )
                        )
                        (.mul
                        (.inv_mul w120)
                        (.refl w120)
                        )
                        )
                        (.one_mul w120)
                        )
                        )
                        (.deep w128)
                        )
                        (.mul_one w120)
                        )
                        )
                        )
                        (.one_mul w120)
                        )
                        (.deep w130)
                        )
                        (.mul_one w120)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w121)
                        )
                        (.mul
                        (.refl w121)
                        (.symm
                        (.deep w122)
                        )
                        )
                        )
                        (.mul
                        (.refl w121)
                        (.symm
                        (.mul_self w120)
                        )
                        )
                        )
                        (.symm
                        (.assoc w121 w120 w120)
                        )
                        )
                        (.mul
                        (.inv_mul w120)
                        (.refl w120)
                        )
                        )
                        (.one_mul w120)
                        )
                        )
                        (.deep w133)
                        )
                        (.mul_one w120)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w121)
                        )
                        (.mul
                        (.refl w121)
                        (.symm
                        (.deep w122)
                        )
                        )
                        )
                        (.mul
                        (.refl w121)
                        (.symm
                        (.mul_self w120)
                        )
                        )
                        )
                        (.symm
                        (.assoc w121 w120 w120)
                        )
                        )
                        (.mul
                        (.inv_mul w120)
                        (.refl w120)
                        )
                        )
                        (.one_mul w120)
                        )
                        )
                        )
                        (.mul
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
                        (.mul
                        (.trans
                        (.trans
                        (.sq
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
                        )
                        (.symm
                        (.inv_sq w135)
                        )
                        )
                        (.trans
                        (.inv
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
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w137)
                        )
                        (.mul
                        (.refl w137)
                        (.symm
                        (.deep w138)
                        )
                        )
                        )
                        (.mul
                        (.refl w137)
                        (.symm
                        (.mul_self w136)
                        )
                        )
                        )
                        (.symm
                        (.assoc w137 w136 w136)
                        )
                        )
                        (.mul
                        (.inv_mul w136)
                        (.refl w136)
                        )
                        )
                        (.one_mul w136)
                        )
                        )
                        )
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.refl w0)
                        )
                        (.symm
                        (.inv_comm w0 w139)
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
                        (.mul_one w141)
                        )
                        (.mul
                        (.refl w141)
                        (.symm
                        (.deep w142)
                        )
                        )
                        )
                        (.mul
                        (.refl w141)
                        (.symm
                        (.mul_self w140)
                        )
                        )
                        )
                        (.symm
                        (.assoc w141 w140 w140)
                        )
                        )
                        (.mul
                        (.inv_mul w140)
                        (.refl w140)
                        )
                        )
                        (.one_mul w140)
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
                        (.refl w0)
                        )
                        (.symm
                        (.inv_comm w0 w143)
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
                        (.refl w0)
                        (.sq
                        (.refl w1)
                        )
                        )
                        )
                        )
                        )
                        (.comm_inv_right w0 w135)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.inv
                        (.comm
                        (.refl w0)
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
                        (.mul_one w145)
                        )
                        (.mul
                        (.refl w145)
                        (.symm
                        (.deep w146)
                        )
                        )
                        )
                        (.mul
                        (.refl w145)
                        (.symm
                        (.mul_self w144)
                        )
                        )
                        )
                        (.symm
                        (.assoc w145 w144 w144)
                        )
                        )
                        (.mul
                        (.inv_mul w144)
                        (.refl w144)
                        )
                        )
                        (.one_mul w144)
                        )
                        )
                        (.deep w147)
                        )
                        (.mul_one w144)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w145)
                        )
                        (.mul
                        (.refl w145)
                        (.symm
                        (.deep w146)
                        )
                        )
                        )
                        (.mul
                        (.refl w145)
                        (.symm
                        (.mul_self w144)
                        )
                        )
                        )
                        (.symm
                        (.assoc w145 w144 w144)
                        )
                        )
                        (.mul
                        (.inv_mul w144)
                        (.refl w144)
                        )
                        )
                        (.one_mul w144)
                        )
                        )
                        )
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w157)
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
                        (.mul_one w159)
                        )
                        (.mul
                        (.refl w159)
                        (.symm
                        (.deep w160)
                        )
                        )
                        )
                        (.mul
                        (.refl w159)
                        (.symm
                        (.mul_self w158)
                        )
                        )
                        )
                        (.symm
                        (.assoc w159 w158 w158)
                        )
                        )
                        (.mul
                        (.inv_mul w158)
                        (.refl w158)
                        )
                        )
                        (.one_mul w158)
                        )
                        )
                        )
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.refl w2)
                        )
                        (.symm
                        (.inv_comm w2 w161)
                        )
                        )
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
                        )
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.mul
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
                        (.mul
                        (.comm
                        (.refl w83)
                        (.sq
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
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
                        (.sq
                        (.refl w0)
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w170)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w171)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w172)
                        )
                        )
                        (.trans
                        (.inv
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
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w174)
                        )
                        (.mul
                        (.refl w174)
                        (.symm
                        (.deep w175)
                        )
                        )
                        )
                        (.mul
                        (.refl w174)
                        (.symm
                        (.mul_self w173)
                        )
                        )
                        )
                        (.symm
                        (.assoc w174 w173 w173)
                        )
                        )
                        (.mul
                        (.inv_mul w173)
                        (.refl w173)
                        )
                        )
                        (.one_mul w173)
                        )
                        )
                        )
                        (.mul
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
                        (.mul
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
                        (.mul
                        (.trans
                        (.trans
                        (.sq
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.comm
                        (.sq
                        (.refl w0)
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w170)
                        )
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w176)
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
                        (.refl w0)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w1 w171)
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
                        (.refl w0)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w171 w1)
                        )
                        )
                        )
                        (.deep w179)
                        )
                        (.mul_one w182)
                        )
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w182)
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
                        (.symm
                        (.inv_sq w181)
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
                        (.refl w1)
                        (.sq
                        (.refl w0)
                        )
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w180)
                        )
                        )
                        (.trans
                        (.inv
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
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w184)
                        )
                        (.mul
                        (.refl w184)
                        (.symm
                        (.deep w185)
                        )
                        )
                        )
                        (.mul
                        (.refl w184)
                        (.symm
                        (.mul_self w183)
                        )
                        )
                        )
                        (.symm
                        (.assoc w184 w183 w183)
                        )
                        )
                        (.mul
                        (.inv_mul w183)
                        (.refl w183)
                        )
                        )
                        (.one_mul w183)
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
                        (.mul_one w184)
                        )
                        (.mul
                        (.refl w184)
                        (.symm
                        (.deep w185)
                        )
                        )
                        )
                        (.mul
                        (.refl w184)
                        (.symm
                        (.mul_self w183)
                        )
                        )
                        )
                        (.symm
                        (.assoc w184 w183 w183)
                        )
                        )
                        (.mul
                        (.inv_mul w183)
                        (.refl w183)
                        )
                        )
                        (.one_mul w183)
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
                        (.mul_one w184)
                        )
                        (.mul
                        (.refl w184)
                        (.symm
                        (.deep w185)
                        )
                        )
                        )
                        (.mul
                        (.refl w184)
                        (.symm
                        (.mul_self w183)
                        )
                        )
                        )
                        (.symm
                        (.assoc w184 w183 w183)
                        )
                        )
                        (.mul
                        (.inv_mul w183)
                        (.refl w183)
                        )
                        )
                        (.one_mul w183)
                        )
                        )
                        )
                        (.mul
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
                        (.mul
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
                        (.mul
                        (.trans
                        (.trans
                        (.sq
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.comm
                        (.sq
                        (.refl w0)
                        )
                        (.refl w2)
                        )
                        (.symm
                        (.inv_comm w2 w170)
                        )
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w187)
                        )
                        )
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.inv
                        (.comm
                        (.refl w2)
                        (.sq
                        (.refl w0)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w1 w186)
                        )
                        (.trans
                        (.mul
                        (.inv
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
                        (.deep w190)
                        )
                        (.mul_one w193)
                        )
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w193)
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
                        (.refl w2)
                        (.sq
                        (.refl w0)
                        )
                        )
                        (.refl w1)
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w192)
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
                        (.refl w2)
                        (.sq
                        (.refl w0)
                        )
                        )
                        (.refl w1)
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
                        (.mul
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
                        (.mul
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
                        (.mul
                        (.trans
                        (.trans
                        (.sq
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.comm
                        (.sq
                        (.refl w0)
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w170)
                        )
                        )
                        (.refl w2)
                        )
                        (.symm
                        (.inv_comm w2 w176)
                        )
                        )
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w2)
                        (.inv
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w0)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w2 w171)
                        )
                        (.trans
                        (.mul
                        (.inv
                        (.trans
                        (.comm
                        (.refl w2)
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w0)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w171 w2)
                        )
                        )
                        )
                        (.deep w199)
                        )
                        (.mul_one w202)
                        )
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w202)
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
                        (.refl w1)
                        (.sq
                        (.refl w0)
                        )
                        )
                        (.refl w2)
                        )
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w201)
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
                        (.refl w1)
                        (.sq
                        (.refl w0)
                        )
                        )
                        (.refl w2)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w200)
                        )
                        )
                        (.trans
                        (.inv
                        (.sq
                        (.comm
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w0)
                        )
                        )
                        (.refl w2)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w204)
                        )
                        (.mul
                        (.refl w204)
                        (.symm
                        (.deep w205)
                        )
                        )
                        )
                        (.mul
                        (.refl w204)
                        (.symm
                        (.mul_self w203)
                        )
                        )
                        )
                        (.symm
                        (.assoc w204 w203 w203)
                        )
                        )
                        (.mul
                        (.inv_mul w203)
                        (.refl w203)
                        )
                        )
                        (.one_mul w203)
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
                        (.mul_one w204)
                        )
                        (.mul
                        (.refl w204)
                        (.symm
                        (.deep w205)
                        )
                        )
                        )
                        (.mul
                        (.refl w204)
                        (.symm
                        (.mul_self w203)
                        )
                        )
                        )
                        (.symm
                        (.assoc w204 w203 w203)
                        )
                        )
                        (.mul
                        (.inv_mul w203)
                        (.refl w203)
                        )
                        )
                        (.one_mul w203)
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
                        (.mul_one w204)
                        )
                        (.mul
                        (.refl w204)
                        (.symm
                        (.deep w205)
                        )
                        )
                        )
                        (.mul
                        (.refl w204)
                        (.symm
                        (.mul_self w203)
                        )
                        )
                        )
                        (.symm
                        (.assoc w204 w203 w203)
                        )
                        )
                        (.mul
                        (.inv_mul w203)
                        (.refl w203)
                        )
                        )
                        (.one_mul w203)
                        )
                        )
                        )
                        (.mul
                        (.sq
                        (.comm
                        (.comm
                        (.comm
                        (.refl w0)
                        (.refl w1)
                        )
                        (.refl w1)
                        )
                        (.refl w2)
                        )
                        )
                        (.mul
                        (.sq
                        (.comm
                        (.comm
                        (.comm
                        (.refl w83)
                        (.refl w2)
                        )
                        (.refl w1)
                        )
                        (.refl w2)
                        )
                        )
                        (.mul
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.comm
                        (.sq
                        (.refl w0)
                        )
                        (.refl w2)
                        )
                        (.symm
                        (.inv_comm w2 w170)
                        )
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w187)
                        )
                        )
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w1)
                        (.inv
                        (.comm
                        (.refl w2)
                        (.sq
                        (.refl w0)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w1 w186)
                        )
                        (.trans
                        (.mul
                        (.inv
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
                        (.deep w190)
                        )
                        (.mul_one w193)
                        )
                        )
                        )
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w206)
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
                        (.refl w2)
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
                        (.comm_inv_right w1 w193)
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
                        (.refl w2)
                        (.sq
                        (.refl w0)
                        )
                        )
                        (.refl w1)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w1 w192)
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
                        (.deep w215)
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
                        (.deep w218)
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
                        (.mul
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
                        (.mul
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
                        (.mul
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.trans
                        (.comm
                        (.trans
                        (.comm
                        (.sq
                        (.refl w0)
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w170)
                        )
                        )
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w176)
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
                        (.refl w0)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w1 w171)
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
                        (.refl w0)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w171 w1)
                        )
                        )
                        )
                        (.deep w179)
                        )
                        (.mul_one w182)
                        )
                        )
                        )
                        )
                        (.refl w2)
                        )
                        (.symm
                        (.inv_comm w2 w219)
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
                        (.comm_inv_right w2 w182)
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
                        (.comm_inv_right w2 w181)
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
                        (.refl w1)
                        (.sq
                        (.refl w0)
                        )
                        )
                        (.refl w1)
                        )
                        )
                        )
                        (.comm_inv_right w2 w180)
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
                        (.sq
                        (.refl w0)
                        )
                        )
                        (.refl w1)
                        )
                        )
                        (.symm
                        (.inv_comm w180 w2)
                        )
                        )
                        (.trans
                        (.inv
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
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w221)
                        )
                        (.mul
                        (.refl w221)
                        (.symm
                        (.deep w222)
                        )
                        )
                        )
                        (.mul
                        (.refl w221)
                        (.symm
                        (.mul_self w220)
                        )
                        )
                        )
                        (.symm
                        (.assoc w221 w220 w220)
                        )
                        )
                        (.mul
                        (.inv_mul w220)
                        (.refl w220)
                        )
                        )
                        (.one_mul w220)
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
                        (.mul_one w221)
                        )
                        (.mul
                        (.refl w221)
                        (.symm
                        (.deep w222)
                        )
                        )
                        )
                        (.mul
                        (.refl w221)
                        (.symm
                        (.mul_self w220)
                        )
                        )
                        )
                        (.symm
                        (.assoc w221 w220 w220)
                        )
                        )
                        (.mul
                        (.inv_mul w220)
                        (.refl w220)
                        )
                        )
                        (.one_mul w220)
                        )
                        )
                        (.deep w225)
                        )
                        (.mul_one w220)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w221)
                        )
                        (.mul
                        (.refl w221)
                        (.symm
                        (.deep w222)
                        )
                        )
                        )
                        (.mul
                        (.refl w221)
                        (.symm
                        (.mul_self w220)
                        )
                        )
                        )
                        (.symm
                        (.assoc w221 w220 w220)
                        )
                        )
                        (.mul
                        (.inv_mul w220)
                        (.refl w220)
                        )
                        )
                        (.one_mul w220)
                        )
                        )
                        (.deep w228)
                        )
                        (.mul_one w220)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w221)
                        )
                        (.mul
                        (.refl w221)
                        (.symm
                        (.deep w222)
                        )
                        )
                        )
                        (.mul
                        (.refl w221)
                        (.symm
                        (.mul_self w220)
                        )
                        )
                        )
                        (.symm
                        (.assoc w221 w220 w220)
                        )
                        )
                        (.mul
                        (.inv_mul w220)
                        (.refl w220)
                        )
                        )
                        (.one_mul w220)
                        )
                        )
                        (.deep w231)
                        )
                        (.mul_one w220)
                        )
                        )
                        )
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w221)
                        )
                        (.mul
                        (.refl w221)
                        (.symm
                        (.deep w222)
                        )
                        )
                        )
                        (.mul
                        (.refl w221)
                        (.symm
                        (.mul_self w220)
                        )
                        )
                        )
                        (.symm
                        (.assoc w221 w220 w220)
                        )
                        )
                        (.mul
                        (.inv_mul w220)
                        (.refl w220)
                        )
                        )
                        (.one_mul w220)
                        )
                        )
                        )
                        (.mul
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
    )
  )
)

end GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal
