/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using OpenAI Codex
-/
module

public import GQ2.Dyadic.Instances.MpcC6WeightedTracePrefix.Part1
import all GQ2.Dyadic.Instances.MpcC6WeightedTracePrefix.Part1

@[expose] public section

/-!
A checked collection prefix for the reflected class-six Mpc certificate.  The untrusted
generator emits only `CWord.Deriv` constructors; the kernel checks each bounded chunk and the
soundness theorem chains their evaluations.  The endpoint has 51 factors.  Its only depth-three
factors form the remaining restricted-square seam
`[D,B]^2 * [[D,B],B] * [B^2,D]`; this module does not claim that seam vanishes.
-/

namespace GQ2.Dyadic.Instances.MpcC6WeightedTracePrefix

open GQ2.Dyadic.Instances.MpcC6WeightedChecker
open GQ2.Dyadic.Instances.MpcC6WeightedChecker.CWord
open GQ2.Dyadic.Instances.MpcC6WeightedCertificate.Bridge

def trace53 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w196)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.mul
                        (.refl w235)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w241 w674 w692)
                        )
                        (.mul
                        (.swap w241 w674)
                        (.refl w692)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w674)
                        (.refl w241)
                        )
                        (.deep w693)
                        )
                        (.mul_one w694)
                        )
                        (.refl w692)
                        )
                        )
                        (.assoc w674 w241 w692)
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

private theorem trace53_checked : trace53.check = true := by decide

private theorem trace53_sound :
    eval dmModel.val trace53.lhs = eval dmModel.val trace53.rhs :=
  Deriv.sound dmModel trace53 trace53_checked

def trace54 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w196)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w235 w674 w695)
                        )
                        (.mul
                        (.swap w235 w674)
                        (.refl w695)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w674)
                        (.refl w235)
                        )
                        (.deep w696)
                        )
                        (.mul_one w697)
                        )
                        (.refl w695)
                        )
                        )
                        (.assoc w674 w235 w695)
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

private theorem trace54_checked : trace54.check = true := by decide

private theorem trace54_sound :
    eval dmModel.val trace54.lhs = eval dmModel.val trace54.rhs :=
  Deriv.sound dmModel trace54 trace54_checked

def trace55 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w196)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w229 w674 w698)
                        )
                        (.mul
                        (.swap w229 w674)
                        (.refl w698)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w674)
                        (.refl w229)
                        )
                        (.deep w699)
                        )
                        (.mul_one w700)
                        )
                        (.refl w698)
                        )
                        )
                        (.assoc w674 w229 w698)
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

private theorem trace55_checked : trace55.check = true := by decide

private theorem trace55_sound :
    eval dmModel.val trace55.lhs = eval dmModel.val trace55.rhs :=
  Deriv.sound dmModel trace55 trace55_checked

def trace56 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w196)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w223 w674 w701)
                        )
                        (.mul
                        (.swap w223 w674)
                        (.refl w701)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w674)
                        (.refl w223)
                        )
                        (.deep w702)
                        )
                        (.mul_one w703)
                        )
                        (.refl w701)
                        )
                        )
                        (.assoc w674 w223 w701)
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

private theorem trace56_checked : trace56.check = true := by decide

private theorem trace56_sound :
    eval dmModel.val trace56.lhs = eval dmModel.val trace56.rhs :=
  Deriv.sound dmModel trace56 trace56_checked

def trace57 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w196)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w217 w674 w704)
                        )
                        (.mul
                        (.swap w217 w674)
                        (.refl w704)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w674)
                        (.refl w217)
                        )
                        (.deep w705)
                        )
                        (.mul_one w706)
                        )
                        (.refl w704)
                        )
                        )
                        (.assoc w674 w217 w704)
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

private theorem trace57_checked : trace57.check = true := by decide

private theorem trace57_sound :
    eval dmModel.val trace57.lhs = eval dmModel.val trace57.rhs :=
  Deriv.sound dmModel trace57 trace57_checked

def trace58 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w196)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w212 w674 w707)
                        )
                        (.mul
                        (.swap w212 w674)
                        (.refl w707)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w674)
                        (.refl w212)
                        )
                        (.deep w708)
                        )
                        (.mul_one w709)
                        )
                        (.refl w707)
                        )
                        )
                        (.assoc w674 w212 w707)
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

private theorem trace58_checked : trace58.check = true := by decide

private theorem trace58_sound :
    eval dmModel.val trace58.lhs = eval dmModel.val trace58.rhs :=
  Deriv.sound dmModel trace58 trace58_checked

def trace59 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w196)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w416 w674 w710)
                        )
                        (.mul
                        (.swap w416 w674)
                        (.refl w710)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w674)
                        (.refl w416)
                        )
                        (.deep w711)
                        )
                        (.mul_one w712)
                        )
                        (.refl w710)
                        )
                        )
                        (.assoc w674 w416 w710)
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

private theorem trace59_checked : trace59.check = true := by decide

private theorem trace59_sound :
    eval dmModel.val trace59.lhs = eval dmModel.val trace59.rhs :=
  Deriv.sound dmModel trace59 trace59_checked

def trace60 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w196)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w208 w674 w713)
                        )
                        (.mul
                        (.swap w208 w674)
                        (.refl w713)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w674)
                        (.refl w208)
                        )
                        (.deep w714)
                        )
                        (.mul_one w715)
                        )
                        (.refl w713)
                        )
                        )
                        (.assoc w674 w208 w713)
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

private theorem trace60_checked : trace60.check = true := by decide

private theorem trace60_sound :
    eval dmModel.val trace60.lhs = eval dmModel.val trace60.rhs :=
  Deriv.sound dmModel trace60 trace60_checked

def trace61 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w196)
                        (.mul
                        (.refl w200)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w204 w674 w716)
                        )
                        (.mul
                        (.swap w204 w674)
                        (.refl w716)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w674)
                        (.refl w204)
                        )
                        (.deep w717)
                        )
                        (.mul_one w718)
                        )
                        (.refl w716)
                        )
                        )
                        (.assoc w674 w204 w716)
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

private theorem trace61_checked : trace61.check = true := by decide

private theorem trace61_sound :
    eval dmModel.val trace61.lhs = eval dmModel.val trace61.rhs :=
  Deriv.sound dmModel trace61 trace61_checked

def trace62 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w196)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w200 w674 w719)
                        )
                        (.mul
                        (.swap w200 w674)
                        (.refl w719)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w674)
                        (.refl w200)
                        )
                        (.deep w720)
                        )
                        (.mul_one w721)
                        )
                        (.refl w719)
                        )
                        )
                        (.assoc w674 w200 w719)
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

private theorem trace62_checked : trace62.check = true := by decide

private theorem trace62_sound :
    eval dmModel.val trace62.lhs = eval dmModel.val trace62.rhs :=
  Deriv.sound dmModel trace62 trace62_checked

def trace63 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w196 w674 w722)
                        )
                        (.mul
                        (.mul_inv w196)
                        (.refl w722)
                        )
                        )
                        (.one_mul w722)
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

private theorem trace63_checked : trace63.check = true := by decide

private theorem trace63_sound :
    eval dmModel.val trace63.lhs = eval dmModel.val trace63.rhs :=
  Deriv.sound dmModel trace63 trace63_checked

def trace64 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.mul
                        (.refl w235)
                        (.mul
                        (.refl w241)
                        (.mul
                        (.refl w247)
                        (.mul
                        (.refl w252)
                        (.mul
                        (.refl w257)
                        (.mul
                        (.refl w276)
                        (.mul
                        (.symm
                        (.inv_comm w157 w2)
                        )
                        (.refl w677)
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

private theorem trace64_checked : trace64.check = true := by decide

private theorem trace64_sound :
    eval dmModel.val trace64.lhs = eval dmModel.val trace64.rhs :=
  Deriv.sound dmModel trace64 trace64_checked

def trace65 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.mul
                        (.refl w235)
                        (.mul
                        (.refl w241)
                        (.mul
                        (.refl w247)
                        (.mul
                        (.refl w252)
                        (.mul
                        (.refl w257)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w276 w723 w677)
                        )
                        (.mul
                        (.swap w276 w723)
                        (.refl w677)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w723)
                        (.refl w276)
                        )
                        (.deep w724)
                        )
                        (.mul_one w725)
                        )
                        (.refl w677)
                        )
                        )
                        (.assoc w723 w276 w677)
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

private theorem trace65_checked : trace65.check = true := by decide

private theorem trace65_sound :
    eval dmModel.val trace65.lhs = eval dmModel.val trace65.rhs :=
  Deriv.sound dmModel trace65 trace65_checked

def trace66 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.mul
                        (.refl w235)
                        (.mul
                        (.refl w241)
                        (.mul
                        (.refl w247)
                        (.mul
                        (.refl w252)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w257 w723 w726)
                        )
                        (.mul
                        (.swap w257 w723)
                        (.refl w726)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w723)
                        (.refl w257)
                        )
                        (.deep w727)
                        )
                        (.mul_one w728)
                        )
                        (.refl w726)
                        )
                        )
                        (.assoc w723 w257 w726)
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

private theorem trace66_checked : trace66.check = true := by decide

private theorem trace66_sound :
    eval dmModel.val trace66.lhs = eval dmModel.val trace66.rhs :=
  Deriv.sound dmModel trace66 trace66_checked

def trace67 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.mul
                        (.refl w235)
                        (.mul
                        (.refl w241)
                        (.mul
                        (.refl w247)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w252 w723 w729)
                        )
                        (.mul
                        (.swap w252 w723)
                        (.refl w729)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w723)
                        (.refl w252)
                        )
                        (.deep w730)
                        )
                        (.mul_one w731)
                        )
                        (.refl w729)
                        )
                        )
                        (.assoc w723 w252 w729)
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

private theorem trace67_checked : trace67.check = true := by decide

private theorem trace67_sound :
    eval dmModel.val trace67.lhs = eval dmModel.val trace67.rhs :=
  Deriv.sound dmModel trace67 trace67_checked

def trace68 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.mul
                        (.refl w235)
                        (.mul
                        (.refl w241)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w247 w723 w732)
                        )
                        (.mul
                        (.swap w247 w723)
                        (.refl w732)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w723)
                        (.refl w247)
                        )
                        (.deep w733)
                        )
                        (.mul_one w734)
                        )
                        (.refl w732)
                        )
                        )
                        (.assoc w723 w247 w732)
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

private theorem trace68_checked : trace68.check = true := by decide

private theorem trace68_sound :
    eval dmModel.val trace68.lhs = eval dmModel.val trace68.rhs :=
  Deriv.sound dmModel trace68 trace68_checked

def trace69 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.mul
                        (.refl w235)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w241 w723 w735)
                        )
                        (.mul
                        (.swap w241 w723)
                        (.refl w735)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w723)
                        (.refl w241)
                        )
                        (.deep w736)
                        )
                        (.mul_one w737)
                        )
                        (.refl w735)
                        )
                        )
                        (.assoc w723 w241 w735)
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

private theorem trace69_checked : trace69.check = true := by decide

private theorem trace69_sound :
    eval dmModel.val trace69.lhs = eval dmModel.val trace69.rhs :=
  Deriv.sound dmModel trace69 trace69_checked

def trace70 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w235 w723 w738)
                        )
                        (.mul
                        (.swap w235 w723)
                        (.refl w738)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w723)
                        (.refl w235)
                        )
                        (.deep w739)
                        )
                        (.mul_one w740)
                        )
                        (.refl w738)
                        )
                        )
                        (.assoc w723 w235 w738)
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

private theorem trace70_checked : trace70.check = true := by decide

private theorem trace70_sound :
    eval dmModel.val trace70.lhs = eval dmModel.val trace70.rhs :=
  Deriv.sound dmModel trace70 trace70_checked

def trace71 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w229 w723 w741)
                        )
                        (.mul
                        (.swap w229 w723)
                        (.refl w741)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w723)
                        (.refl w229)
                        )
                        (.deep w742)
                        )
                        (.mul_one w743)
                        )
                        (.refl w741)
                        )
                        )
                        (.assoc w723 w229 w741)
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

private theorem trace71_checked : trace71.check = true := by decide

private theorem trace71_sound :
    eval dmModel.val trace71.lhs = eval dmModel.val trace71.rhs :=
  Deriv.sound dmModel trace71 trace71_checked

def trace72 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w223 w723 w744)
                        )
                        (.mul
                        (.swap w223 w723)
                        (.refl w744)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w723)
                        (.refl w223)
                        )
                        (.deep w745)
                        )
                        (.mul_one w746)
                        )
                        (.refl w744)
                        )
                        )
                        (.assoc w723 w223 w744)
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

private theorem trace72_checked : trace72.check = true := by decide

private theorem trace72_sound :
    eval dmModel.val trace72.lhs = eval dmModel.val trace72.rhs :=
  Deriv.sound dmModel trace72 trace72_checked

def trace73 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w217 w723 w747)
                        )
                        (.mul
                        (.swap w217 w723)
                        (.refl w747)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w723)
                        (.refl w217)
                        )
                        (.deep w748)
                        )
                        (.mul_one w749)
                        )
                        (.refl w747)
                        )
                        )
                        (.assoc w723 w217 w747)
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

private theorem trace73_checked : trace73.check = true := by decide

private theorem trace73_sound :
    eval dmModel.val trace73.lhs = eval dmModel.val trace73.rhs :=
  Deriv.sound dmModel trace73 trace73_checked

def trace74 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w212 w723 w750)
                        )
                        (.mul
                        (.swap w212 w723)
                        (.refl w750)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w723)
                        (.refl w212)
                        )
                        (.deep w751)
                        )
                        (.mul_one w752)
                        )
                        (.refl w750)
                        )
                        )
                        (.assoc w723 w212 w750)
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

private theorem trace74_checked : trace74.check = true := by decide

private theorem trace74_sound :
    eval dmModel.val trace74.lhs = eval dmModel.val trace74.rhs :=
  Deriv.sound dmModel trace74 trace74_checked

def trace75 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.mul
                        (.refl w208)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w416 w723 w753)
                        )
                        (.mul
                        (.swap w416 w723)
                        (.refl w753)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w723)
                        (.refl w416)
                        )
                        (.deep w754)
                        )
                        (.mul_one w755)
                        )
                        (.refl w753)
                        )
                        )
                        (.assoc w723 w416 w753)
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

private theorem trace75_checked : trace75.check = true := by decide

private theorem trace75_sound :
    eval dmModel.val trace75.lhs = eval dmModel.val trace75.rhs :=
  Deriv.sound dmModel trace75 trace75_checked

def trace76 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w204)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w208 w723 w756)
                        )
                        (.mul
                        (.swap w208 w723)
                        (.refl w756)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w723)
                        (.refl w208)
                        )
                        (.deep w757)
                        )
                        (.mul_one w758)
                        )
                        (.refl w756)
                        )
                        )
                        (.assoc w723 w208 w756)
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

private theorem trace76_checked : trace76.check = true := by decide

private theorem trace76_sound :
    eval dmModel.val trace76.lhs = eval dmModel.val trace76.rhs :=
  Deriv.sound dmModel trace76 trace76_checked

def trace77 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w204 w723 w759)
                        )
                        (.mul
                        (.mul_inv w204)
                        (.refl w759)
                        )
                        )
                        (.one_mul w759)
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

private theorem trace77_checked : trace77.check = true := by decide

private theorem trace77_sound :
    eval dmModel.val trace77.lhs = eval dmModel.val trace77.rhs :=
  Deriv.sound dmModel trace77 trace77_checked

def trace78 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.mul
                        (.refl w235)
                        (.mul
                        (.refl w241)
                        (.mul
                        (.refl w247)
                        (.mul
                        (.refl w252)
                        (.mul
                        (.refl w257)
                        (.mul
                        (.symm
                        (.inv_comm w162 w2)
                        )
                        (.refl w677)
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

private theorem trace78_checked : trace78.check = true := by decide

private theorem trace78_sound :
    eval dmModel.val trace78.lhs = eval dmModel.val trace78.rhs :=
  Deriv.sound dmModel trace78 trace78_checked

def trace79 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.mul
                        (.refl w235)
                        (.mul
                        (.refl w241)
                        (.mul
                        (.refl w247)
                        (.mul
                        (.refl w252)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w257 w760 w677)
                        )
                        (.mul
                        (.swap w257 w760)
                        (.refl w677)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w760)
                        (.refl w257)
                        )
                        (.deep w761)
                        )
                        (.mul_one w762)
                        )
                        (.refl w677)
                        )
                        )
                        (.assoc w760 w257 w677)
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

private theorem trace79_checked : trace79.check = true := by decide

private theorem trace79_sound :
    eval dmModel.val trace79.lhs = eval dmModel.val trace79.rhs :=
  Deriv.sound dmModel trace79 trace79_checked

def trace80 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.mul
                        (.refl w235)
                        (.mul
                        (.refl w241)
                        (.mul
                        (.refl w247)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w252 w760 w763)
                        )
                        (.mul
                        (.swap w252 w760)
                        (.refl w763)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w760)
                        (.refl w252)
                        )
                        (.deep w764)
                        )
                        (.mul_one w765)
                        )
                        (.refl w763)
                        )
                        )
                        (.assoc w760 w252 w763)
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

private theorem trace80_checked : trace80.check = true := by decide

private theorem trace80_sound :
    eval dmModel.val trace80.lhs = eval dmModel.val trace80.rhs :=
  Deriv.sound dmModel trace80 trace80_checked

def trace81 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.mul
                        (.refl w235)
                        (.mul
                        (.refl w241)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w247 w760 w766)
                        )
                        (.mul
                        (.swap w247 w760)
                        (.refl w766)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w760)
                        (.refl w247)
                        )
                        (.deep w767)
                        )
                        (.mul_one w768)
                        )
                        (.refl w766)
                        )
                        )
                        (.assoc w760 w247 w766)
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

private theorem trace81_checked : trace81.check = true := by decide

private theorem trace81_sound :
    eval dmModel.val trace81.lhs = eval dmModel.val trace81.rhs :=
  Deriv.sound dmModel trace81 trace81_checked

def trace82 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.mul
                        (.refl w235)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w241 w760 w769)
                        )
                        (.mul
                        (.swap w241 w760)
                        (.refl w769)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w760)
                        (.refl w241)
                        )
                        (.deep w770)
                        )
                        (.mul_one w771)
                        )
                        (.refl w769)
                        )
                        )
                        (.assoc w760 w241 w769)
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

private theorem trace82_checked : trace82.check = true := by decide

private theorem trace82_sound :
    eval dmModel.val trace82.lhs = eval dmModel.val trace82.rhs :=
  Deriv.sound dmModel trace82 trace82_checked

def trace83 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.mul
                        (.refl w229)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w235 w760 w772)
                        )
                        (.mul
                        (.swap w235 w760)
                        (.refl w772)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w760)
                        (.refl w235)
                        )
                        (.deep w773)
                        )
                        (.mul_one w774)
                        )
                        (.refl w772)
                        )
                        )
                        (.assoc w760 w235 w772)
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

private theorem trace83_checked : trace83.check = true := by decide

private theorem trace83_sound :
    eval dmModel.val trace83.lhs = eval dmModel.val trace83.rhs :=
  Deriv.sound dmModel trace83 trace83_checked

def trace84 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.mul
                        (.refl w223)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w229 w760 w775)
                        )
                        (.mul
                        (.swap w229 w760)
                        (.refl w775)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w760)
                        (.refl w229)
                        )
                        (.deep w776)
                        )
                        (.mul_one w777)
                        )
                        (.refl w775)
                        )
                        )
                        (.assoc w760 w229 w775)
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

private theorem trace84_checked : trace84.check = true := by decide

private theorem trace84_sound :
    eval dmModel.val trace84.lhs = eval dmModel.val trace84.rhs :=
  Deriv.sound dmModel trace84 trace84_checked

def trace85 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.mul
                        (.refl w217)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w223 w760 w778)
                        )
                        (.mul
                        (.swap w223 w760)
                        (.refl w778)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w760)
                        (.refl w223)
                        )
                        (.deep w779)
                        )
                        (.mul_one w780)
                        )
                        (.refl w778)
                        )
                        )
                        (.assoc w760 w223 w778)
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

private theorem trace85_checked : trace85.check = true := by decide

private theorem trace85_sound :
    eval dmModel.val trace85.lhs = eval dmModel.val trace85.rhs :=
  Deriv.sound dmModel trace85 trace85_checked

def trace86 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.mul
                        (.refl w212)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w217 w760 w781)
                        )
                        (.mul
                        (.swap w217 w760)
                        (.refl w781)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w760)
                        (.refl w217)
                        )
                        (.deep w782)
                        )
                        (.mul_one w783)
                        )
                        (.refl w781)
                        )
                        )
                        (.assoc w760 w217 w781)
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

private theorem trace86_checked : trace86.check = true := by decide

private theorem trace86_sound :
    eval dmModel.val trace86.lhs = eval dmModel.val trace86.rhs :=
  Deriv.sound dmModel trace86 trace86_checked

def trace87 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w208)
                        (.mul
                        (.refl w416)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w212 w760 w784)
                        )
                        (.mul
                        (.swap w212 w760)
                        (.refl w784)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w760)
                        (.refl w212)
                        )
                        (.deep w785)
                        )
                        (.mul_one w786)
                        )
                        (.refl w784)
                        )
                        )
                        (.assoc w760 w212 w784)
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

private theorem trace87_checked : trace87.check = true := by decide

private theorem trace87_sound :
    eval dmModel.val trace87.lhs = eval dmModel.val trace87.rhs :=
  Deriv.sound dmModel trace87 trace87_checked

def trace88 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.mul
      (.refl w88)
      (.mul
        (.refl w9)
        (.mul
          (.refl w46)
          (.mul
            (.refl w25)
            (.mul
              (.refl w27)
              (.mul
                (.refl w27)
                (.mul
                  (.refl w11)
                  (.mul
                    (.refl w42)
                    (.mul
                      (.refl w48)
                      (.mul
                        (.refl w53)
                        (.mul
                        (.refl w324)
                        (.mul
                        (.refl w58)
                        (.mul
                        (.refl w59)
                        (.mul
                        (.refl w326)
                        (.mul
                        (.refl w62)
                        (.mul
                        (.refl w61)
                        (.mul
                        (.refl w68)
                        (.mul
                        (.refl w66)
                        (.mul
                        (.refl w71)
                        (.mul
                        (.refl w98)
                        (.mul
                        (.refl w94)
                        (.mul
                        (.refl w107)
                        (.mul
                        (.refl w103)
                        (.mul
                        (.refl w130)
                        (.mul
                        (.refl w135)
                        (.mul
                        (.refl w164)
                        (.mul
                        (.refl w165)
                        (.mul
                        (.refl w169)
                        (.mul
                        (.refl w173)
                        (.mul
                        (.refl w177)
                        (.mul
                        (.refl w181)
                        (.mul
                        (.refl w185)
                        (.mul
                        (.refl w188)
                        (.mul
                        (.refl w192)
                        (.mul
                        (.refl w200)
                        (.mul
                        (.refl w208)
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w416 w760 w787)
                        )
                        (.mul
                        (.mul_inv w416)
                        (.refl w787)
                        )
                        )
                        (.one_mul w787)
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

private theorem trace88_checked : trace88.check = true := by decide

private theorem trace88_sound :
    eval dmModel.val trace88.lhs = eval dmModel.val trace88.rhs :=
  Deriv.sound dmModel trace88 trace88_checked

def trace89 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w9)
    (.trans
      (.trans
        (.trans
          (.symm
            (.assoc w88 w9 w821)
          )
          (.mul
            (.swap w88 w9)
            (.refl w821)
          )
        )
        (.mul
          (.trans
            (.mul
              (.mul
                (.refl w9)
                (.refl w88)
              )
              (.deep w822)
            )
            (.mul_one w823)
          )
          (.refl w821)
        )
      )
      (.assoc w9 w88 w821)
    )
  )
)

private theorem trace89_checked : trace89.check = true := by decide

private theorem trace89_sound :
    eval dmModel.val trace89.lhs = eval dmModel.val trace89.rhs :=
  Deriv.sound dmModel trace89 trace89_checked

def trace90 : Deriv :=
  (.mul
  (.refl w82)
  (.trans
    (.symm
      (.assoc w9 w9 w824)
    )
    (.mul
      (.mul_self w9)
      (.refl w824)
    )
  )
)

private theorem trace90_checked : trace90.check = true := by decide

private theorem trace90_sound :
    eval dmModel.val trace90.lhs = eval dmModel.val trace90.rhs :=
  Deriv.sound dmModel trace90 trace90_checked

def trace91 : Deriv :=
  (.mul
  (.refl w82)
  (.mul
    (.refl w825)
    (.mul
      (.refl w88)
      (.mul
        (.refl w46)
        (.mul
          (.refl w25)
          (.trans
            (.symm
              (.assoc w27 w27 w817)
            )
            (.mul
              (.mul_self w27)
              (.refl w817)
            )
          )
        )
      )
    )
  )
)

private theorem trace91_checked : trace91.check = true := by decide

private theorem trace91_sound :
    eval dmModel.val trace91.lhs = eval dmModel.val trace91.rhs :=
  Deriv.sound dmModel trace91 trace91_checked

private theorem block0_sound :
    eval dmModel.val trace0.lhs = eval dmModel.val trace7.rhs :=
  calc
    _ = eval dmModel.val trace0.rhs := trace0_sound
    _ = eval dmModel.val trace1.rhs := trace1_sound
    _ = eval dmModel.val trace2.rhs := trace2_sound
    _ = eval dmModel.val trace3.rhs := trace3_sound
    _ = eval dmModel.val trace4.rhs := trace4_sound
    _ = eval dmModel.val trace5.rhs := trace5_sound
    _ = eval dmModel.val trace6.rhs := trace6_sound
    _ = eval dmModel.val trace7.rhs := trace7_sound

private theorem block1_sound :
    eval dmModel.val trace8.lhs = eval dmModel.val trace15.rhs :=
  calc
    _ = eval dmModel.val trace8.rhs := trace8_sound
    _ = eval dmModel.val trace9.rhs := trace9_sound
    _ = eval dmModel.val trace10.rhs := trace10_sound
    _ = eval dmModel.val trace11.rhs := trace11_sound
    _ = eval dmModel.val trace12.rhs := trace12_sound
    _ = eval dmModel.val trace13.rhs := trace13_sound
    _ = eval dmModel.val trace14.rhs := trace14_sound
    _ = eval dmModel.val trace15.rhs := trace15_sound

private theorem block2_sound :
    eval dmModel.val trace16.lhs = eval dmModel.val trace23.rhs :=
  calc
    _ = eval dmModel.val trace16.rhs := trace16_sound
    _ = eval dmModel.val trace17.rhs := trace17_sound
    _ = eval dmModel.val trace18.rhs := trace18_sound
    _ = eval dmModel.val trace19.rhs := trace19_sound
    _ = eval dmModel.val trace20.rhs := trace20_sound
    _ = eval dmModel.val trace21.rhs := trace21_sound
    _ = eval dmModel.val trace22.rhs := trace22_sound
    _ = eval dmModel.val trace23.rhs := trace23_sound

private theorem block3_sound :
    eval dmModel.val trace24.lhs = eval dmModel.val trace31.rhs :=
  calc
    _ = eval dmModel.val trace24.rhs := trace24_sound
    _ = eval dmModel.val trace25.rhs := trace25_sound
    _ = eval dmModel.val trace26.rhs := trace26_sound
    _ = eval dmModel.val trace27.rhs := trace27_sound
    _ = eval dmModel.val trace28.rhs := trace28_sound
    _ = eval dmModel.val trace29.rhs := trace29_sound
    _ = eval dmModel.val trace30.rhs := trace30_sound
    _ = eval dmModel.val trace31.rhs := trace31_sound

private theorem block4_sound :
    eval dmModel.val trace32.lhs = eval dmModel.val trace39.rhs :=
  calc
    _ = eval dmModel.val trace32.rhs := trace32_sound
    _ = eval dmModel.val trace33.rhs := trace33_sound
    _ = eval dmModel.val trace34.rhs := trace34_sound
    _ = eval dmModel.val trace35.rhs := trace35_sound
    _ = eval dmModel.val trace36.rhs := trace36_sound
    _ = eval dmModel.val trace37.rhs := trace37_sound
    _ = eval dmModel.val trace38.rhs := trace38_sound
    _ = eval dmModel.val trace39.rhs := trace39_sound

private theorem block5_sound :
    eval dmModel.val trace40.lhs = eval dmModel.val trace47.rhs :=
  calc
    _ = eval dmModel.val trace40.rhs := trace40_sound
    _ = eval dmModel.val trace41.rhs := trace41_sound
    _ = eval dmModel.val trace42.rhs := trace42_sound
    _ = eval dmModel.val trace43.rhs := trace43_sound
    _ = eval dmModel.val trace44.rhs := trace44_sound
    _ = eval dmModel.val trace45.rhs := trace45_sound
    _ = eval dmModel.val trace46.rhs := trace46_sound
    _ = eval dmModel.val trace47.rhs := trace47_sound

private theorem block6_sound :
    eval dmModel.val trace48.lhs = eval dmModel.val trace55.rhs :=
  calc
    _ = eval dmModel.val trace48.rhs := trace48_sound
    _ = eval dmModel.val trace49.rhs := trace49_sound
    _ = eval dmModel.val trace50.rhs := trace50_sound
    _ = eval dmModel.val trace51.rhs := trace51_sound
    _ = eval dmModel.val trace52.rhs := trace52_sound
    _ = eval dmModel.val trace53.rhs := trace53_sound
    _ = eval dmModel.val trace54.rhs := trace54_sound
    _ = eval dmModel.val trace55.rhs := trace55_sound

private theorem block7_sound :
    eval dmModel.val trace56.lhs = eval dmModel.val trace63.rhs :=
  calc
    _ = eval dmModel.val trace56.rhs := trace56_sound
    _ = eval dmModel.val trace57.rhs := trace57_sound
    _ = eval dmModel.val trace58.rhs := trace58_sound
    _ = eval dmModel.val trace59.rhs := trace59_sound
    _ = eval dmModel.val trace60.rhs := trace60_sound
    _ = eval dmModel.val trace61.rhs := trace61_sound
    _ = eval dmModel.val trace62.rhs := trace62_sound
    _ = eval dmModel.val trace63.rhs := trace63_sound

private theorem block8_sound :
    eval dmModel.val trace64.lhs = eval dmModel.val trace71.rhs :=
  calc
    _ = eval dmModel.val trace64.rhs := trace64_sound
    _ = eval dmModel.val trace65.rhs := trace65_sound
    _ = eval dmModel.val trace66.rhs := trace66_sound
    _ = eval dmModel.val trace67.rhs := trace67_sound
    _ = eval dmModel.val trace68.rhs := trace68_sound
    _ = eval dmModel.val trace69.rhs := trace69_sound
    _ = eval dmModel.val trace70.rhs := trace70_sound
    _ = eval dmModel.val trace71.rhs := trace71_sound

private theorem block9_sound :
    eval dmModel.val trace72.lhs = eval dmModel.val trace79.rhs :=
  calc
    _ = eval dmModel.val trace72.rhs := trace72_sound
    _ = eval dmModel.val trace73.rhs := trace73_sound
    _ = eval dmModel.val trace74.rhs := trace74_sound
    _ = eval dmModel.val trace75.rhs := trace75_sound
    _ = eval dmModel.val trace76.rhs := trace76_sound
    _ = eval dmModel.val trace77.rhs := trace77_sound
    _ = eval dmModel.val trace78.rhs := trace78_sound
    _ = eval dmModel.val trace79.rhs := trace79_sound

private theorem block10_sound :
    eval dmModel.val trace80.lhs = eval dmModel.val trace87.rhs :=
  calc
    _ = eval dmModel.val trace80.rhs := trace80_sound
    _ = eval dmModel.val trace81.rhs := trace81_sound
    _ = eval dmModel.val trace82.rhs := trace82_sound
    _ = eval dmModel.val trace83.rhs := trace83_sound
    _ = eval dmModel.val trace84.rhs := trace84_sound
    _ = eval dmModel.val trace85.rhs := trace85_sound
    _ = eval dmModel.val trace86.rhs := trace86_sound
    _ = eval dmModel.val trace87.rhs := trace87_sound

private theorem block11_sound :
    eval dmModel.val trace88.lhs = eval dmModel.val trace91.rhs :=
  calc
    _ = eval dmModel.val trace88.rhs := trace88_sound
    _ = eval dmModel.val trace89.rhs := trace89_sound
    _ = eval dmModel.val trace90.rhs := trace90_sound
    _ = eval dmModel.val trace91.rhs := trace91_sound

def checkedPrefix : List Deriv :=
  [ trace0, trace1, trace2, trace3, trace4,
    trace5, trace6, trace7, trace8, trace9,
    trace10, trace11, trace12, trace13, trace14,
    trace15, trace16, trace17, trace18, trace19,
    trace20, trace21, trace22, trace23, trace24,
    trace25, trace26, trace27, trace28, trace29,
    trace30, trace31, trace32, trace33, trace34,
    trace35, trace36, trace37, trace38, trace39,
    trace40, trace41, trace42, trace43, trace44,
    trace45, trace46, trace47, trace48, trace49,
    trace50, trace51, trace52, trace53, trace54,
    trace55, trace56, trace57, trace58, trace59,
    trace60, trace61, trace62, trace63, trace64,
    trace65, trace66, trace67, trace68, trace69,
    trace70, trace71, trace72, trace73, trace74,
    trace75, trace76, trace77, trace78, trace79,
    trace80, trace81, trace82, trace83, trace84,
    trace85, trace86, trace87, trace88, trace89,
    trace90, trace91 ]

theorem checkedPrefix_all_checked : checkedPrefix.all Deriv.check = true := by decide

def rightProduct : List CWord → CWord
  | [] => .one
  | [x] => x
  | x :: y :: xs => .mul x (rightProduct (y :: xs))

def endpointFactors : List CWord :=
  [ w82, w825, w88, w46, w25,
    w826, w11, w42, w48, w53,
    w324, w58, w59, w326, w62,
    w61, w68, w66, w71, w98,
    w94, w107, w103, w130, w135,
    w164, w165, w169, w173, w177,
    w181, w185, w188, w192, w200,
    w208, w212, w217, w223, w229,
    w235, w241, w247, w252, w257,
    w268, w262, w295, w291, w287,
    w285 ]

def endpoint : CWord := trace91.rhs

theorem endpointFactors_length : endpointFactors.length = 51 := by decide

theorem endpoint_eq_rightProduct : endpoint = rightProduct endpointFactors := by decide

theorem endpoint_depthThreeFactors :
    endpointFactors.filter (fun w => decide (w.depth = 3)) =
      [ .sq (.comm (.gen .D) (.gen .B)),
        .comm (.comm (.gen .D) (.gen .B)) (.gen .B),
        .comm (.sq (.gen .B)) (.gen .D) ] := by decide

theorem trace0_lhs : trace0.lhs = certificateWord := by decide

private theorem generatedPrefix_sound :
    eval dmModel.val trace0.lhs = eval dmModel.val trace91.rhs :=
  calc
    _ = eval dmModel.val trace7.rhs := block0_sound
    _ = eval dmModel.val trace15.rhs := block1_sound
    _ = eval dmModel.val trace23.rhs := block2_sound
    _ = eval dmModel.val trace31.rhs := block3_sound
    _ = eval dmModel.val trace39.rhs := block4_sound
    _ = eval dmModel.val trace47.rhs := block5_sound
    _ = eval dmModel.val trace55.rhs := block6_sound
    _ = eval dmModel.val trace63.rhs := block7_sound
    _ = eval dmModel.val trace71.rhs := block8_sound
    _ = eval dmModel.val trace79.rhs := block9_sound
    _ = eval dmModel.val trace87.rhs := block10_sound
    _ = eval dmModel.val trace91.rhs := block11_sound

theorem eval_certificateWord_eq_endpoint :
    eval dmModel.val certificateWord = eval dmModel.val endpoint := by
  rw [← trace0_lhs]
  exact generatedPrefix_sound

private def checkedPrefixBlock0 : Deriv :=
  Deriv.chain [trace0, trace1, trace2, trace3, trace4, trace5, trace6, trace7]

private def checkedPrefixBlock1 : Deriv :=
  Deriv.chain [trace8, trace9, trace10, trace11, trace12, trace13, trace14, trace15]

private def checkedPrefixBlock2 : Deriv :=
  Deriv.chain [trace16, trace17, trace18, trace19, trace20, trace21, trace22, trace23]

private def checkedPrefixBlock3 : Deriv :=
  Deriv.chain [trace24, trace25, trace26, trace27, trace28, trace29, trace30, trace31]

private def checkedPrefixBlock4 : Deriv :=
  Deriv.chain [trace32, trace33, trace34, trace35, trace36, trace37, trace38, trace39]

private def checkedPrefixBlock5 : Deriv :=
  Deriv.chain [trace40, trace41, trace42, trace43, trace44, trace45, trace46, trace47]

private def checkedPrefixBlock6 : Deriv :=
  Deriv.chain [trace48, trace49, trace50, trace51, trace52, trace53, trace54, trace55]

private def checkedPrefixBlock7 : Deriv :=
  Deriv.chain [trace56, trace57, trace58, trace59, trace60, trace61, trace62, trace63]

private def checkedPrefixBlock8 : Deriv :=
  Deriv.chain [trace64, trace65, trace66, trace67, trace68, trace69, trace70, trace71]

private def checkedPrefixBlock9 : Deriv :=
  Deriv.chain [trace72, trace73, trace74, trace75, trace76, trace77, trace78, trace79]

private def checkedPrefixBlock10 : Deriv :=
  Deriv.chain [trace80, trace81, trace82, trace83, trace84, trace85, trace86, trace87]

private def checkedPrefixBlock11 : Deriv :=
  Deriv.chain [trace88, trace89, trace90, trace91]

private def checkedPrefixChain : Deriv :=
  Deriv.chain [checkedPrefixBlock0, checkedPrefixBlock1, checkedPrefixBlock2,
    checkedPrefixBlock3, checkedPrefixBlock4, checkedPrefixBlock5,
    checkedPrefixBlock6, checkedPrefixBlock7, checkedPrefixBlock8,
    checkedPrefixBlock9, checkedPrefixBlock10, checkedPrefixBlock11]


private theorem checkedPrefixChain_checked : checkedPrefixChain.check = true := by decide +kernel

private theorem checkedPrefixChain_noRel : checkedPrefixChain.noRel = true := by decide

private theorem checkedPrefixChain_lhs : checkedPrefixChain.lhs = certificateWord := by decide

private theorem checkedPrefixChain_rhs : checkedPrefixChain.rhs = endpoint := by decide

/-- The generated collection prefix uses no presentation relation. -/
theorem eval_certificateWord_eq_endpoint_noRel
    {Q : Type*} [Group Q] (M : DeepModel Q) :
    eval M.val certificateWord = eval M.val endpoint := by
  rw [← checkedPrefixChain_lhs, ← checkedPrefixChain_rhs]
  exact Deriv.soundNoRel M checkedPrefixChain checkedPrefixChain_checked
    checkedPrefixChain_noRel

#print axioms checkedPrefix_all_checked
#print axioms endpoint_depthThreeFactors
#print axioms generatedPrefix_sound
#print axioms eval_certificateWord_eq_endpoint
#print axioms eval_certificateWord_eq_endpoint_noRel

end GQ2.Dyadic.Instances.MpcC6WeightedTracePrefix
