/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using OpenAI Codex
-/

module

public import GQ2.Dyadic.Instances.MpcInitialRelatorBaseTrace.Part4
import all GQ2.Dyadic.Instances.MpcInitialRelatorBaseTrace.Part1
import all GQ2.Dyadic.Instances.MpcInitialRelatorBaseTrace.Part2
import all GQ2.Dyadic.Instances.MpcInitialRelatorBaseTrace.Part3
import all GQ2.Dyadic.Instances.MpcInitialRelatorBaseTrace.Part4

@[expose] public section

/-!
Kernel-checked cutoff-four replays of the five sparse initial-relator absorption identities.
The external collector only emitted `Deriv` terms; every public equality below follows from
`Deriv.check4` and `Deriv.sound4`.
-/

namespace GQ2.Dyadic.Instances.MpcInitialRelatorBaseTrace

open GQ2 GQ2.Dyadic GQ2.Roe.Labute
open GQ2.Dyadic.MarkedCore
open GQ2.Dyadic.Instances.MpcBld
open GQ2.Dyadic.Instances.MpcOrb
open GQ2.Dyadic.Instances.MpcWord
open GQ2.Dyadic.Instances.MpcC6WeightedChecker
open GQ2.Dyadic.Instances.MpcC6WeightedChecker.CWord
open GQ2.Dyadic.Instances.MpcInitialRelatorBaseChecker

private def unD2Trace49 : Deriv :=
  (.mul
    (.refl w640)
    (.mul
      (.refl w457)
      (.mul
        (.refl w698)
        (.mul
          (.refl w640)
          (.mul
            (.refl w866)
            (.mul
              (.refl w698)
              (.mul
                (.refl w875)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w642 w880 w1618)
                      )
                      (.mul
                        (.swap w642 w880)
                        (.refl w1618)
                      )
                    )
                    (.mul
                      (.trans
                        (.mul
                        (.mul
                        (.refl w880)
                        (.refl w642)
                        )
                        (.deep w884)
                        )
                        (.mul_one w885)
                      )
                      (.refl w1618)
                    )
                  )
                  (.assoc w880 w642 w1618)
                )
              )
            )
          )
        )
      )
    )
  )

private theorem unD2Trace49_checked :
    unD2Trace49.check4 = true := by decide

private theorem unD2Trace49_sound :
    eval dmModel4.val unD2Trace49.lhs =
      eval dmModel4.val unD2Trace49.rhs :=
  Deriv.sound4 dmModel4 unD2Trace49 unD2Trace49_checked

private def unD2Trace50 : Deriv :=
  (.mul
    (.refl w640)
    (.mul
      (.refl w457)
      (.trans
        (.trans
          (.trans
            (.symm
              (.assoc w698 w640 w1627)
            )
            (.mul
              (.swap w698 w640)
              (.refl w1627)
            )
          )
          (.mul
            (.trans
              (.mul
                (.mul
                  (.refl w640)
                  (.refl w698)
                )
                (.deep w868)
              )
              (.mul_one w869)
            )
            (.refl w1627)
          )
        )
        (.assoc w640 w698 w1627)
      )
    )
  )

private theorem unD2Trace50_checked :
    unD2Trace50.check4 = true := by decide

private theorem unD2Trace50_sound :
    eval dmModel4.val unD2Trace50.lhs =
      eval dmModel4.val unD2Trace50.rhs :=
  Deriv.sound4 dmModel4 unD2Trace50 unD2Trace50_checked

private def unD2Trace51 : Deriv :=
  (.mul
    (.refl w640)
    (.mul
      (.refl w457)
      (.mul
        (.refl w640)
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w698 w866 w1626)
              )
              (.mul
                (.swap w698 w866)
                (.refl w1626)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w866)
                    (.refl w698)
                  )
                  (.deep w870)
                )
                (.mul_one w871)
              )
              (.refl w1626)
            )
          )
          (.assoc w866 w698 w1626)
        )
      )
    )
  )

private theorem unD2Trace51_checked :
    unD2Trace51.check4 = true := by decide

private theorem unD2Trace51_sound :
    eval dmModel4.val unD2Trace51.lhs =
      eval dmModel4.val unD2Trace51.rhs :=
  Deriv.sound4 dmModel4 unD2Trace51 unD2Trace51_checked

private def unD2Trace52 : Deriv :=
  (.mul
    (.refl w640)
    (.mul
      (.refl w457)
      (.mul
        (.refl w640)
        (.mul
          (.refl w866)
          (.mul
            (.refl w698)
            (.trans
              (.trans
                (.trans
                  (.symm
                    (.assoc w698 w875 w1624)
                  )
                  (.mul
                    (.swap w698 w875)
                    (.refl w1624)
                  )
                )
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w875)
                        (.refl w698)
                      )
                      (.deep w1239)
                    )
                    (.mul_one w1240)
                  )
                  (.refl w1624)
                )
              )
              (.assoc w875 w698 w1624)
            )
          )
        )
      )
    )
  )

private theorem unD2Trace52_checked :
    unD2Trace52.check4 = true := by decide

private theorem unD2Trace52_sound :
    eval dmModel4.val unD2Trace52.lhs =
      eval dmModel4.val unD2Trace52.rhs :=
  Deriv.sound4 dmModel4 unD2Trace52 unD2Trace52_checked

private def unD2Trace53 : Deriv :=
  (.mul
    (.refl w640)
    (.mul
      (.refl w457)
      (.mul
        (.refl w640)
        (.mul
          (.refl w866)
          (.mul
            (.refl w698)
            (.mul
              (.refl w875)
              (.trans
                (.trans
                  (.trans
                    (.symm
                      (.assoc w698 w880 w1623)
                    )
                    (.mul
                      (.swap w698 w880)
                      (.refl w1623)
                    )
                  )
                  (.mul
                    (.trans
                      (.mul
                        (.mul
                        (.refl w880)
                        (.refl w698)
                        )
                        (.deep w1241)
                      )
                      (.mul_one w1242)
                    )
                    (.refl w1623)
                  )
                )
                (.assoc w880 w698 w1623)
              )
            )
          )
        )
      )
    )
  )

private theorem unD2Trace53_checked :
    unD2Trace53.check4 = true := by decide

private theorem unD2Trace53_sound :
    eval dmModel4.val unD2Trace53.lhs =
      eval dmModel4.val unD2Trace53.rhs :=
  Deriv.sound4 dmModel4 unD2Trace53 unD2Trace53_checked

private def unD2Trace54 : Deriv :=
  (.mul
    (.refl w640)
    (.trans
      (.trans
        (.trans
          (.symm
            (.assoc w457 w640 w1632)
          )
          (.mul
            (.swap w457 w640)
            (.refl w1632)
          )
        )
        (.mul
          (.trans
            (.mul
              (.mul
                (.refl w640)
                (.refl w457)
              )
              (.deep w1633)
            )
            (.mul_one w1634)
          )
          (.refl w1632)
        )
      )
      (.assoc w640 w457 w1632)
    )
  )

private theorem unD2Trace54_checked :
    unD2Trace54.check4 = true := by decide

private theorem unD2Trace54_sound :
    eval dmModel4.val unD2Trace54.lhs =
      eval dmModel4.val unD2Trace54.rhs :=
  Deriv.sound4 dmModel4 unD2Trace54 unD2Trace54_checked

private def unD2Trace55 : Deriv :=
  (.mul
    (.refl w640)
    (.mul
      (.refl w640)
      (.trans
        (.trans
          (.trans
            (.symm
              (.assoc w457 w866 w1631)
            )
            (.mul
              (.swap w457 w866)
              (.refl w1631)
            )
          )
          (.mul
            (.trans
              (.mul
                (.mul
                  (.refl w866)
                  (.refl w457)
                )
                (.deep w1635)
              )
              (.mul_one w1636)
            )
            (.refl w1631)
          )
        )
        (.assoc w866 w457 w1631)
      )
    )
  )

private theorem unD2Trace55_checked :
    unD2Trace55.check4 = true := by decide

private theorem unD2Trace55_sound :
    eval dmModel4.val unD2Trace55.lhs =
      eval dmModel4.val unD2Trace55.rhs :=
  Deriv.sound4 dmModel4 unD2Trace55 unD2Trace55_checked

private def unD2Trace56 : Deriv :=
  (.mul
    (.refl w640)
    (.mul
      (.refl w640)
      (.mul
        (.refl w866)
        (.mul
          (.refl w457)
          (.trans
            (.trans
              (.trans
                (.symm
                  (.assoc w698 w875 w1629)
                )
                (.mul
                  (.swap w698 w875)
                  (.refl w1629)
                )
              )
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w875)
                      (.refl w698)
                    )
                    (.deep w1239)
                  )
                  (.mul_one w1240)
                )
                (.refl w1629)
              )
            )
            (.assoc w875 w698 w1629)
          )
        )
      )
    )
  )

private theorem unD2Trace56_checked :
    unD2Trace56.check4 = true := by decide

private theorem unD2Trace56_sound :
    eval dmModel4.val unD2Trace56.lhs =
      eval dmModel4.val unD2Trace56.rhs :=
  Deriv.sound4 dmModel4 unD2Trace56 unD2Trace56_checked

private def unD2Trace57 : Deriv :=
  (.mul
    (.refl w640)
    (.mul
      (.refl w640)
      (.mul
        (.refl w866)
        (.mul
          (.refl w457)
          (.mul
            (.refl w875)
            (.trans
              (.trans
                (.trans
                  (.symm
                    (.assoc w698 w880 w1628)
                  )
                  (.mul
                    (.swap w698 w880)
                    (.refl w1628)
                  )
                )
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w880)
                        (.refl w698)
                      )
                      (.deep w1241)
                    )
                    (.mul_one w1242)
                  )
                  (.refl w1628)
                )
              )
              (.assoc w880 w698 w1628)
            )
          )
        )
      )
    )
  )

private theorem unD2Trace57_checked :
    unD2Trace57.check4 = true := by decide

private theorem unD2Trace57_sound :
    eval dmModel4.val unD2Trace57.lhs =
      eval dmModel4.val unD2Trace57.rhs :=
  Deriv.sound4 dmModel4 unD2Trace57 unD2Trace57_checked

private def unD2Trace58 : Deriv :=
  (.mul
    (.refl w640)
    (.mul
      (.refl w640)
      (.mul
        (.refl w866)
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w457 w875 w1638)
              )
              (.mul
                (.swap w457 w875)
                (.refl w1638)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w875)
                    (.refl w457)
                  )
                  (.deep w1639)
                )
                (.mul_one w1640)
              )
              (.refl w1638)
            )
          )
          (.assoc w875 w457 w1638)
        )
      )
    )
  )

private theorem unD2Trace58_checked :
    unD2Trace58.check4 = true := by decide

private theorem unD2Trace58_sound :
    eval dmModel4.val unD2Trace58.lhs =
      eval dmModel4.val unD2Trace58.rhs :=
  Deriv.sound4 dmModel4 unD2Trace58 unD2Trace58_checked

private def unD2Trace59 : Deriv :=
  (.mul
    (.refl w640)
    (.mul
      (.refl w640)
      (.mul
        (.refl w866)
        (.mul
          (.refl w875)
          (.trans
            (.trans
              (.trans
                (.symm
                  (.assoc w457 w880 w1637)
                )
                (.mul
                  (.swap w457 w880)
                  (.refl w1637)
                )
              )
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w880)
                      (.refl w457)
                    )
                    (.deep w1641)
                  )
                  (.mul_one w1642)
                )
                (.refl w1637)
              )
            )
            (.assoc w880 w457 w1637)
          )
        )
      )
    )
  )

private theorem unD2Trace59_checked :
    unD2Trace59.check4 = true := by decide

private theorem unD2Trace59_sound :
    eval dmModel4.val unD2Trace59.lhs =
      eval dmModel4.val unD2Trace59.rhs :=
  Deriv.sound4 dmModel4 unD2Trace59 unD2Trace59_checked

private def unD2Trace60 : Deriv :=
  (.mul
    (.refl w640)
    (.mul
      (.refl w640)
      (.trans
        (.trans
          (.trans
            (.symm
              (.assoc w866 w875 w1644)
            )
            (.mul
              (.swap w866 w875)
              (.refl w1644)
            )
          )
          (.mul
            (.trans
              (.mul
                (.mul
                  (.refl w875)
                  (.refl w866)
                )
                (.deep w1277)
              )
              (.mul_one w1278)
            )
            (.refl w1644)
          )
        )
        (.assoc w875 w866 w1644)
      )
    )
  )

private theorem unD2Trace60_checked :
    unD2Trace60.check4 = true := by decide

private theorem unD2Trace60_sound :
    eval dmModel4.val unD2Trace60.lhs =
      eval dmModel4.val unD2Trace60.rhs :=
  Deriv.sound4 dmModel4 unD2Trace60 unD2Trace60_checked

private def unD2Trace61 : Deriv :=
  (.symm
    (.assoc w640 w640 w1646)
  )

private theorem unD2Trace61_checked :
    unD2Trace61.check4 = true := by decide

private theorem unD2Trace61_sound :
    eval dmModel4.val unD2Trace61.lhs =
      eval dmModel4.val unD2Trace61.rhs :=
  Deriv.sound4 dmModel4 unD2Trace61 unD2Trace61_checked

private def unD2Trace62 : Deriv :=
  (.mul
    (.mul_self w640)
    (.refl w1646)
  )

private theorem unD2Trace62_checked :
    unD2Trace62.check4 = true := by decide

private theorem unD2Trace62_sound :
    eval dmModel4.val unD2Trace62.lhs =
      eval dmModel4.val unD2Trace62.rhs :=
  Deriv.sound4 dmModel4 unD2Trace62 unD2Trace62_checked

private def unD2Trace63 : Deriv :=
  (.mul
    (.deep w669)
    (.refl w1646)
  )

private theorem unD2Trace63_checked :
    unD2Trace63.check4 = true := by decide

private theorem unD2Trace63_sound :
    eval dmModel4.val unD2Trace63.lhs =
      eval dmModel4.val unD2Trace63.rhs :=
  Deriv.sound4 dmModel4 unD2Trace63 unD2Trace63_checked

private def unD2Trace64 : Deriv :=
  (.one_mul w1646)

private theorem unD2Trace64_checked :
    unD2Trace64.check4 = true := by decide

private theorem unD2Trace64_sound :
    eval dmModel4.val unD2Trace64.lhs =
      eval dmModel4.val unD2Trace64.rhs :=
  Deriv.sound4 dmModel4 unD2Trace64 unD2Trace64_checked

private def unD2Trace65 : Deriv :=
  (.mul
    (.refl w875)
    (.mul
      (.refl w866)
      (.mul
        (.refl w880)
        (.mul
          (.refl w457)
          (.trans
            (.trans
              (.trans
                (.symm
                  (.assoc w698 w698 w1623)
                )
                (.mul
                  (.mul_self w698)
                  (.refl w1623)
                )
              )
              (.mul
                (.deep w700)
                (.refl w1623)
              )
            )
            (.one_mul w1623)
          )
        )
      )
    )
  )

private theorem unD2Trace65_checked :
    unD2Trace65.check4 = true := by decide

private theorem unD2Trace65_sound :
    eval dmModel4.val unD2Trace65.lhs =
      eval dmModel4.val unD2Trace65.rhs :=
  Deriv.sound4 dmModel4 unD2Trace65 unD2Trace65_checked

private def unD2Trace66 : Deriv :=
  (.mul
    (.refl w875)
    (.mul
      (.refl w866)
      (.mul
        (.refl w880)
        (.mul
          (.refl w457)
          (.trans
            (.trans
              (.trans
                (.symm
                  (.assoc w642 w642 w1617)
                )
                (.mul
                  (.mul_self w642)
                  (.refl w1617)
                )
              )
              (.mul
                (.deep w644)
                (.refl w1617)
              )
            )
            (.one_mul w1617)
          )
        )
      )
    )
  )

private theorem unD2Trace66_checked :
    unD2Trace66.check4 = true := by decide

private theorem unD2Trace66_sound :
    eval dmModel4.val unD2Trace66.lhs =
      eval dmModel4.val unD2Trace66.rhs :=
  Deriv.sound4 dmModel4 unD2Trace66 unD2Trace66_checked

private def unD2Trace67 : Deriv :=
  (.mul
    (.refl w875)
    (.mul
      (.refl w866)
      (.mul
        (.refl w880)
        (.mul
          (.refl w457)
          (.trans
            (.trans
              (.trans
                (.symm
                  (.assoc w1492 w1492 w1588)
                )
                (.mul
                  (.mul_self w1492)
                  (.refl w1588)
                )
              )
              (.mul
                (.deep w1499)
                (.refl w1588)
              )
            )
            (.one_mul w1588)
          )
        )
      )
    )
  )

private theorem unD2Trace67_checked :
    unD2Trace67.check4 = true := by decide

private theorem unD2Trace67_sound :
    eval dmModel4.val unD2Trace67.lhs =
      eval dmModel4.val unD2Trace67.rhs :=
  Deriv.sound4 dmModel4 unD2Trace67 unD2Trace67_checked

def unD2Trace68 : Deriv :=
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.mul
              (.mul
                (.mul
                  (.trans
                    (.sq_mul w22 w449)
                    (.trans
                      (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.sq
                        (.comm
                        (.refl w2)
                        (.refl w5)
                        )
                        )
                        (.sq
                        (.comm
                        (.refl w11)
                        (.refl w8)
                        )
                        )
                        )
                        (.deep w1647)
                        )
                        (.mul_one w1588)
                        )
                        (.deep w1648)
                      )
                      (.mul_one w1588)
                    )
                  )
                  (.trans
                    (.comm_mul_left w22 w449 w2)
                    (.mul
                      (.trans
                        (.mul
                        (.comm
                        (.comm
                        (.refl w2)
                        (.refl w5)
                        )
                        (.refl w2)
                        )
                        (.deep w1649)
                        )
                        (.mul_one w640)
                      )
                      (.comm
                        (.comm
                        (.refl w11)
                        (.refl w8)
                        )
                        (.refl w2)
                      )
                    )
                  )
                )
                (.trans
                  (.comm_mul_left w22 w449 w5)
                  (.mul
                    (.trans
                      (.mul
                        (.comm
                        (.comm
                        (.refl w2)
                        (.refl w5)
                        )
                        (.refl w5)
                        )
                        (.deep w1650)
                      )
                      (.mul_one w875)
                    )
                    (.comm
                      (.comm
                        (.refl w11)
                        (.refl w8)
                      )
                      (.refl w5)
                    )
                  )
                )
              )
              (.comm
                (.comm
                  (.refl w11)
                  (.refl w8)
                )
                (.refl w8)
              )
            )
            (.comm
              (.refl w2)
              (.comm
                (.refl w2)
                (.refl w5)
              )
            )
          )
          (.deep w14)
        )
        (.mul_one w1654)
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
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w639)
                        (.refl w804)
                        )
                        (.mul
                        (.refl w640)
                        (.refl w866)
                        )
                        )
                        (.trans
                        (.assoc w639 w804 w867)
                        (.mul
                        (.refl w639)
                        (.refl w1655)
                        )
                        )
                        )
                        (.mul
                        (.refl w875)
                        (.refl w880)
                        )
                        )
                        (.trans
                        (.assoc w639 w1655 w881)
                        (.mul
                        (.refl w639)
                        (.trans
                        (.assoc w804 w867 w881)
                        (.mul
                        (.refl w804)
                        (.trans
                        (.assoc w640 w866 w881)
                        (.mul
                        (.refl w640)
                        (.refl w1656)
                        )
                        )
                        )
                        )
                        )
                        )
                        )
                        (.refl w457)
                        )
                        (.trans
                        (.assoc w639 w1658 w457)
                        (.mul
                        (.refl w639)
                        (.trans
                        (.assoc w804 w1657 w457)
                        (.mul
                        (.refl w804)
                        (.trans
                        (.assoc w640 w1656 w457)
                        (.mul
                        (.refl w640)
                        (.trans
                        (.assoc w866 w881 w457)
                        (.mul
                        (.refl w866)
                        (.trans
                        (.assoc w875 w880 w457)
                        (.mul
                        (.refl w875)
                        (.refl w1642)
                        )
                        )
                        )
                        )
                        )
                        )
                        )
                        )
                        )
                        )
                        )
                        (.refl w1369)
                        )
                        (.trans
                        (.assoc w639 w1662 w1369)
                        (.mul
                        (.refl w639)
                        (.trans
                        (.assoc w804 w1661 w1369)
                        (.mul
                        (.refl w804)
                        (.trans
                        (.assoc w640 w1660 w1369)
                        (.mul
                        (.refl w640)
                        (.trans
                        (.assoc w866 w1659 w1369)
                        (.mul
                        (.refl w866)
                        (.trans
                        (.assoc w875 w1642 w1369)
                        (.mul
                        (.refl w875)
                        (.trans
                        (.assoc w880 w457 w1369)
                        (.mul
                        (.refl w880)
                        (.refl w1663)
                        )
                        )
                        )
                        )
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
                        (.sq
                        (.comm
                        (.refl w2)
                        (.refl w5)
                        )
                        )
                        (.mul
                        (.sq
                        (.comm
                        (.refl w11)
                        (.refl w8)
                        )
                        )
                        (.mul
                        (.comm
                        (.comm
                        (.refl w2)
                        (.refl w5)
                        )
                        (.refl w2)
                        )
                        (.mul
                        (.comm
                        (.comm
                        (.refl w11)
                        (.refl w8)
                        )
                        (.refl w2)
                        )
                        (.mul
                        (.comm
                        (.comm
                        (.refl w2)
                        (.refl w5)
                        )
                        (.refl w5)
                        )
                        (.mul
                        (.comm
                        (.comm
                        (.refl w11)
                        (.refl w8)
                        )
                        (.refl w5)
                        )
                        (.mul
                        (.comm
                        (.comm
                        (.refl w11)
                        (.refl w8)
                        )
                        (.refl w8)
                        )
                        (.trans
                        (.trans
                        (.comm
                        (.refl w2)
                        (.comm
                        (.refl w2)
                        (.refl w5)
                        )
                        )
                        (.symm
                        (.inv_comm w22 w2)
                        )
                        )
                        (.trans
                        (.inv
                        (.comm
                        (.comm
                        (.refl w2)
                        (.refl w5)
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
                        (.mul_one w1388)
                        )
                        (.mul
                        (.refl w1388)
                        (.symm
                        (.deep w669)
                        )
                        )
                        )
                        (.mul
                        (.refl w1388)
                        (.symm
                        (.mul_self w640)
                        )
                        )
                        )
                        (.symm
                        (.assoc w1388 w640 w640)
                        )
                        )
                        (.mul
                        (.inv_mul w640)
                        (.refl w640)
                        )
                        )
                        (.one_mul w640)
                        )
                        )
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
                        (.refl w639)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w804 w640 w1667)
                        )
                        (.mul
                        (.swap w804 w640)
                        (.refl w1667)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w640)
                        (.refl w804)
                        )
                        (.deep w958)
                        )
                        (.mul_one w959)
                        )
                        (.refl w1667)
                        )
                        )
                        (.assoc w640 w804 w1667)
                        )
                        )
                        )
                        (.mul
                        (.refl w639)
                        (.mul
                        (.refl w640)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w804 w866 w1666)
                        )
                        (.mul
                        (.swap w804 w866)
                        (.refl w1666)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w866)
                        (.refl w804)
                        )
                        (.deep w960)
                        )
                        (.mul_one w961)
                        )
                        (.refl w1666)
                        )
                        )
                        (.assoc w866 w804 w1666)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w639)
                        (.mul
                        (.refl w640)
                        (.mul
                        (.refl w866)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w804 w875 w1665)
                        )
                        (.mul
                        (.swap w804 w875)
                        (.refl w1665)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w875)
                        (.refl w804)
                        )
                        (.deep w964)
                        )
                        (.mul_one w965)
                        )
                        (.refl w1665)
                        )
                        )
                        (.assoc w875 w804 w1665)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w639)
                        (.mul
                        (.refl w640)
                        (.mul
                        (.refl w866)
                        (.mul
                        (.refl w875)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w804 w880 w1664)
                        )
                        (.mul
                        (.swap w804 w880)
                        (.refl w1664)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w880)
                        (.refl w804)
                        )
                        (.deep w966)
                        )
                        (.mul_one w967)
                        )
                        (.refl w1664)
                        )
                        )
                        (.assoc w880 w804 w1664)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w639)
                        (.mul
                        (.refl w640)
                        (.mul
                        (.refl w866)
                        (.mul
                        (.refl w875)
                        (.mul
                        (.refl w880)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w804 w457 w640)
                        )
                        (.mul
                        (.swap w804 w457)
                        (.refl w640)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w457)
                        (.refl w804)
                        )
                        (.deep w1507)
                        )
                        (.mul_one w1508)
                        )
                        (.refl w640)
                        )
                        )
                        (.assoc w457 w804 w640)
                        )
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w639)
                        (.mul
                        (.refl w640)
                        (.mul
                        (.refl w866)
                        (.mul
                        (.refl w875)
                        (.mul
                        (.refl w880)
                        (.mul
                        (.refl w457)
                        (.trans
                        (.swap w804 w640)
                        (.trans
                        (.mul
                        (.mul
                        (.refl w640)
                        (.refl w804)
                        )
                        (.deep w958)
                        )
                        (.mul_one w959)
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
                        (.symm
                        (.assoc w639 w640 w1671)
                        )
                        (.mul
                        (.swap w639 w640)
                        (.refl w1671)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w640)
                        (.refl w639)
                        )
                        (.deep w645)
                        )
                        (.mul_one w646)
                        )
                        (.refl w1671)
                        )
                        )
                        (.assoc w640 w639 w1671)
                        )
                        )
                        (.mul
                        (.refl w640)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w639 w866 w1670)
                        )
                        (.mul
                        (.swap w639 w866)
                        (.refl w1670)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w866)
                        (.refl w639)
                        )
                        (.deep w1086)
                        )
                        (.mul_one w1087)
                        )
                        (.refl w1670)
                        )
                        )
                        (.assoc w866 w639 w1670)
                        )
                        )
                        )
                        (.mul
                        (.refl w640)
                        (.mul
                        (.refl w866)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w639 w875 w1669)
                        )
                        (.mul
                        (.swap w639 w875)
                        (.refl w1669)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w875)
                        (.refl w639)
                        )
                        (.deep w1088)
                        )
                        (.mul_one w1089)
                        )
                        (.refl w1669)
                        )
                        )
                        (.assoc w875 w639 w1669)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w640)
                        (.mul
                        (.refl w866)
                        (.mul
                        (.refl w875)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w639 w880 w1668)
                        )
                        (.mul
                        (.swap w639 w880)
                        (.refl w1668)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w880)
                        (.refl w639)
                        )
                        (.deep w1090)
                        )
                        (.mul_one w1091)
                        )
                        (.refl w1668)
                        )
                        )
                        (.assoc w880 w639 w1668)
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w640)
                        (.mul
                        (.refl w866)
                        (.mul
                        (.refl w875)
                        (.mul
                        (.refl w880)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w639 w457 w959)
                        )
                        (.mul
                        (.swap w639 w457)
                        (.refl w959)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w457)
                        (.refl w639)
                        )
                        (.deep w1574)
                        )
                        (.mul_one w1575)
                        )
                        (.refl w959)
                        )
                        )
                        (.assoc w457 w639 w959)
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w640)
                      (.mul
                        (.refl w866)
                        (.mul
                        (.refl w875)
                        (.mul
                        (.refl w880)
                        (.mul
                        (.refl w457)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w639 w640 w804)
                        )
                        (.mul
                        (.swap w639 w640)
                        (.refl w804)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w640)
                        (.refl w639)
                        )
                        (.deep w645)
                        )
                        (.mul_one w646)
                        )
                        (.refl w804)
                        )
                        )
                        (.assoc w640 w639 w804)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w640)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w866 w875 w1674)
                        )
                        (.mul
                        (.swap w866 w875)
                        (.refl w1674)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w875)
                        (.refl w866)
                        )
                        (.deep w1277)
                        )
                        (.mul_one w1278)
                        )
                        (.refl w1674)
                        )
                      )
                      (.assoc w875 w866 w1674)
                    )
                  )
                )
                (.mul
                  (.refl w640)
                  (.mul
                    (.refl w875)
                    (.mul
                      (.refl w866)
                      (.mul
                        (.refl w880)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w457 w640 w1588)
                        )
                        (.mul
                        (.swap w457 w640)
                        (.refl w1588)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w640)
                        (.refl w457)
                        )
                        (.deep w1633)
                        )
                        (.mul_one w1634)
                        )
                        (.refl w1588)
                        )
                        )
                        (.assoc w640 w457 w1588)
                        )
                      )
                    )
                  )
                )
              )
              (.mul
                (.refl w640)
                (.mul
                  (.refl w875)
                  (.mul
                    (.refl w866)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w880 w640 w1675)
                        )
                        (.mul
                        (.swap w880 w640)
                        (.refl w1675)
                        )
                        )
                        (.mul
                        (.trans
                        (.mul
                        (.mul
                        (.refl w640)
                        (.refl w880)
                        )
                        (.deep w1458)
                        )
                        (.mul_one w1459)
                        )
                        (.refl w1675)
                        )
                      )
                      (.assoc w640 w880 w1675)
                    )
                  )
                )
              )
            )
            (.mul
              (.refl w640)
              (.mul
                (.refl w875)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w866 w640 w1676)
                      )
                      (.mul
                        (.swap w866 w640)
                        (.refl w1676)
                      )
                    )
                    (.mul
                      (.trans
                        (.mul
                        (.mul
                        (.refl w640)
                        (.refl w866)
                        )
                        (.deep w1466)
                        )
                        (.mul_one w867)
                      )
                      (.refl w1676)
                    )
                  )
                  (.assoc w640 w866 w1676)
                )
              )
            )
          )
          (.mul
            (.refl w640)
            (.trans
              (.trans
                (.trans
                  (.symm
                    (.assoc w875 w640 w1677)
                  )
                  (.mul
                    (.swap w875 w640)
                    (.refl w1677)
                  )
                )
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w640)
                        (.refl w875)
                      )
                      (.deep w1476)
                    )
                    (.mul_one w1477)
                  )
                  (.refl w1677)
                )
              )
              (.assoc w640 w875 w1677)
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w640 w640 w1678)
              )
              (.mul
                (.mul_self w640)
                (.refl w1678)
              )
            )
            (.mul
              (.deep w669)
              (.refl w1678)
            )
          )
          (.one_mul w1678)
        )
      )
    )
  )

private theorem unD2Trace68_checked :
    unD2Trace68.check4 = true := by decide

private theorem unD2Trace68_sound :
    eval dmModel4.val unD2Trace68.lhs =
      eval dmModel4.val unD2Trace68.rhs :=
  Deriv.sound4 dmModel4 unD2Trace68 unD2Trace68_checked

private theorem unD2Block0_sound :
    eval dmModel4.val unD2Trace0.lhs =
      eval dmModel4.val unD2Trace7.rhs :=
  calc
    _ = eval dmModel4.val unD2Trace0.rhs := unD2Trace0_sound
    _ = eval dmModel4.val unD2Trace1.rhs := unD2Trace1_sound
    _ = eval dmModel4.val unD2Trace2.rhs := unD2Trace2_sound
    _ = eval dmModel4.val unD2Trace3.rhs := unD2Trace3_sound
    _ = eval dmModel4.val unD2Trace4.rhs := unD2Trace4_sound
    _ = eval dmModel4.val unD2Trace5.rhs := unD2Trace5_sound
    _ = eval dmModel4.val unD2Trace6.rhs := unD2Trace6_sound
    _ = eval dmModel4.val unD2Trace7.rhs := unD2Trace7_sound

private theorem unD2Block1_sound :
    eval dmModel4.val unD2Trace8.lhs =
      eval dmModel4.val unD2Trace15.rhs :=
  calc
    _ = eval dmModel4.val unD2Trace8.rhs := unD2Trace8_sound
    _ = eval dmModel4.val unD2Trace9.rhs := unD2Trace9_sound
    _ = eval dmModel4.val unD2Trace10.rhs := unD2Trace10_sound
    _ = eval dmModel4.val unD2Trace11.rhs := unD2Trace11_sound
    _ = eval dmModel4.val unD2Trace12.rhs := unD2Trace12_sound
    _ = eval dmModel4.val unD2Trace13.rhs := unD2Trace13_sound
    _ = eval dmModel4.val unD2Trace14.rhs := unD2Trace14_sound
    _ = eval dmModel4.val unD2Trace15.rhs := unD2Trace15_sound

private theorem unD2Block2_sound :
    eval dmModel4.val unD2Trace16.lhs =
      eval dmModel4.val unD2Trace23.rhs :=
  calc
    _ = eval dmModel4.val unD2Trace16.rhs := unD2Trace16_sound
    _ = eval dmModel4.val unD2Trace17.rhs := unD2Trace17_sound
    _ = eval dmModel4.val unD2Trace18.rhs := unD2Trace18_sound
    _ = eval dmModel4.val unD2Trace19.rhs := unD2Trace19_sound
    _ = eval dmModel4.val unD2Trace20.rhs := unD2Trace20_sound
    _ = eval dmModel4.val unD2Trace21.rhs := unD2Trace21_sound
    _ = eval dmModel4.val unD2Trace22.rhs := unD2Trace22_sound
    _ = eval dmModel4.val unD2Trace23.rhs := unD2Trace23_sound

private theorem unD2Block3_sound :
    eval dmModel4.val unD2Trace24.lhs =
      eval dmModel4.val unD2Trace31.rhs :=
  calc
    _ = eval dmModel4.val unD2Trace24.rhs := unD2Trace24_sound
    _ = eval dmModel4.val unD2Trace25.rhs := unD2Trace25_sound
    _ = eval dmModel4.val unD2Trace26.rhs := unD2Trace26_sound
    _ = eval dmModel4.val unD2Trace27.rhs := unD2Trace27_sound
    _ = eval dmModel4.val unD2Trace28.rhs := unD2Trace28_sound
    _ = eval dmModel4.val unD2Trace29.rhs := unD2Trace29_sound
    _ = eval dmModel4.val unD2Trace30.rhs := unD2Trace30_sound
    _ = eval dmModel4.val unD2Trace31.rhs := unD2Trace31_sound

private theorem unD2Block4_sound :
    eval dmModel4.val unD2Trace32.lhs =
      eval dmModel4.val unD2Trace39.rhs :=
  calc
    _ = eval dmModel4.val unD2Trace32.rhs := unD2Trace32_sound
    _ = eval dmModel4.val unD2Trace33.rhs := unD2Trace33_sound
    _ = eval dmModel4.val unD2Trace34.rhs := unD2Trace34_sound
    _ = eval dmModel4.val unD2Trace35.rhs := unD2Trace35_sound
    _ = eval dmModel4.val unD2Trace36.rhs := unD2Trace36_sound
    _ = eval dmModel4.val unD2Trace37.rhs := unD2Trace37_sound
    _ = eval dmModel4.val unD2Trace38.rhs := unD2Trace38_sound
    _ = eval dmModel4.val unD2Trace39.rhs := unD2Trace39_sound

private theorem unD2Block5_sound :
    eval dmModel4.val unD2Trace40.lhs =
      eval dmModel4.val unD2Trace47.rhs :=
  calc
    _ = eval dmModel4.val unD2Trace40.rhs := unD2Trace40_sound
    _ = eval dmModel4.val unD2Trace41.rhs := unD2Trace41_sound
    _ = eval dmModel4.val unD2Trace42.rhs := unD2Trace42_sound
    _ = eval dmModel4.val unD2Trace43.rhs := unD2Trace43_sound
    _ = eval dmModel4.val unD2Trace44.rhs := unD2Trace44_sound
    _ = eval dmModel4.val unD2Trace45.rhs := unD2Trace45_sound
    _ = eval dmModel4.val unD2Trace46.rhs := unD2Trace46_sound
    _ = eval dmModel4.val unD2Trace47.rhs := unD2Trace47_sound

private theorem unD2Block6_sound :
    eval dmModel4.val unD2Trace48.lhs =
      eval dmModel4.val unD2Trace55.rhs :=
  calc
    _ = eval dmModel4.val unD2Trace48.rhs := unD2Trace48_sound
    _ = eval dmModel4.val unD2Trace49.rhs := unD2Trace49_sound
    _ = eval dmModel4.val unD2Trace50.rhs := unD2Trace50_sound
    _ = eval dmModel4.val unD2Trace51.rhs := unD2Trace51_sound
    _ = eval dmModel4.val unD2Trace52.rhs := unD2Trace52_sound
    _ = eval dmModel4.val unD2Trace53.rhs := unD2Trace53_sound
    _ = eval dmModel4.val unD2Trace54.rhs := unD2Trace54_sound
    _ = eval dmModel4.val unD2Trace55.rhs := unD2Trace55_sound

private theorem unD2Block7_sound :
    eval dmModel4.val unD2Trace56.lhs =
      eval dmModel4.val unD2Trace63.rhs :=
  calc
    _ = eval dmModel4.val unD2Trace56.rhs := unD2Trace56_sound
    _ = eval dmModel4.val unD2Trace57.rhs := unD2Trace57_sound
    _ = eval dmModel4.val unD2Trace58.rhs := unD2Trace58_sound
    _ = eval dmModel4.val unD2Trace59.rhs := unD2Trace59_sound
    _ = eval dmModel4.val unD2Trace60.rhs := unD2Trace60_sound
    _ = eval dmModel4.val unD2Trace61.rhs := unD2Trace61_sound
    _ = eval dmModel4.val unD2Trace62.rhs := unD2Trace62_sound
    _ = eval dmModel4.val unD2Trace63.rhs := unD2Trace63_sound

private theorem unD2Block8_sound :
    eval dmModel4.val unD2Trace64.lhs =
      eval dmModel4.val unD2Trace68.rhs :=
  calc
    _ = eval dmModel4.val unD2Trace64.rhs := unD2Trace64_sound
    _ = eval dmModel4.val unD2Trace65.rhs := unD2Trace65_sound
    _ = eval dmModel4.val unD2Trace66.rhs := unD2Trace66_sound
    _ = eval dmModel4.val unD2Trace67.rhs := unD2Trace67_sound
    _ = eval dmModel4.val unD2Trace68.rhs := unD2Trace68_sound

private theorem unD2_generated_sound :
    eval dmModel4.val unD2Trace0.lhs =
      eval dmModel4.val unD2Trace68.rhs :=
  calc
    _ = eval dmModel4.val unD2Trace7.rhs := unD2Block0_sound
    _ = eval dmModel4.val unD2Trace15.rhs := unD2Block1_sound
    _ = eval dmModel4.val unD2Trace23.rhs := unD2Block2_sound
    _ = eval dmModel4.val unD2Trace31.rhs := unD2Block3_sound
    _ = eval dmModel4.val unD2Trace39.rhs := unD2Block4_sound
    _ = eval dmModel4.val unD2Trace47.rhs := unD2Block5_sound
    _ = eval dmModel4.val unD2Trace55.rhs := unD2Block6_sound
    _ = eval dmModel4.val unD2Trace63.rhs := unD2Block7_sound
    _ = eval dmModel4.val unD2Trace68.rhs := unD2Block8_sound

theorem unD2Trace_lhs : unD2Trace0.lhs = unD2Lhs := by decide

theorem unD2Trace_rhs : unD2Trace68.rhs = unD2Rhs := by decide

theorem eval_unD2 :
    eval dmModel4.val unD2Lhs = eval dmModel4.val unD2Rhs := by
  rw [← unD2Trace_lhs, ← unD2Trace_rhs]
  exact unD2_generated_sound

private noncomputable def baseIncr
    (us ut um un : (DM 2 0 : Type)) : (DM 2 0 : Type) :=
  us ^ 2 * commP us (dmA 2 0) * commP us (dmB 2 0) *
    commP um (dmD 2 0) * commP (dmA 2 0) ut * commP (dmC 2 0) un

theorem level_utC2 :
    levelMk (DM 2 0 : Type) 4
        (mpcBldIncr 1 1 1 (dmC 2 0 ^ 2) 1 1) =
      levelMk (DM 2 0 : Type) 4
        (mpcBldIncr 1 1
          (commP (dmA 2 0) (dmC 2 0))
          (commP (dmA 2 0) (dmC 2 0) * commP (dmB 2 0) (dmC 2 0))
          1
          (commP (dmA 2 0) (dmB 2 0) * commP (dmA 2 0) (dmC 2 0))) := by
  have hl : eval dmVal4 utC2Lhs =
      baseIncr 1 (dmC 2 0 ^ 2) 1 1 := by rfl
  have hr : eval dmVal4 utC2Rhs =
      baseIncr
        (commP (dmA 2 0) (dmC 2 0))
        (commP (dmA 2 0) (dmC 2 0) * commP (dmB 2 0) (dmC 2 0))
        1
        (commP (dmA 2 0) (dmB 2 0) * commP (dmA 2 0) (dmC 2 0)) := by rfl
  have h := eval_utC2
  rw [eval_dmModel4, eval_dmModel4] at h
  rw [hl, hr] at h
  simpa only [baseIncr, mpcBldIncr, mpcWordLetB, mpcWordLetD, mul_one] using h

theorem level_utD2 :
    levelMk (DM 2 0 : Type) 4
        (mpcBldIncr 1 1 1 (dmD 2 0 ^ 2) 1 1) =
      levelMk (DM 2 0 : Type) 4
        (mpcBldIncr 1 1
          (commP (dmA 2 0) (dmD 2 0))
          (commP (dmA 2 0) (dmD 2 0) * commP (dmB 2 0) (dmD 2 0))
          (commP (dmA 2 0) (dmB 2 0) * commP (dmA 2 0) (dmD 2 0))
          1) := by
  have hl : eval dmVal4 utD2Lhs =
      baseIncr 1 (dmD 2 0 ^ 2) 1 1 := by rfl
  have hr : eval dmVal4 utD2Rhs =
      baseIncr
        (commP (dmA 2 0) (dmD 2 0))
        (commP (dmA 2 0) (dmD 2 0) * commP (dmB 2 0) (dmD 2 0))
        (commP (dmA 2 0) (dmB 2 0) * commP (dmA 2 0) (dmD 2 0))
        1 := by rfl
  have h := eval_utD2
  rw [eval_dmModel4, eval_dmModel4] at h
  rw [hl, hr] at h
  simpa only [baseIncr, mpcBldIncr, mpcWordLetB, mpcWordLetD, mul_one] using h

theorem level_umB2 :
    levelMk (DM 2 0 : Type) 4
        (mpcBldIncr 1 1 1 1 (dmB 2 0 ^ 2) 1) =
      levelMk (DM 2 0 : Type) 4
        (mpcBldIncr 1 1
          (commP (dmA 2 0) (dmD 2 0) * commP (dmB 2 0) (dmD 2 0))
          1 (commP (dmC 2 0) (dmD 2 0)) 1) := by
  have hl : eval dmVal4 umB2Lhs =
      baseIncr 1 1 (dmB 2 0 ^ 2) 1 := by rfl
  have hr : eval dmVal4 umB2Rhs =
      baseIncr
        (commP (dmA 2 0) (dmD 2 0) * commP (dmB 2 0) (dmD 2 0))
        1 (commP (dmC 2 0) (dmD 2 0)) 1 := by rfl
  have h := eval_umB2
  rw [eval_dmModel4, eval_dmModel4] at h
  rw [hl, hr] at h
  simpa only [baseIncr, mpcBldIncr, mpcWordLetB, mpcWordLetD, mul_one] using h

theorem level_umC2 :
    levelMk (DM 2 0 : Type) 4
        (mpcBldIncr 1 1 1 1 (dmC 2 0 ^ 2) 1) =
      levelMk (DM 2 0 : Type) 4
        (mpcBldIncr 1 1
          (((commP (dmA 2 0) (dmB 2 0) * commP (dmA 2 0) (dmC 2 0)) *
            commP (dmB 2 0) (dmC 2 0)) * commP (dmC 2 0) (dmD 2 0))
          (commP (dmA 2 0) (dmB 2 0)) 1 (dmB 2 0 ^ 2)) := by
  have hl : eval dmVal4 umC2Lhs =
      baseIncr 1 1 (dmC 2 0 ^ 2) 1 := by rfl
  have hr : eval dmVal4 umC2Rhs =
      baseIncr
        (((commP (dmA 2 0) (dmB 2 0) * commP (dmA 2 0) (dmC 2 0)) *
          commP (dmB 2 0) (dmC 2 0)) * commP (dmC 2 0) (dmD 2 0))
        (commP (dmA 2 0) (dmB 2 0)) 1 (dmB 2 0 ^ 2) := by rfl
  have h := eval_umC2
  rw [eval_dmModel4, eval_dmModel4] at h
  rw [hl, hr] at h
  simpa only [baseIncr, mpcBldIncr, mpcWordLetB, mpcWordLetD, mul_one] using h

theorem level_unD2 :
    levelMk (DM 2 0 : Type) 4
        (mpcBldIncr 1 1 1 1 1 (dmD 2 0 ^ 2)) =
      levelMk (DM 2 0 : Type) 4
        (mpcBldIncr 1 1
          (commP (dmA 2 0) (dmB 2 0) * commP (dmC 2 0) (dmD 2 0))
          (commP (dmA 2 0) (dmB 2 0))
          (commP (dmC 2 0) (dmD 2 0)) 1) := by
  have hl : eval dmVal4 unD2Lhs =
      baseIncr 1 1 1 (dmD 2 0 ^ 2) := by rfl
  have hr : eval dmVal4 unD2Rhs =
      baseIncr
        (commP (dmA 2 0) (dmB 2 0) * commP (dmC 2 0) (dmD 2 0))
        (commP (dmA 2 0) (dmB 2 0))
        (commP (dmC 2 0) (dmD 2 0)) 1 := by rfl
  have h := eval_unD2
  rw [eval_dmModel4, eval_dmModel4] at h
  rw [hl, hr] at h
  simpa only [baseIncr, mpcBldIncr, mpcWordLetB, mpcWordLetD, mul_one] using h


#print axioms eval_utC2
#print axioms eval_utD2
#print axioms eval_umB2
#print axioms eval_umC2
#print axioms eval_unD2

end GQ2.Dyadic.Instances.MpcInitialRelatorBaseTrace
