/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using OpenAI Codex
-/
module

public import GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part4
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part1
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part2
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part3
import all GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal.Part4

@[expose] public section

/-!
Part 5 of 8 of `GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal`,
which documents the whole.  The parts share their private declarations through `import all`.
-/

namespace GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal

open GQ2 GQ2.Roe.Labute
open GQ2.Dyadic.Instances.MpcC6WeightedChecker
open GQ2.Dyadic.Instances.MpcC6WeightedChecker.CWord
open GQ2.Dyadic.Instances.MpcMk
open GQ2.Dyadic.Instances.MpcMkC6

private theorem rowTrace28_kill : evalList dmModel rowFactors28 = 1 := by
  calc
    evalList dmModel rowFactors28 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors28) :=
      (eval_rightProduct dmModel rowFactors28).symm
    _ = eval dmModel.val rowTrace28.lhs := by rw [rowTrace28_lhs]
    _ = eval dmModel.val rowTrace28.rhs := rowTrace28_sound
    _ = 1 := by rw [rowTrace28_rhs]; rfl

/- Row 29: source relation 3211, shape `restrict`. -/
def rowTrace29 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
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
          (.deep w1559)
        )
        (.mul_one w1562)
      )
      (.trans
        (.mul
          (.refl w1560)
          (.refl w1561)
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
                  (.mul_self w5)
                )
                (.refl w0)
              )
              (.comm_mul_left w5 w5 w0)
            )
            (.symm
              (.mul_self w1558)
            )
          )
          (.refl w1559)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w1558)
                      (.refl w1559)
                    )
                    (.refl w1558)
                  )
                  (.trans
                    (.assoc w1558 w1559 w1558)
                    (.mul
                      (.refl w1558)
                      (.refl w1563)
                    )
                  )
                )
                (.mul
                  (.refl w1558)
                  (.refl w1558)
                )
              )
              (.trans
                (.assoc w1558 w1563 w1564)
                (.mul
                  (.refl w1558)
                  (.trans
                    (.assoc w1559 w1558 w1564)
                    (.mul
                      (.refl w1559)
                      (.refl w1565)
                    )
                  )
                )
              )
            )
            (.refl w1559)
          )
          (.trans
            (.assoc w1558 w1566 w1559)
            (.mul
              (.refl w1558)
              (.trans
                (.assoc w1559 w1565 w1559)
                (.mul
                  (.refl w1559)
                  (.trans
                    (.assoc w1558 w1564 w1559)
                    (.mul
                      (.refl w1558)
                      (.trans
                        (.assoc w1558 w1558 w1559)
                        (.mul
                        (.refl w1558)
                        (.refl w1567)
                        )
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
                        (.refl w1571)
                        (.mul
                        (.refl w1558)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1559 w1558 w1568)
                        )
                        (.mul
                        (.swap w1559 w1558)
                        (.refl w1568)
                        )
                        )
                        (.assoc w1567 w1572 w1568)
                        )
                        (.assoc w1558 w1559 w1573)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w1558 w1558 w1574)
                        )
                        (.mul
                        (.mul_self w1558)
                        (.refl w1574)
                        )
                        )
                        )
                        (.mul
                        (.refl w1561)
                        (.mul
                        (.refl w1559)
                        (.mul
                        (.refl w1572)
                        (.mul
                        (.refl w1558)
                        (.trans
                        (.swap w1558 w1559)
                        (.assoc w1559 w1558 w1575)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1561)
                        (.mul
                        (.refl w1559)
                        (.mul
                        (.refl w1572)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1558 w1559 w1576)
                        )
                        (.mul
                        (.swap w1558 w1559)
                        (.refl w1576)
                        )
                        )
                        (.assoc w1563 w1575 w1576)
                        )
                        (.assoc w1559 w1558 w1577)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1561)
                        (.mul
                        (.refl w1559)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1572 w1559 w1578)
                        )
                        (.mul
                        (.swap w1572 w1559)
                        (.refl w1578)
                        )
                        )
                        (.assoc w1579 w1580 w1578)
                        )
                        (.assoc w1559 w1572 w1581)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1561)
                        (.trans
                        (.symm
                        (.assoc w1559 w1559 w1582)
                        )
                        (.mul
                        (.mul_self w1559)
                        (.refl w1582)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1561)
                        (.mul
                        (.refl w1583)
                        (.mul
                        (.refl w1572)
                        (.mul
                        (.refl w1580)
                        (.mul
                        (.refl w1558)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1575 w1558 w1575)
                        )
                        (.mul
                        (.swap w1575 w1558)
                        (.refl w1575)
                        )
                        )
                        (.assoc w1576 w1584 w1575)
                        )
                        (.assoc w1558 w1575 w1585)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1561)
                      (.mul
                        (.refl w1583)
                        (.mul
                        (.refl w1572)
                        (.mul
                        (.refl w1580)
                        (.trans
                        (.symm
                        (.assoc w1558 w1558 w1586)
                        )
                        (.mul
                        (.mul_self w1558)
                        (.refl w1586)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1561)
                    (.mul
                      (.refl w1583)
                      (.mul
                        (.refl w1572)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1580 w1561 w1586)
                        )
                        (.mul
                        (.swap w1580 w1561)
                        (.refl w1586)
                        )
                        )
                        (.assoc w1587 w1588 w1586)
                        )
                        (.assoc w1561 w1580 w1589)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1561)
                  (.mul
                    (.refl w1583)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1572 w1561 w1590)
                        )
                        (.mul
                        (.swap w1572 w1561)
                        (.refl w1590)
                        )
                        )
                        (.assoc w1591 w1592 w1590)
                      )
                      (.assoc w1561 w1572 w1593)
                    )
                  )
                )
              )
              (.mul
                (.refl w1561)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1583 w1561 w1594)
                      )
                      (.mul
                        (.swap w1583 w1561)
                        (.refl w1594)
                      )
                    )
                    (.assoc w1595 w1596 w1594)
                  )
                  (.assoc w1561 w1583 w1597)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1561 w1561 w1598)
              )
              (.mul
                (.mul_self w1561)
                (.refl w1598)
              )
            )
          )
          (.mul
            (.refl w1599)
            (.mul
              (.refl w1583)
              (.mul
                (.refl w1596)
                (.mul
                  (.refl w1572)
                  (.mul
                    (.refl w1592)
                    (.mul
                      (.refl w1580)
                      (.mul
                        (.refl w1588)
                        (.mul
                        (.refl w1575)
                        (.trans
                        (.swap w1584 w1575)
                        (.assoc w1575 w1584 w1600)
                        )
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
          (.refl w1599)
          (.mul
            (.refl w1583)
            (.mul
              (.refl w1596)
              (.mul
                (.refl w1572)
                (.mul
                  (.refl w1592)
                  (.mul
                    (.refl w1580)
                    (.mul
                      (.refl w1588)
                      (.trans
                        (.symm
                        (.assoc w1575 w1575 w1601)
                        )
                        (.mul
                        (.mul_self w1575)
                        (.refl w1601)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
    (.deep w1610)
  )
)

private def rowFactors29 : List CWord :=
  [ w140, w1561 ]

private theorem rowTrace29_checked : rowTrace29.check = true := by decide

private theorem rowTrace29_sound :
    eval dmModel.val rowTrace29.lhs = eval dmModel.val rowTrace29.rhs :=
  Deriv.sound dmModel rowTrace29 rowTrace29_checked

private theorem rowTrace29_lhs :
    rowTrace29.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors29 := by decide

private theorem rowTrace29_rhs : rowTrace29.rhs = (.one : CWord) := by decide

private theorem rowTrace29_kill : evalList dmModel rowFactors29 = 1 := by
  calc
    evalList dmModel rowFactors29 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors29) :=
      (eval_rightProduct dmModel rowFactors29).symm
    _ = eval dmModel.val rowTrace29.lhs := by rw [rowTrace29_lhs]
    _ = eval dmModel.val rowTrace29.rhs := rowTrace29_sound
    _ = 1 := by rw [rowTrace29_rhs]; rfl

/- Row 30: source relation 3231, shape `restrict`. -/
def rowTrace30 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.comm
                  (.refl w0)
                  (.sq
                    (.refl w1)
                  )
                )
              )
              (.refl w0)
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
          (.deep w1612)
        )
        (.mul_one w1615)
      )
      (.trans
        (.mul
          (.refl w1613)
          (.refl w1614)
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.sq
                  (.comm
                    (.refl w0)
                    (.sq
                      (.refl w1)
                    )
                  )
                )
                (.refl w0)
              )
              (.symm
                (.inv_comm w0 w135)
              )
            )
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
  )
  (.trans
    (.trans
      (.trans
        (.mul
          (.mul
            (.trans
              (.comm
                (.symm
                  (.mul_self w134)
                )
                (.refl w0)
              )
              (.comm_mul_left w134 w134 w0)
            )
            (.symm
              (.mul_self w1611)
            )
          )
          (.refl w1612)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w1611)
                      (.refl w1612)
                    )
                    (.refl w1611)
                  )
                  (.trans
                    (.assoc w1611 w1612 w1611)
                    (.mul
                      (.refl w1611)
                      (.refl w1616)
                    )
                  )
                )
                (.mul
                  (.refl w1611)
                  (.refl w1611)
                )
              )
              (.trans
                (.assoc w1611 w1616 w1617)
                (.mul
                  (.refl w1611)
                  (.trans
                    (.assoc w1612 w1611 w1617)
                    (.mul
                      (.refl w1612)
                      (.refl w1618)
                    )
                  )
                )
              )
            )
            (.refl w1612)
          )
          (.trans
            (.assoc w1611 w1619 w1612)
            (.mul
              (.refl w1611)
              (.trans
                (.assoc w1612 w1618 w1612)
                (.mul
                  (.refl w1612)
                  (.trans
                    (.assoc w1611 w1617 w1612)
                    (.mul
                      (.refl w1611)
                      (.trans
                        (.assoc w1611 w1611 w1612)
                        (.mul
                        (.refl w1611)
                        (.refl w1620)
                        )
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
                        (.refl w1624)
                        (.mul
                        (.refl w1611)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1612 w1611 w1621)
                        )
                        (.mul
                        (.swap w1612 w1611)
                        (.refl w1621)
                        )
                        )
                        (.assoc w1620 w1625 w1621)
                        )
                        (.assoc w1611 w1612 w1626)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w1611 w1611 w1627)
                        )
                        (.mul
                        (.mul_self w1611)
                        (.refl w1627)
                        )
                        )
                        )
                        (.mul
                        (.refl w1614)
                        (.mul
                        (.refl w1612)
                        (.mul
                        (.refl w1625)
                        (.mul
                        (.refl w1611)
                        (.trans
                        (.swap w1611 w1612)
                        (.assoc w1612 w1611 w1628)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1614)
                        (.mul
                        (.refl w1612)
                        (.mul
                        (.refl w1625)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1611 w1612 w1629)
                        )
                        (.mul
                        (.swap w1611 w1612)
                        (.refl w1629)
                        )
                        )
                        (.assoc w1616 w1628 w1629)
                        )
                        (.assoc w1612 w1611 w1630)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1614)
                        (.mul
                        (.refl w1612)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1625 w1612 w1631)
                        )
                        (.mul
                        (.swap w1625 w1612)
                        (.refl w1631)
                        )
                        )
                        (.assoc w1632 w1633 w1631)
                        )
                        (.assoc w1612 w1625 w1634)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1614)
                        (.trans
                        (.symm
                        (.assoc w1612 w1612 w1635)
                        )
                        (.mul
                        (.mul_self w1612)
                        (.refl w1635)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1614)
                        (.mul
                        (.refl w1636)
                        (.mul
                        (.refl w1625)
                        (.mul
                        (.refl w1633)
                        (.mul
                        (.refl w1611)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1628 w1611 w1628)
                        )
                        (.mul
                        (.swap w1628 w1611)
                        (.refl w1628)
                        )
                        )
                        (.assoc w1629 w1637 w1628)
                        )
                        (.assoc w1611 w1628 w1638)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1614)
                      (.mul
                        (.refl w1636)
                        (.mul
                        (.refl w1625)
                        (.mul
                        (.refl w1633)
                        (.trans
                        (.symm
                        (.assoc w1611 w1611 w1639)
                        )
                        (.mul
                        (.mul_self w1611)
                        (.refl w1639)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1614)
                    (.mul
                      (.refl w1636)
                      (.mul
                        (.refl w1625)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1633 w1614 w1639)
                        )
                        (.mul
                        (.swap w1633 w1614)
                        (.refl w1639)
                        )
                        )
                        (.assoc w1640 w1641 w1639)
                        )
                        (.assoc w1614 w1633 w1642)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1614)
                  (.mul
                    (.refl w1636)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1625 w1614 w1643)
                        )
                        (.mul
                        (.swap w1625 w1614)
                        (.refl w1643)
                        )
                        )
                        (.assoc w1644 w1645 w1643)
                      )
                      (.assoc w1614 w1625 w1646)
                    )
                  )
                )
              )
              (.mul
                (.refl w1614)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1636 w1614 w1647)
                      )
                      (.mul
                        (.swap w1636 w1614)
                        (.refl w1647)
                      )
                    )
                    (.assoc w1648 w1649 w1647)
                  )
                  (.assoc w1614 w1636 w1650)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1614 w1614 w1651)
              )
              (.mul
                (.mul_self w1614)
                (.refl w1651)
              )
            )
          )
          (.mul
            (.refl w1652)
            (.mul
              (.refl w1636)
              (.mul
                (.refl w1649)
                (.mul
                  (.refl w1625)
                  (.mul
                    (.refl w1645)
                    (.mul
                      (.refl w1633)
                      (.mul
                        (.refl w1641)
                        (.mul
                        (.refl w1628)
                        (.trans
                        (.swap w1637 w1628)
                        (.assoc w1628 w1637 w1653)
                        )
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
          (.refl w1652)
          (.mul
            (.refl w1636)
            (.mul
              (.refl w1649)
              (.mul
                (.refl w1625)
                (.mul
                  (.refl w1645)
                  (.mul
                    (.refl w1633)
                    (.mul
                      (.refl w1641)
                      (.trans
                        (.symm
                        (.assoc w1628 w1628 w1654)
                        )
                        (.mul
                        (.mul_self w1628)
                        (.refl w1654)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
    (.deep w1663)
  )
)

private def rowFactors30 : List CWord :=
  [ w144, w1614 ]

private theorem rowTrace30_checked : rowTrace30.check = true := by decide

private theorem rowTrace30_sound :
    eval dmModel.val rowTrace30.lhs = eval dmModel.val rowTrace30.rhs :=
  Deriv.sound dmModel rowTrace30 rowTrace30_checked

private theorem rowTrace30_lhs :
    rowTrace30.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors30 := by decide

private theorem rowTrace30_rhs : rowTrace30.rhs = (.one : CWord) := by decide

private theorem rowTrace30_kill : evalList dmModel rowFactors30 = 1 := by
  calc
    evalList dmModel rowFactors30 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors30) :=
      (eval_rightProduct dmModel rowFactors30).symm
    _ = eval dmModel.val rowTrace30.lhs := by rw [rowTrace30_lhs]
    _ = eval dmModel.val rowTrace30.rhs := rowTrace30_sound
    _ = 1 := by rw [rowTrace30_rhs]; rfl

/- Row 31: source relation 3249, shape `restrict`. -/
def rowTrace31 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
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
          (.deep w1664)
        )
        (.mul_one w1666)
      )
      (.trans
        (.mul
          (.refl w1665)
          (.refl w627)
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
                  (.mul_self w156)
                )
                (.refl w1)
              )
              (.comm_mul_left w156 w156 w1)
            )
            (.symm
              (.mul_self w626)
            )
          )
          (.refl w1664)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w626)
                      (.refl w1664)
                    )
                    (.refl w626)
                  )
                  (.trans
                    (.assoc w626 w1664 w626)
                    (.mul
                      (.refl w626)
                      (.refl w1667)
                    )
                  )
                )
                (.mul
                  (.refl w626)
                  (.refl w626)
                )
              )
              (.trans
                (.assoc w626 w1667 w1668)
                (.mul
                  (.refl w626)
                  (.trans
                    (.assoc w1664 w626 w1668)
                    (.mul
                      (.refl w1664)
                      (.refl w1669)
                    )
                  )
                )
              )
            )
            (.refl w1664)
          )
          (.trans
            (.assoc w626 w1670 w1664)
            (.mul
              (.refl w626)
              (.trans
                (.assoc w1664 w1669 w1664)
                (.mul
                  (.refl w1664)
                  (.trans
                    (.assoc w626 w1668 w1664)
                    (.mul
                      (.refl w626)
                      (.trans
                        (.assoc w626 w626 w1664)
                        (.mul
                        (.refl w626)
                        (.refl w1671)
                        )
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
                        (.refl w1675)
                        (.mul
                        (.refl w626)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1664 w626 w1672)
                        )
                        (.mul
                        (.swap w1664 w626)
                        (.refl w1672)
                        )
                        )
                        (.assoc w1671 w1676 w1672)
                        )
                        (.assoc w626 w1664 w1677)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w626 w626 w1678)
                        )
                        (.mul
                        (.mul_self w626)
                        (.refl w1678)
                        )
                        )
                        )
                        (.mul
                        (.refl w627)
                        (.mul
                        (.refl w1664)
                        (.mul
                        (.refl w1676)
                        (.mul
                        (.refl w626)
                        (.trans
                        (.swap w626 w1664)
                        (.assoc w1664 w626 w1679)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w627)
                        (.mul
                        (.refl w1664)
                        (.mul
                        (.refl w1676)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w626 w1664 w1680)
                        )
                        (.mul
                        (.swap w626 w1664)
                        (.refl w1680)
                        )
                        )
                        (.assoc w1667 w1679 w1680)
                        )
                        (.assoc w1664 w626 w1681)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w627)
                        (.mul
                        (.refl w1664)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1676 w1664 w1682)
                        )
                        (.mul
                        (.swap w1676 w1664)
                        (.refl w1682)
                        )
                        )
                        (.assoc w1683 w1684 w1682)
                        )
                        (.assoc w1664 w1676 w1685)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w627)
                        (.trans
                        (.symm
                        (.assoc w1664 w1664 w1686)
                        )
                        (.mul
                        (.mul_self w1664)
                        (.refl w1686)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w627)
                        (.mul
                        (.refl w1687)
                        (.mul
                        (.refl w1676)
                        (.mul
                        (.refl w1684)
                        (.mul
                        (.refl w626)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1679 w626 w1679)
                        )
                        (.mul
                        (.swap w1679 w626)
                        (.refl w1679)
                        )
                        )
                        (.assoc w1680 w1688 w1679)
                        )
                        (.assoc w626 w1679 w1689)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w627)
                      (.mul
                        (.refl w1687)
                        (.mul
                        (.refl w1676)
                        (.mul
                        (.refl w1684)
                        (.trans
                        (.symm
                        (.assoc w626 w626 w1690)
                        )
                        (.mul
                        (.mul_self w626)
                        (.refl w1690)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w627)
                    (.mul
                      (.refl w1687)
                      (.mul
                        (.refl w1676)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1684 w627 w1690)
                        )
                        (.mul
                        (.swap w1684 w627)
                        (.refl w1690)
                        )
                        )
                        (.assoc w1691 w1692 w1690)
                        )
                        (.assoc w627 w1684 w1693)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w627)
                  (.mul
                    (.refl w1687)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1676 w627 w1694)
                        )
                        (.mul
                        (.swap w1676 w627)
                        (.refl w1694)
                        )
                        )
                        (.assoc w1695 w1696 w1694)
                      )
                      (.assoc w627 w1676 w1697)
                    )
                  )
                )
              )
              (.mul
                (.refl w627)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1687 w627 w1698)
                      )
                      (.mul
                        (.swap w1687 w627)
                        (.refl w1698)
                      )
                    )
                    (.assoc w1699 w1700 w1698)
                  )
                  (.assoc w627 w1687 w1701)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w627 w627 w1702)
              )
              (.mul
                (.mul_self w627)
                (.refl w1702)
              )
            )
          )
          (.mul
            (.refl w629)
            (.mul
              (.refl w1687)
              (.mul
                (.refl w1700)
                (.mul
                  (.refl w1676)
                  (.mul
                    (.refl w1696)
                    (.mul
                      (.refl w1684)
                      (.mul
                        (.refl w1692)
                        (.mul
                        (.refl w1679)
                        (.trans
                        (.swap w1688 w1679)
                        (.assoc w1679 w1688 w1703)
                        )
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
          (.refl w629)
          (.mul
            (.refl w1687)
            (.mul
              (.refl w1700)
              (.mul
                (.refl w1676)
                (.mul
                  (.refl w1696)
                  (.mul
                    (.refl w1684)
                    (.mul
                      (.refl w1692)
                      (.trans
                        (.symm
                        (.assoc w1679 w1679 w1704)
                        )
                        (.mul
                        (.mul_self w1679)
                        (.refl w1704)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
    (.deep w1713)
  )
)

private def rowFactors31 : List CWord :=
  [ w158, w627 ]

private theorem rowTrace31_checked : rowTrace31.check = true := by decide

private theorem rowTrace31_sound :
    eval dmModel.val rowTrace31.lhs = eval dmModel.val rowTrace31.rhs :=
  Deriv.sound dmModel rowTrace31 rowTrace31_checked

private theorem rowTrace31_lhs :
    rowTrace31.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors31 := by decide

private theorem rowTrace31_rhs : rowTrace31.rhs = (.one : CWord) := by decide

private theorem rowTrace31_kill : evalList dmModel rowFactors31 = 1 := by
  calc
    evalList dmModel rowFactors31 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors31) :=
      (eval_rightProduct dmModel rowFactors31).symm
    _ = eval dmModel.val rowTrace31.lhs := by rw [rowTrace31_lhs]
    _ = eval dmModel.val rowTrace31.rhs := rowTrace31_sound
    _ = 1 := by rw [rowTrace31_rhs]; rfl

/- Row 32: source relation 3280, shape `restrict`. -/
def rowTrace32 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.sq
                  (.comm
                    (.refl w1)
                    (.refl w83)
                  )
                )
              )
              (.refl w83)
            )
            (.sq
              (.comm
                (.sq
                  (.comm
                    (.refl w1)
                    (.refl w83)
                  )
                )
                (.refl w83)
              )
            )
          )
          (.deep w1714)
        )
        (.mul_one w1718)
      )
      (.trans
        (.mul
          (.refl w1716)
          (.refl w1717)
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.sq
                  (.sq
                    (.comm
                      (.refl w1)
                      (.refl w83)
                    )
                  )
                )
                (.refl w83)
              )
              (.symm
                (.inv_comm w83 w1715)
              )
            )
            (.trans
              (.inv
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
              )
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.mul_one w1720)
                        )
                        (.mul
                        (.refl w1720)
                        (.symm
                        (.deep w1721)
                        )
                        )
                      )
                      (.mul
                        (.refl w1720)
                        (.symm
                        (.mul_self w1719)
                        )
                      )
                    )
                    (.symm
                      (.assoc w1720 w1719 w1719)
                    )
                  )
                  (.mul
                    (.inv_mul w1719)
                    (.refl w1719)
                  )
                )
                (.one_mul w1719)
              )
            )
          )
          (.trans
            (.trans
              (.sq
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
              )
              (.symm
                (.inv_sq w245)
              )
            )
            (.trans
              (.inv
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
              (.trans
                (.trans
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.mul_one w1722)
                        )
                        (.mul
                        (.refl w1722)
                        (.symm
                        (.deep w466)
                        )
                        )
                      )
                      (.mul
                        (.refl w1722)
                        (.symm
                        (.mul_self w420)
                        )
                      )
                    )
                    (.symm
                      (.assoc w1722 w420 w420)
                    )
                  )
                  (.mul
                    (.inv_mul w420)
                    (.refl w420)
                  )
                )
                (.one_mul w420)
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
                  (.mul_self w233)
                )
                (.refl w83)
              )
              (.comm_mul_left w233 w233 w83)
            )
            (.symm
              (.mul_self w237)
            )
          )
          (.refl w1714)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w237)
                      (.refl w1714)
                    )
                    (.refl w237)
                  )
                  (.trans
                    (.assoc w237 w1714 w237)
                    (.mul
                      (.refl w237)
                      (.refl w1723)
                    )
                  )
                )
                (.mul
                  (.refl w237)
                  (.refl w237)
                )
              )
              (.trans
                (.assoc w237 w1723 w1724)
                (.mul
                  (.refl w237)
                  (.trans
                    (.assoc w1714 w237 w1724)
                    (.mul
                      (.refl w1714)
                      (.refl w1725)
                    )
                  )
                )
              )
            )
            (.refl w1714)
          )
          (.trans
            (.assoc w237 w1726 w1714)
            (.mul
              (.refl w237)
              (.trans
                (.assoc w1714 w1725 w1714)
                (.mul
                  (.refl w1714)
                  (.trans
                    (.assoc w237 w1724 w1714)
                    (.mul
                      (.refl w237)
                      (.trans
                        (.assoc w237 w237 w1714)
                        (.mul
                        (.refl w237)
                        (.refl w1727)
                        )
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
                        (.refl w1731)
                        (.mul
                        (.refl w237)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1714 w237 w1728)
                        )
                        (.mul
                        (.swap w1714 w237)
                        (.refl w1728)
                        )
                        )
                        (.assoc w1727 w1732 w1728)
                        )
                        (.assoc w237 w1714 w1733)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w237 w237 w1734)
                        )
                        (.mul
                        (.mul_self w237)
                        (.refl w1734)
                        )
                        )
                        )
                        (.mul
                        (.refl w1717)
                        (.mul
                        (.refl w1714)
                        (.mul
                        (.refl w1732)
                        (.mul
                        (.refl w237)
                        (.trans
                        (.swap w237 w1714)
                        (.assoc w1714 w237 w1735)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1717)
                        (.mul
                        (.refl w1714)
                        (.mul
                        (.refl w1732)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w237 w1714 w1736)
                        )
                        (.mul
                        (.swap w237 w1714)
                        (.refl w1736)
                        )
                        )
                        (.assoc w1723 w1735 w1736)
                        )
                        (.assoc w1714 w237 w1737)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1717)
                        (.mul
                        (.refl w1714)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1732 w1714 w1738)
                        )
                        (.mul
                        (.swap w1732 w1714)
                        (.refl w1738)
                        )
                        )
                        (.assoc w1739 w1740 w1738)
                        )
                        (.assoc w1714 w1732 w1741)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1717)
                        (.trans
                        (.symm
                        (.assoc w1714 w1714 w1742)
                        )
                        (.mul
                        (.mul_self w1714)
                        (.refl w1742)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1717)
                        (.mul
                        (.refl w1743)
                        (.mul
                        (.refl w1732)
                        (.mul
                        (.refl w1740)
                        (.mul
                        (.refl w237)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1735 w237 w1735)
                        )
                        (.mul
                        (.swap w1735 w237)
                        (.refl w1735)
                        )
                        )
                        (.assoc w1736 w1744 w1735)
                        )
                        (.assoc w237 w1735 w1745)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1717)
                      (.mul
                        (.refl w1743)
                        (.mul
                        (.refl w1732)
                        (.mul
                        (.refl w1740)
                        (.trans
                        (.symm
                        (.assoc w237 w237 w1746)
                        )
                        (.mul
                        (.mul_self w237)
                        (.refl w1746)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1717)
                    (.mul
                      (.refl w1743)
                      (.mul
                        (.refl w1732)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1740 w1717 w1746)
                        )
                        (.mul
                        (.swap w1740 w1717)
                        (.refl w1746)
                        )
                        )
                        (.assoc w1747 w1748 w1746)
                        )
                        (.assoc w1717 w1740 w1749)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1717)
                  (.mul
                    (.refl w1743)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1732 w1717 w1750)
                        )
                        (.mul
                        (.swap w1732 w1717)
                        (.refl w1750)
                        )
                        )
                        (.assoc w1751 w1752 w1750)
                      )
                      (.assoc w1717 w1732 w1753)
                    )
                  )
                )
              )
              (.mul
                (.refl w1717)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1743 w1717 w1754)
                      )
                      (.mul
                        (.swap w1743 w1717)
                        (.refl w1754)
                      )
                    )
                    (.assoc w1755 w1756 w1754)
                  )
                  (.assoc w1717 w1743 w1757)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1717 w1717 w1758)
              )
              (.mul
                (.mul_self w1717)
                (.refl w1758)
              )
            )
          )
          (.mul
            (.refl w1759)
            (.mul
              (.refl w1743)
              (.mul
                (.refl w1756)
                (.mul
                  (.refl w1732)
                  (.mul
                    (.refl w1752)
                    (.mul
                      (.refl w1740)
                      (.mul
                        (.refl w1748)
                        (.mul
                        (.refl w1735)
                        (.trans
                        (.swap w1744 w1735)
                        (.assoc w1735 w1744 w1760)
                        )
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
          (.refl w1759)
          (.mul
            (.refl w1743)
            (.mul
              (.refl w1756)
              (.mul
                (.refl w1732)
                (.mul
                  (.refl w1752)
                  (.mul
                    (.refl w1740)
                    (.mul
                      (.refl w1748)
                      (.trans
                        (.symm
                        (.assoc w1735 w1735 w1761)
                        )
                        (.mul
                        (.mul_self w1735)
                        (.refl w1761)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
    (.deep w1770)
  )
)

private def rowFactors32 : List CWord :=
  [ w1719, w420 ]

private theorem rowTrace32_checked : rowTrace32.check = true := by decide

private theorem rowTrace32_sound :
    eval dmModel.val rowTrace32.lhs = eval dmModel.val rowTrace32.rhs :=
  Deriv.sound dmModel rowTrace32 rowTrace32_checked

private theorem rowTrace32_lhs :
    rowTrace32.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors32 := by decide

private theorem rowTrace32_rhs : rowTrace32.rhs = (.one : CWord) := by decide

private theorem rowTrace32_kill : evalList dmModel rowFactors32 = 1 := by
  calc
    evalList dmModel rowFactors32 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors32) :=
      (eval_rightProduct dmModel rowFactors32).symm
    _ = eval dmModel.val rowTrace32.lhs := by rw [rowTrace32_lhs]
    _ = eval dmModel.val rowTrace32.rhs := rowTrace32_sound
    _ = 1 := by rw [rowTrace32_rhs]; rfl

/- Row 33: source relation 3318, shape `restrict`. -/
def rowTrace33 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.comm
                  (.comm
                    (.refl w0)
                    (.refl w1)
                  )
                  (.refl w1)
                )
              )
              (.refl w2)
            )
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
          )
          (.deep w1773)
        )
        (.mul_one w1777)
      )
      (.trans
        (.mul
          (.refl w1775)
          (.refl w1776)
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.sq
                  (.comm
                    (.comm
                      (.refl w0)
                      (.refl w1)
                    )
                    (.refl w1)
                  )
                )
                (.refl w2)
              )
              (.symm
                (.inv_comm w2 w1774)
              )
            )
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
          )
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
                  (.mul_self w1771)
                )
                (.refl w2)
              )
              (.comm_mul_left w1771 w1771 w2)
            )
            (.symm
              (.mul_self w1772)
            )
          )
          (.refl w1773)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w1772)
                      (.refl w1773)
                    )
                    (.refl w1772)
                  )
                  (.trans
                    (.assoc w1772 w1773 w1772)
                    (.mul
                      (.refl w1772)
                      (.refl w1781)
                    )
                  )
                )
                (.mul
                  (.refl w1772)
                  (.refl w1772)
                )
              )
              (.trans
                (.assoc w1772 w1781 w1782)
                (.mul
                  (.refl w1772)
                  (.trans
                    (.assoc w1773 w1772 w1782)
                    (.mul
                      (.refl w1773)
                      (.refl w1783)
                    )
                  )
                )
              )
            )
            (.refl w1773)
          )
          (.trans
            (.assoc w1772 w1784 w1773)
            (.mul
              (.refl w1772)
              (.trans
                (.assoc w1773 w1783 w1773)
                (.mul
                  (.refl w1773)
                  (.trans
                    (.assoc w1772 w1782 w1773)
                    (.mul
                      (.refl w1772)
                      (.trans
                        (.assoc w1772 w1772 w1773)
                        (.mul
                        (.refl w1772)
                        (.refl w1785)
                        )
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
                        (.refl w1789)
                        (.mul
                        (.refl w1772)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1773 w1772 w1786)
                        )
                        (.mul
                        (.swap w1773 w1772)
                        (.refl w1786)
                        )
                        )
                        (.assoc w1785 w1790 w1786)
                        )
                        (.assoc w1772 w1773 w1791)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w1772 w1772 w1792)
                        )
                        (.mul
                        (.mul_self w1772)
                        (.refl w1792)
                        )
                        )
                        )
                        (.mul
                        (.refl w1776)
                        (.mul
                        (.refl w1773)
                        (.mul
                        (.refl w1790)
                        (.mul
                        (.refl w1772)
                        (.trans
                        (.swap w1772 w1773)
                        (.assoc w1773 w1772 w1793)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1776)
                        (.mul
                        (.refl w1773)
                        (.mul
                        (.refl w1790)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1772 w1773 w1794)
                        )
                        (.mul
                        (.swap w1772 w1773)
                        (.refl w1794)
                        )
                        )
                        (.assoc w1781 w1793 w1794)
                        )
                        (.assoc w1773 w1772 w1795)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1776)
                        (.mul
                        (.refl w1773)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1790 w1773 w1796)
                        )
                        (.mul
                        (.swap w1790 w1773)
                        (.refl w1796)
                        )
                        )
                        (.assoc w1797 w1798 w1796)
                        )
                        (.assoc w1773 w1790 w1799)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1776)
                        (.trans
                        (.symm
                        (.assoc w1773 w1773 w1800)
                        )
                        (.mul
                        (.mul_self w1773)
                        (.refl w1800)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1776)
                        (.mul
                        (.refl w1801)
                        (.mul
                        (.refl w1790)
                        (.mul
                        (.refl w1798)
                        (.mul
                        (.refl w1772)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1793 w1772 w1793)
                        )
                        (.mul
                        (.swap w1793 w1772)
                        (.refl w1793)
                        )
                        )
                        (.assoc w1794 w1802 w1793)
                        )
                        (.assoc w1772 w1793 w1803)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1776)
                      (.mul
                        (.refl w1801)
                        (.mul
                        (.refl w1790)
                        (.mul
                        (.refl w1798)
                        (.trans
                        (.symm
                        (.assoc w1772 w1772 w1804)
                        )
                        (.mul
                        (.mul_self w1772)
                        (.refl w1804)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1776)
                    (.mul
                      (.refl w1801)
                      (.mul
                        (.refl w1790)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1798 w1776 w1804)
                        )
                        (.mul
                        (.swap w1798 w1776)
                        (.refl w1804)
                        )
                        )
                        (.assoc w1805 w1806 w1804)
                        )
                        (.assoc w1776 w1798 w1807)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1776)
                  (.mul
                    (.refl w1801)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1790 w1776 w1808)
                        )
                        (.mul
                        (.swap w1790 w1776)
                        (.refl w1808)
                        )
                        )
                        (.assoc w1809 w1810 w1808)
                      )
                      (.assoc w1776 w1790 w1811)
                    )
                  )
                )
              )
              (.mul
                (.refl w1776)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1801 w1776 w1812)
                      )
                      (.mul
                        (.swap w1801 w1776)
                        (.refl w1812)
                      )
                    )
                    (.assoc w1813 w1814 w1812)
                  )
                  (.assoc w1776 w1801 w1815)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1776 w1776 w1816)
              )
              (.mul
                (.mul_self w1776)
                (.refl w1816)
              )
            )
          )
          (.mul
            (.refl w1817)
            (.mul
              (.refl w1801)
              (.mul
                (.refl w1814)
                (.mul
                  (.refl w1790)
                  (.mul
                    (.refl w1810)
                    (.mul
                      (.refl w1798)
                      (.mul
                        (.refl w1806)
                        (.mul
                        (.refl w1793)
                        (.trans
                        (.swap w1802 w1793)
                        (.assoc w1793 w1802 w1818)
                        )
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
          (.refl w1817)
          (.mul
            (.refl w1801)
            (.mul
              (.refl w1814)
              (.mul
                (.refl w1790)
                (.mul
                  (.refl w1810)
                  (.mul
                    (.refl w1798)
                    (.mul
                      (.refl w1806)
                      (.trans
                        (.symm
                        (.assoc w1793 w1793 w1819)
                        )
                        (.mul
                        (.mul_self w1793)
                        (.refl w1819)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
    (.deep w1828)
  )
)

private def rowFactors33 : List CWord :=
  [ w1778, w1776 ]

private theorem rowTrace33_checked : rowTrace33.check = true := by decide

private theorem rowTrace33_sound :
    eval dmModel.val rowTrace33.lhs = eval dmModel.val rowTrace33.rhs :=
  Deriv.sound dmModel rowTrace33 rowTrace33_checked

private theorem rowTrace33_lhs :
    rowTrace33.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors33 := by decide

private theorem rowTrace33_rhs : rowTrace33.rhs = (.one : CWord) := by decide

private theorem rowTrace33_kill : evalList dmModel rowFactors33 = 1 := by
  calc
    evalList dmModel rowFactors33 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors33) :=
      (eval_rightProduct dmModel rowFactors33).symm
    _ = eval dmModel.val rowTrace33.lhs := by rw [rowTrace33_lhs]
    _ = eval dmModel.val rowTrace33.rhs := rowTrace33_sound
    _ = 1 := by rw [rowTrace33_rhs]; rfl

/- Row 34: source relation 3354, shape `restrict`. -/
def rowTrace34 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.mul
          (.mul
            (.comm
              (.sq
                (.comm
                  (.comm
                    (.refl w83)
                    (.refl w2)
                  )
                  (.refl w1)
                )
              )
              (.refl w2)
            )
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
          )
          (.deep w1831)
        )
        (.mul_one w1835)
      )
      (.trans
        (.mul
          (.refl w1833)
          (.refl w1834)
        )
        (.mul
          (.trans
            (.trans
              (.comm
                (.sq
                  (.comm
                    (.comm
                      (.refl w83)
                      (.refl w2)
                    )
                    (.refl w1)
                  )
                )
                (.refl w2)
              )
              (.symm
                (.inv_comm w2 w1832)
              )
            )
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
          )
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
                  (.mul_self w1829)
                )
                (.refl w2)
              )
              (.comm_mul_left w1829 w1829 w2)
            )
            (.symm
              (.mul_self w1830)
            )
          )
          (.refl w1831)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w1830)
                      (.refl w1831)
                    )
                    (.refl w1830)
                  )
                  (.trans
                    (.assoc w1830 w1831 w1830)
                    (.mul
                      (.refl w1830)
                      (.refl w1839)
                    )
                  )
                )
                (.mul
                  (.refl w1830)
                  (.refl w1830)
                )
              )
              (.trans
                (.assoc w1830 w1839 w1840)
                (.mul
                  (.refl w1830)
                  (.trans
                    (.assoc w1831 w1830 w1840)
                    (.mul
                      (.refl w1831)
                      (.refl w1841)
                    )
                  )
                )
              )
            )
            (.refl w1831)
          )
          (.trans
            (.assoc w1830 w1842 w1831)
            (.mul
              (.refl w1830)
              (.trans
                (.assoc w1831 w1841 w1831)
                (.mul
                  (.refl w1831)
                  (.trans
                    (.assoc w1830 w1840 w1831)
                    (.mul
                      (.refl w1830)
                      (.trans
                        (.assoc w1830 w1830 w1831)
                        (.mul
                        (.refl w1830)
                        (.refl w1843)
                        )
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
                        (.refl w1847)
                        (.mul
                        (.refl w1830)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1831 w1830 w1844)
                        )
                        (.mul
                        (.swap w1831 w1830)
                        (.refl w1844)
                        )
                        )
                        (.assoc w1843 w1848 w1844)
                        )
                        (.assoc w1830 w1831 w1849)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w1830 w1830 w1850)
                        )
                        (.mul
                        (.mul_self w1830)
                        (.refl w1850)
                        )
                        )
                        )
                        (.mul
                        (.refl w1834)
                        (.mul
                        (.refl w1831)
                        (.mul
                        (.refl w1848)
                        (.mul
                        (.refl w1830)
                        (.trans
                        (.swap w1830 w1831)
                        (.assoc w1831 w1830 w1851)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1834)
                        (.mul
                        (.refl w1831)
                        (.mul
                        (.refl w1848)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1830 w1831 w1852)
                        )
                        (.mul
                        (.swap w1830 w1831)
                        (.refl w1852)
                        )
                        )
                        (.assoc w1839 w1851 w1852)
                        )
                        (.assoc w1831 w1830 w1853)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1834)
                        (.mul
                        (.refl w1831)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1848 w1831 w1854)
                        )
                        (.mul
                        (.swap w1848 w1831)
                        (.refl w1854)
                        )
                        )
                        (.assoc w1855 w1856 w1854)
                        )
                        (.assoc w1831 w1848 w1857)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1834)
                        (.trans
                        (.symm
                        (.assoc w1831 w1831 w1858)
                        )
                        (.mul
                        (.mul_self w1831)
                        (.refl w1858)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1834)
                        (.mul
                        (.refl w1859)
                        (.mul
                        (.refl w1848)
                        (.mul
                        (.refl w1856)
                        (.mul
                        (.refl w1830)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1851 w1830 w1851)
                        )
                        (.mul
                        (.swap w1851 w1830)
                        (.refl w1851)
                        )
                        )
                        (.assoc w1852 w1860 w1851)
                        )
                        (.assoc w1830 w1851 w1861)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1834)
                      (.mul
                        (.refl w1859)
                        (.mul
                        (.refl w1848)
                        (.mul
                        (.refl w1856)
                        (.trans
                        (.symm
                        (.assoc w1830 w1830 w1862)
                        )
                        (.mul
                        (.mul_self w1830)
                        (.refl w1862)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1834)
                    (.mul
                      (.refl w1859)
                      (.mul
                        (.refl w1848)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1856 w1834 w1862)
                        )
                        (.mul
                        (.swap w1856 w1834)
                        (.refl w1862)
                        )
                        )
                        (.assoc w1863 w1864 w1862)
                        )
                        (.assoc w1834 w1856 w1865)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1834)
                  (.mul
                    (.refl w1859)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1848 w1834 w1866)
                        )
                        (.mul
                        (.swap w1848 w1834)
                        (.refl w1866)
                        )
                        )
                        (.assoc w1867 w1868 w1866)
                      )
                      (.assoc w1834 w1848 w1869)
                    )
                  )
                )
              )
              (.mul
                (.refl w1834)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1859 w1834 w1870)
                      )
                      (.mul
                        (.swap w1859 w1834)
                        (.refl w1870)
                      )
                    )
                    (.assoc w1871 w1872 w1870)
                  )
                  (.assoc w1834 w1859 w1873)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w1834 w1834 w1874)
              )
              (.mul
                (.mul_self w1834)
                (.refl w1874)
              )
            )
          )
          (.mul
            (.refl w1875)
            (.mul
              (.refl w1859)
              (.mul
                (.refl w1872)
                (.mul
                  (.refl w1848)
                  (.mul
                    (.refl w1868)
                    (.mul
                      (.refl w1856)
                      (.mul
                        (.refl w1864)
                        (.mul
                        (.refl w1851)
                        (.trans
                        (.swap w1860 w1851)
                        (.assoc w1851 w1860 w1876)
                        )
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
          (.refl w1875)
          (.mul
            (.refl w1859)
            (.mul
              (.refl w1872)
              (.mul
                (.refl w1848)
                (.mul
                  (.refl w1868)
                  (.mul
                    (.refl w1856)
                    (.mul
                      (.refl w1864)
                      (.trans
                        (.symm
                        (.assoc w1851 w1851 w1877)
                        )
                        (.mul
                        (.mul_self w1851)
                        (.refl w1877)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
    (.deep w1886)
  )
)

private def rowFactors34 : List CWord :=
  [ w1836, w1834 ]

private theorem rowTrace34_checked : rowTrace34.check = true := by decide

private theorem rowTrace34_sound :
    eval dmModel.val rowTrace34.lhs = eval dmModel.val rowTrace34.rhs :=
  Deriv.sound dmModel rowTrace34 rowTrace34_checked

private theorem rowTrace34_lhs :
    rowTrace34.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors34 := by decide

private theorem rowTrace34_rhs : rowTrace34.rhs = (.one : CWord) := by decide

private theorem rowTrace34_kill : evalList dmModel rowFactors34 = 1 := by
  calc
    evalList dmModel rowFactors34 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors34) :=
      (eval_rightProduct dmModel rowFactors34).symm
    _ = eval dmModel.val rowTrace34.lhs := by rw [rowTrace34_lhs]
    _ = eval dmModel.val rowTrace34.rhs := rowTrace34_sound
    _ = 1 := by rw [rowTrace34_rhs]; rfl

/- Row 35: source relation 3374, shape `restrict`. -/
def rowTrace35 : Deriv :=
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
                  (.sq
                    (.refl w0)
                  )
                )
              )
              (.refl w2)
            )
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
          (.deep w1887)
        )
        (.mul_one w1889)
      )
      (.trans
        (.mul
          (.refl w1888)
          (.refl w203)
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
                  (.mul_self w171)
                )
                (.refl w2)
              )
              (.comm_mul_left w171 w171 w2)
            )
            (.symm
              (.mul_self w200)
            )
          )
          (.refl w1887)
        )
        (.trans
          (.mul
            (.trans
              (.mul
                (.trans
                  (.mul
                    (.mul
                      (.refl w200)
                      (.refl w1887)
                    )
                    (.refl w200)
                  )
                  (.trans
                    (.assoc w200 w1887 w200)
                    (.mul
                      (.refl w200)
                      (.refl w1893)
                    )
                  )
                )
                (.mul
                  (.refl w200)
                  (.refl w200)
                )
              )
              (.trans
                (.assoc w200 w1893 w1894)
                (.mul
                  (.refl w200)
                  (.trans
                    (.assoc w1887 w200 w1894)
                    (.mul
                      (.refl w1887)
                      (.refl w1895)
                    )
                  )
                )
              )
            )
            (.refl w1887)
          )
          (.trans
            (.assoc w200 w1896 w1887)
            (.mul
              (.refl w200)
              (.trans
                (.assoc w1887 w1895 w1887)
                (.mul
                  (.refl w1887)
                  (.trans
                    (.assoc w200 w1894 w1887)
                    (.mul
                      (.refl w200)
                      (.trans
                        (.assoc w200 w200 w1887)
                        (.mul
                        (.refl w200)
                        (.refl w1897)
                        )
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
                        (.refl w1901)
                        (.mul
                        (.refl w200)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1887 w200 w1898)
                        )
                        (.mul
                        (.swap w1887 w200)
                        (.refl w1898)
                        )
                        )
                        (.assoc w1897 w1902 w1898)
                        )
                        (.assoc w200 w1887 w1903)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w200 w200 w1904)
                        )
                        (.mul
                        (.mul_self w200)
                        (.refl w1904)
                        )
                        )
                        )
                        (.mul
                        (.refl w203)
                        (.mul
                        (.refl w1887)
                        (.mul
                        (.refl w1902)
                        (.mul
                        (.refl w200)
                        (.trans
                        (.swap w200 w1887)
                        (.assoc w1887 w200 w1905)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w203)
                        (.mul
                        (.refl w1887)
                        (.mul
                        (.refl w1902)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w200 w1887 w1906)
                        )
                        (.mul
                        (.swap w200 w1887)
                        (.refl w1906)
                        )
                        )
                        (.assoc w1893 w1905 w1906)
                        )
                        (.assoc w1887 w200 w1907)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w203)
                        (.mul
                        (.refl w1887)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1902 w1887 w1908)
                        )
                        (.mul
                        (.swap w1902 w1887)
                        (.refl w1908)
                        )
                        )
                        (.assoc w1909 w1910 w1908)
                        )
                        (.assoc w1887 w1902 w1911)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w203)
                        (.trans
                        (.symm
                        (.assoc w1887 w1887 w1912)
                        )
                        (.mul
                        (.mul_self w1887)
                        (.refl w1912)
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w203)
                        (.mul
                        (.refl w1913)
                        (.mul
                        (.refl w1902)
                        (.mul
                        (.refl w1910)
                        (.mul
                        (.refl w200)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1905 w200 w1905)
                        )
                        (.mul
                        (.swap w1905 w200)
                        (.refl w1905)
                        )
                        )
                        (.assoc w1906 w1914 w1905)
                        )
                        (.assoc w200 w1905 w1915)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w203)
                      (.mul
                        (.refl w1913)
                        (.mul
                        (.refl w1902)
                        (.mul
                        (.refl w1910)
                        (.trans
                        (.symm
                        (.assoc w200 w200 w1916)
                        )
                        (.mul
                        (.mul_self w200)
                        (.refl w1916)
                        )
                        )
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w203)
                    (.mul
                      (.refl w1913)
                      (.mul
                        (.refl w1902)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1910 w203 w1916)
                        )
                        (.mul
                        (.swap w1910 w203)
                        (.refl w1916)
                        )
                        )
                        (.assoc w1917 w1918 w1916)
                        )
                        (.assoc w203 w1910 w1919)
                        )
                      )
                    )
                  )
                )
                (.mul
                  (.refl w203)
                  (.mul
                    (.refl w1913)
                    (.trans
                      (.trans
                        (.trans
                        (.symm
                        (.assoc w1902 w203 w1920)
                        )
                        (.mul
                        (.swap w1902 w203)
                        (.refl w1920)
                        )
                        )
                        (.assoc w1921 w1922 w1920)
                      )
                      (.assoc w203 w1902 w1923)
                    )
                  )
                )
              )
              (.mul
                (.refl w203)
                (.trans
                  (.trans
                    (.trans
                      (.symm
                        (.assoc w1913 w203 w1924)
                      )
                      (.mul
                        (.swap w1913 w203)
                        (.refl w1924)
                      )
                    )
                    (.assoc w1925 w1926 w1924)
                  )
                  (.assoc w203 w1913 w1927)
                )
              )
            )
            (.trans
              (.symm
                (.assoc w203 w203 w1928)
              )
              (.mul
                (.mul_self w203)
                (.refl w1928)
              )
            )
          )
          (.mul
            (.refl w205)
            (.mul
              (.refl w1913)
              (.mul
                (.refl w1926)
                (.mul
                  (.refl w1902)
                  (.mul
                    (.refl w1922)
                    (.mul
                      (.refl w1910)
                      (.mul
                        (.refl w1918)
                        (.mul
                        (.refl w1905)
                        (.trans
                        (.swap w1914 w1905)
                        (.assoc w1905 w1914 w1929)
                        )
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
          (.refl w205)
          (.mul
            (.refl w1913)
            (.mul
              (.refl w1926)
              (.mul
                (.refl w1902)
                (.mul
                  (.refl w1922)
                  (.mul
                    (.refl w1910)
                    (.mul
                      (.refl w1918)
                      (.trans
                        (.symm
                        (.assoc w1905 w1905 w1930)
                        )
                        (.mul
                        (.mul_self w1905)
                        (.refl w1930)
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
    (.deep w1939)
  )
)

private def rowFactors35 : List CWord :=
  [ w1890, w203 ]

private theorem rowTrace35_checked : rowTrace35.check = true := by decide

private theorem rowTrace35_sound :
    eval dmModel.val rowTrace35.lhs = eval dmModel.val rowTrace35.rhs :=
  Deriv.sound dmModel rowTrace35 rowTrace35_checked

private theorem rowTrace35_lhs :
    rowTrace35.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors35 := by decide

private theorem rowTrace35_rhs : rowTrace35.rhs = (.one : CWord) := by decide

private theorem rowTrace35_kill : evalList dmModel rowFactors35 = 1 := by
  calc
    evalList dmModel rowFactors35 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors35) :=
      (eval_rightProduct dmModel rowFactors35).symm
    _ = eval dmModel.val rowTrace35.lhs := by rw [rowTrace35_lhs]
    _ = eval dmModel.val rowTrace35.rhs := rowTrace35_sound
    _ = 1 := by rw [rowTrace35_rhs]; rfl

/- Row 36: source relation 3638, shape `br(restrict)`. -/
def rowTrace36 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm_mul_left w1942 w1943 w155)
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w1940 w1941 w155)
                  (.mul
                    (.trans
                      (.mul
                        (.comm
                        (.comm
                        (.sq
                        (.refl w83)
                        )
                        (.refl w1)
                        )
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        (.deep w1945)
                      )
                      (.mul_one w1944)
                    )
                    (.comm
                      (.sq
                        (.comm
                        (.refl w83)
                        (.refl w1)
                        )
                      )
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
                    )
                  )
                )
                (.deep w1947)
              )
              (.mul_one w1949)
            )
            (.comm
              (.comm
                (.comm
                  (.refl w83)
                  (.refl w1)
                )
                (.refl w83)
              )
              (.comm
                (.refl w1)
                (.refl w83)
              )
            )
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w1944)
              (.refl w1948)
            )
            (.refl w1950)
          )
          (.trans
            (.assoc w1944 w1948 w1950)
            (.mul
              (.refl w1944)
              (.refl w1951)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w1944)
              (.mul
                (.refl w1948)
                (.refl w1950)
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
                        (.refl w1)
                      )
                      (.symm
                        (.inv_comm w1 w328)
                      )
                    )
                    (.comm
                      (.refl w1)
                      (.refl w83)
                    )
                  )
                  (.symm
                    (.inv_comm w155 w1952)
                  )
                )
                (.trans
                  (.inv
                    (.trans
                      (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.inv
                        (.comm
                        (.refl w1)
                        (.sq
                        (.refl w83)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w155 w329)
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
                        (.deep w1953)
                        )
                        (.mul_one w335)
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
                        (.sq
                        (.trans
                        (.comm
                        (.refl w83)
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w83)
                        )
                        )
                        )
                        (.symm
                        (.inv_sq w155)
                        )
                      )
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
                    )
                    (.symm
                      (.inv_comm w155 w1954)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.inv
                        (.sq
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        )
                        )
                        (.comm_inv_right w155 w233)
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
                        (.deep w1955)
                        )
                        (.mul_one w240)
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
                        (.refl w1)
                        )
                        (.symm
                        (.inv_comm w1 w83)
                        )
                        )
                        (.refl w83)
                        )
                        (.symm
                        (.inv_comm w83 w243)
                        )
                        )
                        (.inv
                        (.trans
                        (.trans
                        (.comm
                        (.refl w83)
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        )
                        (.comm_inv_right w83 w155)
                        )
                        (.mul
                        (.inv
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
                        (.trans
                        (.trans
                        (.comm
                        (.inv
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
                        (.inv
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        )
                        )
                        (.symm
                        (.inv_comm w243 w1957)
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
                        (.refl w83)
                        )
                        )
                        (.inv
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
                        )
                        (.comm_inv_left w155 w1957)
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
                        (.refl w83)
                        )
                        (.inv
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
                        )
                        (.comm_inv_right w155 w1956)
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
                        (.refl w83)
                        )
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
                        (.comm_inv_right w155 w165)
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
                        (.refl w83)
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
                        (.inv_comm w165 w155)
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
                        (.deep w1960)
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
                        (.deep w1963)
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
                        (.deep w1966)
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
                        )
                        )
                        )
                      )
                      (.comm
                        (.refl w1)
                        (.refl w83)
                      )
                    )
                    (.symm
                      (.inv_comm w155 w1968)
                    )
                  )
                  (.trans
                    (.inv
                      (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.inv
                        (.mul
                        (.inv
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
                        )
                        )
                        (.comm_inv_right w155 w1967)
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
                        (.refl w83)
                        )
                        (.mul
                        (.inv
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
                        )
                        (.comm_mul_right w155 w1957 w259)
                        )
                        (.trans
                        (.mul
                        (.trans
                        (.mul
                        (.deep w1969)
                        (.trans
                        (.trans
                        (.comm
                        (.comm
                        (.refl w1)
                        (.refl w83)
                        )
                        (.inv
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
                        )
                        (.comm_inv_right w155 w1956)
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
                        (.refl w83)
                        )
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
                        (.comm_inv_right w155 w165)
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
                        (.refl w83)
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
                        (.inv_comm w165 w155)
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
                        (.deep w1960)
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
                        (.deep w1963)
                        )
                        (.mul_one w259)
                        )
                        )
                        )
                        (.one_mul w259)
                        )
                        (.deep w1970)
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
                        (.deep w1973)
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
              )
            )
          )
          (.mul
            (.refl w335)
            (.trans
              (.swap w240 w259)
              (.trans
                (.mul
                  (.mul
                    (.refl w259)
                    (.refl w240)
                  )
                  (.deep w1974)
                )
                (.mul_one w1975)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w335 w259 w240)
              )
              (.mul
                (.swap w335 w259)
                (.refl w240)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w259)
                    (.refl w335)
                  )
                  (.deep w1976)
                )
                (.mul_one w1977)
              )
              (.refl w240)
            )
          )
          (.assoc w259 w335 w240)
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
                  (.refl w1)
                )
                (.comm_mul_left w83 w83 w1)
              )
              (.symm
                (.mul_self w232)
              )
            )
            (.refl w1943)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w232)
                        (.refl w1943)
                      )
                      (.refl w232)
                    )
                    (.trans
                      (.assoc w232 w1943 w232)
                      (.mul
                        (.refl w232)
                        (.refl w1978)
                      )
                    )
                  )
                  (.mul
                    (.refl w232)
                    (.refl w232)
                  )
                )
                (.trans
                  (.assoc w232 w1978 w1979)
                  (.mul
                    (.refl w232)
                    (.trans
                      (.assoc w1943 w232 w1979)
                      (.mul
                        (.refl w1943)
                        (.refl w1980)
                      )
                    )
                  )
                )
              )
              (.refl w1943)
            )
            (.trans
              (.assoc w232 w1981 w1943)
              (.mul
                (.refl w232)
                (.trans
                  (.assoc w1943 w1980 w1943)
                  (.mul
                    (.refl w1943)
                    (.trans
                      (.assoc w232 w1979 w1943)
                      (.mul
                        (.refl w232)
                        (.trans
                        (.assoc w232 w232 w1943)
                        (.mul
                        (.refl w232)
                        (.refl w1982)
                        )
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
                        (.refl w1986)
                        (.mul
                        (.refl w232)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1943 w232 w1983)
                        )
                        (.mul
                        (.swap w1943 w232)
                        (.refl w1983)
                        )
                        )
                        (.assoc w1982 w1987 w1983)
                        )
                        (.assoc w232 w1943 w1988)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w232 w232 w1989)
                        )
                        (.mul
                        (.mul_self w232)
                        (.refl w1989)
                        )
                        )
                        )
                        (.mul
                        (.refl w1941)
                        (.mul
                        (.refl w1943)
                        (.mul
                        (.refl w1987)
                        (.mul
                        (.refl w232)
                        (.trans
                        (.swap w232 w1943)
                        (.assoc w1943 w232 w1990)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1941)
                        (.mul
                        (.refl w1943)
                        (.mul
                        (.refl w1987)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w232 w1943 w1991)
                        )
                        (.mul
                        (.swap w232 w1943)
                        (.refl w1991)
                        )
                        )
                        (.assoc w1978 w1990 w1991)
                        )
                        (.assoc w1943 w232 w1992)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1941)
                        (.mul
                        (.refl w1943)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1987 w1943 w1993)
                        )
                        (.mul
                        (.swap w1987 w1943)
                        (.refl w1993)
                        )
                        )
                        (.assoc w1994 w1995 w1993)
                        )
                        (.assoc w1943 w1987 w1996)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1941)
                        (.trans
                        (.symm
                        (.assoc w1943 w1943 w1997)
                        )
                        (.mul
                        (.mul_self w1943)
                        (.refl w1997)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w1941)
                        (.mul
                        (.refl w1998)
                        (.mul
                        (.refl w1987)
                        (.mul
                        (.refl w1995)
                        (.mul
                        (.refl w232)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1990 w232 w1990)
                        )
                        (.mul
                        (.swap w1990 w232)
                        (.refl w1990)
                        )
                        )
                        (.assoc w1991 w1999 w1990)
                        )
                        (.assoc w232 w1990 w2000)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w1941)
                        (.mul
                        (.refl w1998)
                        (.mul
                        (.refl w1987)
                        (.mul
                        (.refl w1995)
                        (.trans
                        (.symm
                        (.assoc w232 w232 w2001)
                        )
                        (.mul
                        (.mul_self w232)
                        (.refl w2001)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w1941)
                      (.mul
                        (.refl w1998)
                        (.mul
                        (.refl w1987)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1995 w1941 w2001)
                        )
                        (.mul
                        (.swap w1995 w1941)
                        (.refl w2001)
                        )
                        )
                        (.assoc w2002 w2003 w2001)
                        )
                        (.assoc w1941 w1995 w2004)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w1941)
                    (.mul
                      (.refl w1998)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w1987 w1941 w2005)
                        )
                        (.mul
                        (.swap w1987 w1941)
                        (.refl w2005)
                        )
                        )
                        (.assoc w2006 w2007 w2005)
                        )
                        (.assoc w1941 w1987 w2008)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w1941)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w1998 w1941 w2009)
                        )
                        (.mul
                        (.swap w1998 w1941)
                        (.refl w2009)
                        )
                      )
                      (.assoc w2010 w2011 w2009)
                    )
                    (.assoc w1941 w1998 w2012)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w1941 w1941 w2013)
                )
                (.mul
                  (.mul_self w1941)
                  (.refl w2013)
                )
              )
            )
            (.mul
              (.refl w2014)
              (.mul
                (.refl w1998)
                (.mul
                  (.refl w2011)
                  (.mul
                    (.refl w1987)
                    (.mul
                      (.refl w2007)
                      (.mul
                        (.refl w1995)
                        (.mul
                        (.refl w2003)
                        (.mul
                        (.refl w1990)
                        (.trans
                        (.swap w1999 w1990)
                        (.assoc w1990 w1999 w2015)
                        )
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
            (.refl w2014)
            (.mul
              (.refl w1998)
              (.mul
                (.refl w2011)
                (.mul
                  (.refl w1987)
                  (.mul
                    (.refl w2007)
                    (.mul
                      (.refl w1995)
                      (.mul
                        (.refl w2003)
                        (.trans
                        (.symm
                        (.assoc w1990 w1990 w2016)
                        )
                        (.mul
                        (.mul_self w1990)
                        (.refl w2016)
                        )
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
      (.refl w155)
    )
    (.deep w2026)
  )
)

private def rowFactors36 : List CWord :=
  [ w259, w335, w240 ]

private theorem rowTrace36_checked : rowTrace36.check = true := by decide

private theorem rowTrace36_sound :
    eval dmModel.val rowTrace36.lhs = eval dmModel.val rowTrace36.rhs :=
  Deriv.sound dmModel rowTrace36 rowTrace36_checked

private theorem rowTrace36_lhs :
    rowTrace36.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors36 := by decide

private theorem rowTrace36_rhs : rowTrace36.rhs = (.one : CWord) := by decide

private theorem rowTrace36_kill : evalList dmModel rowFactors36 = 1 := by
  calc
    evalList dmModel rowFactors36 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors36) :=
      (eval_rightProduct dmModel rowFactors36).symm
    _ = eval dmModel.val rowTrace36.lhs := by rw [rowTrace36_lhs]
    _ = eval dmModel.val rowTrace36.rhs := rowTrace36_sound
    _ = 1 := by rw [rowTrace36_rhs]; rfl

/- Row 37: source relation 3662, shape `br(restrict)`. -/
def rowTrace37 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm_mul_left w2028 w156 w328)
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w2027 w233 w328)
                  (.mul
                    (.trans
                      (.mul
                        (.comm
                        (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.refl w83)
                        )
                        (.sq
                        (.refl w83)
                        )
                        )
                        (.deep w2030)
                      )
                      (.mul_one w2029)
                    )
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
                )
                (.deep w2032)
              )
              (.mul_one w2033)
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
        (.trans
          (.mul
            (.mul
              (.refl w2029)
              (.refl w423)
            )
            (.refl w333)
          )
          (.trans
            (.assoc w2029 w423 w333)
            (.mul
              (.refl w2029)
              (.refl w2034)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w2029)
              (.mul
                (.refl w423)
                (.refl w333)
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
                        (.refl w83)
                      )
                      (.symm
                        (.inv_comm w83 w37)
                      )
                    )
                    (.sq
                      (.refl w83)
                    )
                  )
                  (.comm_inv_left w2035 w328)
                )
                (.trans
                  (.mul
                    (.trans
                      (.inv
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
                      )
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2037)
                        )
                        (.mul
                        (.refl w2037)
                        (.symm
                        (.deep w2038)
                        )
                        )
                        )
                        (.mul
                        (.refl w2037)
                        (.symm
                        (.mul_self w2036)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2037 w2036 w2036)
                        )
                        )
                        (.mul
                        (.inv_mul w2036)
                        (.refl w2036)
                        )
                        )
                        (.one_mul w2036)
                      )
                    )
                    (.deep w2040)
                  )
                  (.mul_one w2036)
                )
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
                    (.refl w83)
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
          (.mul
            (.refl w2036)
            (.trans
              (.swap w423 w333)
              (.trans
                (.mul
                  (.mul
                    (.refl w333)
                    (.refl w423)
                  )
                  (.deep w2041)
                )
                (.mul_one w2042)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w2036 w333 w423)
              )
              (.mul
                (.swap w2036 w333)
                (.refl w423)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w333)
                    (.refl w2036)
                  )
                  (.deep w2043)
                )
                (.mul_one w2044)
              )
              (.refl w423)
            )
          )
          (.assoc w333 w2036 w423)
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
                  (.refl w83)
                )
                (.comm_mul_left w1 w1 w83)
              )
              (.symm
                (.mul_self w155)
              )
            )
            (.refl w156)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w155)
                        (.refl w156)
                      )
                      (.refl w155)
                    )
                    (.trans
                      (.assoc w155 w156 w155)
                      (.mul
                        (.refl w155)
                        (.refl w2045)
                      )
                    )
                  )
                  (.mul
                    (.refl w155)
                    (.refl w155)
                  )
                )
                (.trans
                  (.assoc w155 w2045 w2046)
                  (.mul
                    (.refl w155)
                    (.trans
                      (.assoc w156 w155 w2046)
                      (.mul
                        (.refl w156)
                        (.refl w2047)
                      )
                    )
                  )
                )
              )
              (.refl w156)
            )
            (.trans
              (.assoc w155 w2048 w156)
              (.mul
                (.refl w155)
                (.trans
                  (.assoc w156 w2047 w156)
                  (.mul
                    (.refl w156)
                    (.trans
                      (.assoc w155 w2046 w156)
                      (.mul
                        (.refl w155)
                        (.trans
                        (.assoc w155 w155 w156)
                        (.mul
                        (.refl w155)
                        (.refl w2049)
                        )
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
                        (.refl w2053)
                        (.mul
                        (.refl w155)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w156 w155 w2050)
                        )
                        (.mul
                        (.swap w156 w155)
                        (.refl w2050)
                        )
                        )
                        (.assoc w2049 w2054 w2050)
                        )
                        (.assoc w155 w156 w2055)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w155 w155 w2056)
                        )
                        (.mul
                        (.mul_self w155)
                        (.refl w2056)
                        )
                        )
                        )
                        (.mul
                        (.refl w233)
                        (.mul
                        (.refl w156)
                        (.mul
                        (.refl w2054)
                        (.mul
                        (.refl w155)
                        (.trans
                        (.swap w155 w156)
                        (.assoc w156 w155 w2057)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w233)
                        (.mul
                        (.refl w156)
                        (.mul
                        (.refl w2054)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w155 w156 w2058)
                        )
                        (.mul
                        (.swap w155 w156)
                        (.refl w2058)
                        )
                        )
                        (.assoc w2045 w2057 w2058)
                        )
                        (.assoc w156 w155 w2059)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w233)
                        (.mul
                        (.refl w156)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2054 w156 w2060)
                        )
                        (.mul
                        (.swap w2054 w156)
                        (.refl w2060)
                        )
                        )
                        (.assoc w2061 w2062 w2060)
                        )
                        (.assoc w156 w2054 w2063)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w233)
                        (.trans
                        (.symm
                        (.assoc w156 w156 w2064)
                        )
                        (.mul
                        (.mul_self w156)
                        (.refl w2064)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w233)
                        (.mul
                        (.refl w157)
                        (.mul
                        (.refl w2054)
                        (.mul
                        (.refl w2062)
                        (.mul
                        (.refl w155)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2057 w155 w2057)
                        )
                        (.mul
                        (.swap w2057 w155)
                        (.refl w2057)
                        )
                        )
                        (.assoc w2058 w2065 w2057)
                        )
                        (.assoc w155 w2057 w2066)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w233)
                        (.mul
                        (.refl w157)
                        (.mul
                        (.refl w2054)
                        (.mul
                        (.refl w2062)
                        (.trans
                        (.symm
                        (.assoc w155 w155 w2067)
                        )
                        (.mul
                        (.mul_self w155)
                        (.refl w2067)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w233)
                      (.mul
                        (.refl w157)
                        (.mul
                        (.refl w2054)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2062 w233 w2067)
                        )
                        (.mul
                        (.swap w2062 w233)
                        (.refl w2067)
                        )
                        )
                        (.assoc w2068 w2069 w2067)
                        )
                        (.assoc w233 w2062 w2070)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w233)
                    (.mul
                      (.refl w157)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2054 w233 w2071)
                        )
                        (.mul
                        (.swap w2054 w233)
                        (.refl w2071)
                        )
                        )
                        (.assoc w2072 w2073 w2071)
                        )
                        (.assoc w233 w2054 w2074)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w233)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w157 w233 w2075)
                        )
                        (.mul
                        (.swap w157 w233)
                        (.refl w2075)
                        )
                      )
                      (.assoc w2076 w2077 w2075)
                    )
                    (.assoc w233 w157 w2078)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w233 w233 w2079)
                )
                (.mul
                  (.mul_self w233)
                  (.refl w2079)
                )
              )
            )
            (.mul
              (.refl w1715)
              (.mul
                (.refl w157)
                (.mul
                  (.refl w2077)
                  (.mul
                    (.refl w2054)
                    (.mul
                      (.refl w2073)
                      (.mul
                        (.refl w2062)
                        (.mul
                        (.refl w2069)
                        (.mul
                        (.refl w2057)
                        (.trans
                        (.swap w2065 w2057)
                        (.assoc w2057 w2065 w2080)
                        )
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
            (.refl w1715)
            (.mul
              (.refl w157)
              (.mul
                (.refl w2077)
                (.mul
                  (.refl w2054)
                  (.mul
                    (.refl w2073)
                    (.mul
                      (.refl w2062)
                      (.mul
                        (.refl w2069)
                        (.trans
                        (.symm
                        (.assoc w2057 w2057 w2081)
                        )
                        (.mul
                        (.mul_self w2057)
                        (.refl w2081)
                        )
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
      (.refl w328)
    )
    (.deep w2091)
  )
)

private def rowFactors37 : List CWord :=
  [ w333, w2036, w423 ]

private theorem rowTrace37_checked : rowTrace37.check = true := by decide

private theorem rowTrace37_sound :
    eval dmModel.val rowTrace37.lhs = eval dmModel.val rowTrace37.rhs :=
  Deriv.sound dmModel rowTrace37 rowTrace37_checked

private theorem rowTrace37_lhs :
    rowTrace37.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors37 := by decide

private theorem rowTrace37_rhs : rowTrace37.rhs = (.one : CWord) := by decide

private theorem rowTrace37_kill : evalList dmModel rowFactors37 = 1 := by
  calc
    evalList dmModel rowFactors37 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors37) :=
      (eval_rightProduct dmModel rowFactors37).symm
    _ = eval dmModel.val rowTrace37.lhs := by rw [rowTrace37_lhs]
    _ = eval dmModel.val rowTrace37.rhs := rowTrace37_sound
    _ = 1 := by rw [rowTrace37_rhs]; rfl

/- Row 38: source relation 3667, shape `br(restrict)`. -/
def rowTrace38 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm_mul_left w2028 w156 w37)
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w2027 w233 w37)
                  (.mul
                    (.trans
                      (.mul
                        (.comm
                        (.comm
                        (.sq
                        (.refl w1)
                        )
                        (.refl w83)
                        )
                        (.sq
                        (.refl w1)
                        )
                        )
                        (.deep w2093)
                      )
                      (.mul_one w2092)
                    )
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
                  )
                )
                (.deep w2095)
              )
              (.mul_one w2096)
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
                (.refl w1)
              )
            )
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w2092)
              (.refl w1236)
            )
            (.refl w623)
          )
          (.trans
            (.assoc w2092 w1236 w623)
            (.mul
              (.refl w2092)
              (.refl w2097)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w2092)
              (.mul
                (.refl w1236)
                (.refl w623)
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
                        (.refl w83)
                      )
                      (.symm
                        (.inv_comm w83 w37)
                      )
                    )
                    (.sq
                      (.refl w1)
                    )
                  )
                  (.comm_inv_left w2035 w37)
                )
                (.trans
                  (.mul
                    (.trans
                      (.inv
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
                      )
                      (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.mul_one w2099)
                        )
                        (.mul
                        (.refl w2099)
                        (.symm
                        (.deep w2100)
                        )
                        )
                        )
                        (.mul
                        (.refl w2099)
                        (.symm
                        (.mul_self w2098)
                        )
                        )
                        )
                        (.symm
                        (.assoc w2099 w2098 w2098)
                        )
                        )
                        (.mul
                        (.inv_mul w2098)
                        (.refl w2098)
                        )
                        )
                        (.one_mul w2098)
                      )
                    )
                    (.deep w2101)
                  )
                  (.mul_one w2098)
                )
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
            )
          )
          (.mul
            (.refl w2098)
            (.trans
              (.swap w1236 w623)
              (.trans
                (.mul
                  (.mul
                    (.refl w623)
                    (.refl w1236)
                  )
                  (.deep w2102)
                )
                (.mul_one w2103)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w2098 w623 w1236)
              )
              (.mul
                (.swap w2098 w623)
                (.refl w1236)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w623)
                    (.refl w2098)
                  )
                  (.deep w2104)
                )
                (.mul_one w2105)
              )
              (.refl w1236)
            )
          )
          (.assoc w623 w2098 w1236)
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
                  (.refl w83)
                )
                (.comm_mul_left w1 w1 w83)
              )
              (.symm
                (.mul_self w155)
              )
            )
            (.refl w156)
          )
          (.trans
            (.mul
              (.trans
                (.mul
                  (.trans
                    (.mul
                      (.mul
                        (.refl w155)
                        (.refl w156)
                      )
                      (.refl w155)
                    )
                    (.trans
                      (.assoc w155 w156 w155)
                      (.mul
                        (.refl w155)
                        (.refl w2045)
                      )
                    )
                  )
                  (.mul
                    (.refl w155)
                    (.refl w155)
                  )
                )
                (.trans
                  (.assoc w155 w2045 w2046)
                  (.mul
                    (.refl w155)
                    (.trans
                      (.assoc w156 w155 w2046)
                      (.mul
                        (.refl w156)
                        (.refl w2047)
                      )
                    )
                  )
                )
              )
              (.refl w156)
            )
            (.trans
              (.assoc w155 w2048 w156)
              (.mul
                (.refl w155)
                (.trans
                  (.assoc w156 w2047 w156)
                  (.mul
                    (.refl w156)
                    (.trans
                      (.assoc w155 w2046 w156)
                      (.mul
                        (.refl w155)
                        (.trans
                        (.assoc w155 w155 w156)
                        (.mul
                        (.refl w155)
                        (.refl w2049)
                        )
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
                        (.refl w2053)
                        (.mul
                        (.refl w155)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w156 w155 w2050)
                        )
                        (.mul
                        (.swap w156 w155)
                        (.refl w2050)
                        )
                        )
                        (.assoc w2049 w2054 w2050)
                        )
                        (.assoc w155 w156 w2055)
                        )
                        )
                        )
                        (.trans
                        (.symm
                        (.assoc w155 w155 w2056)
                        )
                        (.mul
                        (.mul_self w155)
                        (.refl w2056)
                        )
                        )
                        )
                        (.mul
                        (.refl w233)
                        (.mul
                        (.refl w156)
                        (.mul
                        (.refl w2054)
                        (.mul
                        (.refl w155)
                        (.trans
                        (.swap w155 w156)
                        (.assoc w156 w155 w2057)
                        )
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w233)
                        (.mul
                        (.refl w156)
                        (.mul
                        (.refl w2054)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w155 w156 w2058)
                        )
                        (.mul
                        (.swap w155 w156)
                        (.refl w2058)
                        )
                        )
                        (.assoc w2045 w2057 w2058)
                        )
                        (.assoc w156 w155 w2059)
                        )
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w233)
                        (.mul
                        (.refl w156)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2054 w156 w2060)
                        )
                        (.mul
                        (.swap w2054 w156)
                        (.refl w2060)
                        )
                        )
                        (.assoc w2061 w2062 w2060)
                        )
                        (.assoc w156 w2054 w2063)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w233)
                        (.trans
                        (.symm
                        (.assoc w156 w156 w2064)
                        )
                        (.mul
                        (.mul_self w156)
                        (.refl w2064)
                        )
                        )
                        )
                        )
                        (.mul
                        (.refl w233)
                        (.mul
                        (.refl w157)
                        (.mul
                        (.refl w2054)
                        (.mul
                        (.refl w2062)
                        (.mul
                        (.refl w155)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2057 w155 w2057)
                        )
                        (.mul
                        (.swap w2057 w155)
                        (.refl w2057)
                        )
                        )
                        (.assoc w2058 w2065 w2057)
                        )
                        (.assoc w155 w2057 w2066)
                        )
                        )
                        )
                        )
                        )
                        )
                      )
                      (.mul
                        (.refl w233)
                        (.mul
                        (.refl w157)
                        (.mul
                        (.refl w2054)
                        (.mul
                        (.refl w2062)
                        (.trans
                        (.symm
                        (.assoc w155 w155 w2067)
                        )
                        (.mul
                        (.mul_self w155)
                        (.refl w2067)
                        )
                        )
                        )
                        )
                        )
                      )
                    )
                    (.mul
                      (.refl w233)
                      (.mul
                        (.refl w157)
                        (.mul
                        (.refl w2054)
                        (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2062 w233 w2067)
                        )
                        (.mul
                        (.swap w2062 w233)
                        (.refl w2067)
                        )
                        )
                        (.assoc w2068 w2069 w2067)
                        )
                        (.assoc w233 w2062 w2070)
                        )
                        )
                      )
                    )
                  )
                  (.mul
                    (.refl w233)
                    (.mul
                      (.refl w157)
                      (.trans
                        (.trans
                        (.trans
                        (.symm
                        (.assoc w2054 w233 w2071)
                        )
                        (.mul
                        (.swap w2054 w233)
                        (.refl w2071)
                        )
                        )
                        (.assoc w2072 w2073 w2071)
                        )
                        (.assoc w233 w2054 w2074)
                      )
                    )
                  )
                )
                (.mul
                  (.refl w233)
                  (.trans
                    (.trans
                      (.trans
                        (.symm
                        (.assoc w157 w233 w2075)
                        )
                        (.mul
                        (.swap w157 w233)
                        (.refl w2075)
                        )
                      )
                      (.assoc w2076 w2077 w2075)
                    )
                    (.assoc w233 w157 w2078)
                  )
                )
              )
              (.trans
                (.symm
                  (.assoc w233 w233 w2079)
                )
                (.mul
                  (.mul_self w233)
                  (.refl w2079)
                )
              )
            )
            (.mul
              (.refl w1715)
              (.mul
                (.refl w157)
                (.mul
                  (.refl w2077)
                  (.mul
                    (.refl w2054)
                    (.mul
                      (.refl w2073)
                      (.mul
                        (.refl w2062)
                        (.mul
                        (.refl w2069)
                        (.mul
                        (.refl w2057)
                        (.trans
                        (.swap w2065 w2057)
                        (.assoc w2057 w2065 w2080)
                        )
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
            (.refl w1715)
            (.mul
              (.refl w157)
              (.mul
                (.refl w2077)
                (.mul
                  (.refl w2054)
                  (.mul
                    (.refl w2073)
                    (.mul
                      (.refl w2062)
                      (.mul
                        (.refl w2069)
                        (.trans
                        (.symm
                        (.assoc w2057 w2057 w2081)
                        )
                        (.mul
                        (.mul_self w2057)
                        (.refl w2081)
                        )
                        )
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
    (.deep w2106)
  )
)

private def rowFactors38 : List CWord :=
  [ w623, w2098, w1236 ]

private theorem rowTrace38_checked : rowTrace38.check = true := by decide

private theorem rowTrace38_sound :
    eval dmModel.val rowTrace38.lhs = eval dmModel.val rowTrace38.rhs :=
  Deriv.sound dmModel rowTrace38 rowTrace38_checked

private theorem rowTrace38_lhs :
    rowTrace38.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors38 := by decide

private theorem rowTrace38_rhs : rowTrace38.rhs = (.one : CWord) := by decide

private theorem rowTrace38_kill : evalList dmModel rowFactors38 = 1 := by
  calc
    evalList dmModel rowFactors38 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors38) :=
      (eval_rightProduct dmModel rowFactors38).symm
    _ = eval dmModel.val rowTrace38.lhs := by rw [rowTrace38_lhs]
    _ = eval dmModel.val rowTrace38.rhs := rowTrace38_sound
    _ = 1 := by rw [rowTrace38_rhs]; rfl

/- Row 39: source relation 3684, shape `br(restrict)`. -/
def rowTrace39 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm_mul_left w2107 w46 w90)
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w356 w91 w90)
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
                        (.refl w83)
                        (.refl w2)
                        )
                        )
                        (.deep w2108)
                      )
                      (.mul_one w357)
                    )
                    (.comm
                      (.sq
                        (.comm
                        (.refl w1)
                        (.refl w2)
                        )
                      )
                      (.comm
                        (.refl w83)
                        (.refl w2)
                      )
                    )
                  )
                )
                (.deep w2110)
              )
              (.mul_one w2112)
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
                (.refl w83)
                (.refl w2)
              )
            )
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w357)
              (.refl w2111)
            )
            (.refl w120)
          )
          (.trans
            (.assoc w357 w2111 w120)
            (.mul
              (.refl w357)
              (.refl w2113)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w357)
              (.mul
                (.refl w2111)
                (.refl w120)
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
                        (.refl w83)
                        (.refl w2)
                      )
                    )
                    (.symm
                      (.inv_comm w90 w91)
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
                    (.refl w83)
                    (.refl w2)
                  )
                )
              )
            )
          )
          (.mul
            (.refl w365)
            (.trans
              (.swap w93 w120)
              (.trans
                (.mul
                  (.mul
                    (.refl w120)
                    (.refl w93)
                  )
                  (.deep w2114)
                )
                (.mul_one w2115)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w365 w120 w93)
              )
              (.mul
                (.swap w365 w120)
                (.refl w93)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w120)
                    (.refl w365)
                  )
                  (.deep w2116)
                )
                (.mul_one w2117)
              )
              (.refl w93)
            )
          )
          (.assoc w120 w365 w93)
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
      (.refl w90)
    )
    (.deep w2163)
  )
)

private def rowFactors39 : List CWord :=
  [ w120, w365, w93 ]

private theorem rowTrace39_checked : rowTrace39.check = true := by decide

private theorem rowTrace39_sound :
    eval dmModel.val rowTrace39.lhs = eval dmModel.val rowTrace39.rhs :=
  Deriv.sound dmModel rowTrace39 rowTrace39_checked

private theorem rowTrace39_lhs :
    rowTrace39.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors39 := by decide

private theorem rowTrace39_rhs : rowTrace39.rhs = (.one : CWord) := by decide

private theorem rowTrace39_kill : evalList dmModel rowFactors39 = 1 := by
  calc
    evalList dmModel rowFactors39 =
        eval dmModel.val (MpcC6WeightedTracePrefix.rightProduct rowFactors39) :=
      (eval_rightProduct dmModel rowFactors39).symm
    _ = eval dmModel.val rowTrace39.lhs := by rw [rowTrace39_lhs]
    _ = eval dmModel.val rowTrace39.rhs := rowTrace39_sound
    _ = 1 := by rw [rowTrace39_rhs]; rfl

/- Row 40: source relation 3685, shape `br(restrict)`. -/
def rowTrace40 : Deriv :=
  (.trans
  (.symm
    (.trans
      (.trans
        (.trans
          (.comm_mul_left w2107 w46 w170)
          (.mul
            (.trans
              (.mul
                (.trans
                  (.comm_mul_left w356 w91 w170)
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
                        (.refl w0)
                        )
                        )
                        (.deep w2164)
                      )
                      (.mul_one w372)
                    )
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
                  )
                )
                (.deep w2166)
              )
              (.mul_one w2167)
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
                (.refl w0)
              )
            )
          )
        )
        (.trans
          (.mul
            (.mul
              (.refl w372)
              (.refl w1289)
            )
            (.refl w887)
          )
          (.trans
            (.assoc w372 w1289 w887)
            (.mul
              (.refl w372)
              (.refl w2168)
            )
          )
        )
      )
      (.trans
        (.trans
          (.trans
            (.mul
              (.refl w372)
              (.mul
                (.refl w1289)
                (.refl w887)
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
            )
          )
          (.mul
            (.refl w374)
            (.trans
              (.swap w1289 w887)
              (.trans
                (.mul
                  (.mul
                    (.refl w887)
                    (.refl w1289)
                  )
                  (.deep w2169)
                )
                (.mul_one w2170)
              )
            )
          )
        )
        (.trans
          (.trans
            (.trans
              (.symm
                (.assoc w374 w887 w1289)
              )
              (.mul
                (.swap w374 w887)
                (.refl w1289)
              )
            )
            (.mul
              (.trans
                (.mul
                  (.mul
                    (.refl w887)
                    (.refl w374)
                  )
                  (.deep w2171)
                )
                (.mul_one w2172)
              )
              (.refl w1289)
            )
          )
          (.assoc w887 w374 w1289)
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
      (.refl w170)
    )
    (.deep w2173)
  )
)

private def rowFactors40 : List CWord :=
  [ w887, w374, w1289 ]

private theorem rowTrace40_checked : rowTrace40.check = true := by decide

private theorem rowTrace40_sound :
    eval dmModel.val rowTrace40.lhs = eval dmModel.val rowTrace40.rhs :=
  Deriv.sound dmModel rowTrace40 rowTrace40_checked

private theorem rowTrace40_lhs :
    rowTrace40.lhs = MpcC6WeightedTracePrefix.rightProduct rowFactors40 := by decide

private theorem rowTrace40_rhs : rowTrace40.rhs = (.one : CWord) := by decide

end GQ2.Dyadic.Instances.MpcC6WeightedTraceFinal
