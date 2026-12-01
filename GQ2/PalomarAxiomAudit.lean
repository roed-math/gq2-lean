/-
Copyright (c) 2026 David Roe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Roe, roed@mit.edu, using Claude Opus-4.8, Fable-5, and OpenAI Codex
-/
module

public import SolutionQTwo
public import SolutionDyadic
public import Lean

/-!
# Axiom audit for the Palomar solutions

Imports only the two Palomar solution modules and checks that the three submitted theorems depend
on no axioms beyond Lean's standard three.

    lake env lean GQ2/PalomarAxiomAudit.lean
-/

open Lean

namespace GQ2.PalomarAxiomAudit

def solutionDeclarations : List Name :=
  [ ``GQ2.gammaA_equiv_absGalQ2
  , ``GQ2.gammaR_equiv_absGalQ2
  , ``GQ2.Dyadic.exists_gammaR_equiv_galK ]

def permittedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  for n in solutionDeclarations do
    let axs ← collectAxioms n
    let unexpected := axs.filter fun a => !permittedAxioms.contains a
    unless unexpected.isEmpty do
      throwError "Palomar audit: {n} uses non-standard axioms: {unexpected}"
  IO.println "Palomar axiom audit: all three solutions use only the standard three"

end GQ2.PalomarAxiomAudit
