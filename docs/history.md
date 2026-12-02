# Development history

This file records how the repository reached its current state. The [README](../README.md)
describes that state; the project site <https://roed314.github.io/gq2/development/> has the
authors' accounts of how the presentation was found. Costs, models and tooling for each phase are
in the `automation` sections of [`formalization.yaml`](../formalization.yaml) and
[`dyadic/formalization.yaml`](dyadic/formalization.yaml).

## Timeline

| Dates (2026) | Phase | Outcome |
|---|---|---|
| 07-01 to 07-14 | Formalization of the paper | $G_{\mathbf{Q}_2}\cong\Gamma_A$ proved (main proof complete 07-08), with nine cited results stated as Lean axioms |
| to 07-26 | $\Gamma_R$ verification | $G_{\mathbf{Q}_2}\cong\Gamma_R$ proved; the library has contained no `sorry` since 07-26 |
| 07-28 to 08-21, 09-17 and 09-18 | Dyadic campaign | $G_K\cong\Gamma(n,q,R)$ for finite $K/\mathbf{Q}_2$ with $K(\sqrt{-1})/K$ ramified, with two further axioms for inputs over $K$ |
| 08-11 | Explicit-input refactor | The nine inputs bundled as the hypothesis `LiteratureInputs` |
| 10-16 to 10-17 | Tau Ceti discharge | All eleven axioms proved from the Tau Ceti library; the library declares no axiom |
| 11-30 to 12-01 | Palomar packaging | Mathlib-only challenge files, port to Lean's module system, one metadata file per entry |

## The paper and its nine axioms

The formalization started from the PDF retained at
[`paper/A_Profinite_Presentation_for_G__Q_2.pdf`](../paper/A_Profinite_Presentation_for_G__Q_2.pdf).
That PDF is the manuscript *A Profinite Presentation of the Absolute Galois Group of* $\mathbf{Q}_2$
by David Corneliu Turturean, dated 2026-06-26. The proof cites nine classical local-arithmetic
results that Mathlib does not provide, labelled B1, B3c, B5 to B10 and B11a in section B of
[`literature-axioms.md`](literature-axioms.md). Until 2026-10-17 they were nine Lean axioms in
`GQ2/Foundations/Axioms.lean`, assembled into a `LiteratureInputs` instance by
`GQ2/Foundations/AxiomInstance.lean`. Their statements, citations and deviations from the cited
formulations are in [`literature-axioms.md`](literature-axioms.md).

The web writeup, by David Roe and David Turturean, is the maintained revision of the paper and
may change its exposition and theorem
numbering, so cross-references between the paper and Lean use semantic identifiers and declaration
names; see [`paper-api.md`](paper-api.md).

## The $\Gamma_R$ verification

$\Gamma_R$ is a candidate presentation found independently, before the paper's. Verifying it is a
replacement theorem: the paper's finite-target induction is reused unchanged, and the four inputs
specific to the candidate (tame and marked pro-2 boundary, Fox row, Stokes and duality, quadratic
Gauss signs) are proved again for $\Gamma_R$.

The route needs one input the paper's does not: an instance of Labute's classification identifying
the pro-2 quotient $D_R$ with the dyadic normal form $D_0$. It was first carried as an explicit
hypothesis `BLabHypothesis` ([`GQ2/Roe/MarkedPro2.lean`](../GQ2/Roe/MarkedPro2.lean)), so that the
conditionality was visible in the theorem statement, and a proposal to admit it as a tenth axiom
was declined. It was proved on 2026-07-26 as `GQ2.Roe.Labute.bLab`, by constructing continuous
surjections in both directions along the two-central tower of $D_R$ and concluding with the
profinite Hopfian property. The hypothesis-parametrized theorem `main_presentation_literal_roe`
remains in the library next to its corollary `main_presentation_literal_roe_unconditional`.

The statement, proof chain and decision record are in the "B3 addendum" of
[`literature-axioms.md`](literature-axioms.md). The campaign plan and its outcome are in
[`orchestration/roe-verification-plan.md`](orchestration/roe-verification-plan.md); the board was
archived on 2026-07-26.

## The dyadic campaign

The development in `GQ2/Dyadic/` ran on the branch `dyadic` from 2026-07-28. Its plan, ticket
board and per-wave notes are in [`dyadic/`](dyadic/). It added two axioms for inputs over a
general base field: B5-K (`markedRecipAt`, local reciprocity) and B10-K (`orientedTameQuotientAt`,
the oriented tame quotient).

## The explicit-input refactor

A refactor merged on 2026-08-11 made the proof graph take the nine inputs as a typeclass
hypothesis, `GQ2.LiteratureInputs`, giving the `*_of_inputs` theorems. The unconditional theorems were kept
and select an instance of the bundle.

## The Tau Ceti discharge

On 2026-10-16 and 2026-10-17 the nine inputs were proved from
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) at revision `706344c35`, by one adapter per
input in `GQ2/TauCeti/`. `Axioms.lean` and `AxiomInstance.lean` were deleted, and the nine names
(`GQ2.localReciprocity`, `GQ2.tateDualityAt`, …) became theorems and definitions in
`GQ2/Foundations/TauCetiInstance.lean` with unchanged statements. The same programme on the
`dyadic` branch merged that work (axiom count 11 to 2) and then proved B5-K and B10-K from Tau
Ceti (2 to 0).

Plans and boards: [`orchestration/tauceti-proof-plan.md`](orchestration/tauceti-proof-plan.md),
[`orchestration/tauceti-tickets.md`](orchestration/tauceti-tickets.md),
[`dyadic/tauceti-discharge-plan.md`](dyadic/tauceti-discharge-plan.md) and
[`dyadic/tauceti-discharge-tickets.md`](dyadic/tauceti-discharge-tickets.md).

## Palomar packaging

On 2026-11-30 and 2026-12-01 the two results were packaged for the Palomar registry: the
statements were restated over Mathlib alone (`GQ2/Vocabulary/`, the two challenge files), every
Lean file was ported to the module system, three trace files of more than 10,000 lines were split
into parts, and the dyadic entry received its own metadata file.

## Files removed during packaging

The following were removed on 2026-12-01 because they described an earlier state of the library.
They remain in the Git history up to commit `c2622d73`.

- `atlas-audit.md` and `atlas-audit-roe.md`, the Lean Atlas reports of 2026-07-26. They reported
  the nine axioms of that date and predated `GQ2/Dyadic/`. Their review cones were 30 of 1,789
  declarations for `GQ2.SectionTen.main_surjection_count'` and 32 of 2,342 for
  `GQ2.main_presentation_literal_roe_unconditional`; see [`atlas.md`](atlas.md).
- `docs/axiom-closure.md` and its generator (`scripts/axiom_closure.sh`, `scripts/axiom_closure.py`,
  `scripts/AxiomClosureProbe.lean`). The document listed, per axiom, the project definitions a
  reader must consult to know what the axiom asserts (115 across the nine), as of 2026-07-27.
- The staged certificate packets of waves W361 to W366 (`generated/general-*-staged/`), the
  scripts that produced and checked them (`scripts/w361_*` to `scripts/w366_*`), and the five
  exporter modules `GQ2/Dyadic/Word/General*Export.lean`. The packets pinned hashes of the Lean
  sources as they were before the module port. Notes under [`dyadic/`](dyadic/) that cite these
  paths refer to that history.
- `formalization_old.yaml` (the metadata in the v0.3 format), the smoke tests
  `GQ2/TauCeti/Smoke.lean` and `GQ2/TauCeti/SmokeK.lean`, two build logs under `docs/dyadic/`, and
  a copy of generic Lean agent tooling under `.claude/`.

[`orchestration/`](orchestration/) and the per-wave notes in [`dyadic/`](dyadic/) are the archive
of the agent workflow. Their ticket states are not current status, and they cite files as they
were when the notes were written.
