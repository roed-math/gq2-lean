#!/usr/bin/env python3
"""Write the Palomar challenge files from the vocabulary modules.

    make_challenge.py            regenerate ChallengeQTwo.lean and ChallengeDyadic.lean
    make_challenge.py --check    fail if either file is out of date

A challenge is the body of `GQ2/Vocabulary/Base.lean`, then the body of the specific vocabulary
module, then the theorem statements.  Declarations are copied verbatim and only docstrings are
shortened: the comparator requires every definition in a statement to be the same constant in the
challenge and in the library.
"""
import os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

CHALLENGES = {
    'ChallengeQTwo': ('QTwo', '''# A presentation of the absolute Galois group of `ℚ₂`

Let `F₄` be the free profinite group on `σ, τ, x₀, x₁`.  A finite quotient of `F₄` is *admissible*
when the images of the generators generate it, satisfy the tame relation `τ^σ = τ²` and one wild
relation, and the normal closure of the images of `x₀, x₁` is a 2-group.  The candidate group is
`F₄ ⧸ N`, with `N` the intersection of the kernels of all admissible finite quotients.

Two wild relations give two candidates: `GQ2.GammaA`, with `h₀ u₁⁻¹ x₁^σ c₀ = 1`
(`GQ2.Marking.WildRel`), and `GQ2.GammaR`, with `(x₀^σ)⁻¹ a x₁² c = 1` (`GQ2.Marking.WildRelR`).
Both theorems at the end of this file say the candidate is isomorphic, as a topological group, to
`Gal(ℚ̄₂/ℚ₂)`.

Conventions: `x^g = g⁻¹xg`, `[x,y] = x⁻¹y⁻¹xy`, and `x^ω₂` is the 2-primary part of a finite-order
element `x`.''', '''namespace GQ2

/-- The absolute Galois group of `ℚ₂` is isomorphic, as a topological group, to `Γ_A`. -/
theorem gammaA_equiv_absGalQ2 :
    Nonempty (ContinuousMulEquiv GammaA AbsGalQ2) := sorry

/-- The absolute Galois group of `ℚ₂` is isomorphic, as a topological group, to `Γ_R`. -/
theorem gammaR_equiv_absGalQ2 :
    Nonempty (ContinuousMulEquiv GammaR AbsGalQ2) := sorry

end GQ2
'''),
    'ChallengeDyadic': ('Dyadic', '''# Presentations of the absolute Galois groups of finite extensions of `ℚ₂`

For `n, q : ℕ` and a word `R` in letters `σ, τ, x₀, …, x_n`, the candidate group `Γ(n, q, R)`
(`GQ2.Dyadic.GammaR`) is the largest quotient of the free profinite group on those letters all of
whose finite quotients satisfy `τ^σ = τ^q` and `R = 1` and have the normal closure of the images of
the `x_i` a 2-group.

The theorem at the end of this file: for a finite extension `K / ℚ₂` in which a square root of `-1`
generates a ramified extension, `Gal(ℚ̄₂/K)` is isomorphic, as a topological group, to `Γ(n, q, R)`
with `n = [K : ℚ₂]`, `q` the residue cardinality of `K`, and `R` in one of the word families of
`GQ2.Dyadic.IsBranchWord`.

Words are syntax (`GQ2.Dyadic.PWord`): products, inverses, conjugates `u^g = g⁻¹ug`, commutators
`[u,v] = u⁻¹v⁻¹uv`, and powers with exponents in `ℤ`, `ℤ₂` or `ℤ̂`.''', '''namespace GQ2.Dyadic

open GQ2

local notation "ℚ̄₂" => AlgebraicClosure ℚ_[2]

/-- Let `K` be a finite extension of `ℚ₂` in which a square root of `-1` generates a ramified
extension.  Then `Gal(ℚ̄₂/K)` is isomorphic, as a topological group, to `Γ(n, q, R)`, where
`n = [K : ℚ₂]`, `q` is the residue cardinality of `K`, and `R` is a word in one of the families of
`IsBranchWord`. -/
theorem exists_gammaR_equiv_galK (K : IntermediateField ℚ_[2] ℚ̄₂) [FiniteDimensional ℚ_[2] K]
    (δ : ℚ̄₂) (hδ : δ ^ 2 = -1) (hram : ¬ HasEqualNormValueGroups K δ) :
    ∃ R : PWord (Generator (Module.finrank ℚ_[2] K)),
      IsBranchWord (Module.finrank ℚ_[2] K) R ∧
      Nonempty (ContinuousMulEquiv
        (GammaR (Module.finrank ℚ_[2] K) (residueCard K) R) (GalK K)) := sorry

end GQ2.Dyadic
'''),
}


def trim_docs(text, maxl=4):
    """Keep the first paragraph of each docstring, at most `maxl` lines, cut at a sentence end."""
    lines, res, i = text.split('\n'), [], 0
    while i < len(lines):
        if lines[i].lstrip().startswith('/--'):
            j = i
            while j < len(lines) and '-/' not in lines[j]:
                j += 1
            block = lines[i:j + 1]
            k = 0
            while k < len(block) and block[k].strip():
                k += 1
            para = block[:k]
            if len(para) > maxl or k < len(block):
                para = para[:maxl]
                body = '\n'.join(para)
                if body.rstrip().endswith('-/'):
                    body = body.rstrip()[:-2].rstrip()
                cut = max(body.rfind('. '), body.rfind('.\n'))
                if not body.endswith('.') and cut > len('/-- ') + 20:
                    body = body[:cut + 1]
                para = (body.rstrip() + ' -/').split('\n')
            res += para
            i = j + 1
            continue
        res.append(lines[i])
        i += 1
    return '\n'.join(res)


def split(part):
    text = open(os.path.join(REPO, f'GQ2/Vocabulary/{part}.lean')).read()
    head, sep, body = text.partition('\n/-! ### ')
    assert sep, part
    imports = [l for l in head.split('\n') if l.startswith('public import Mathlib')]
    copyright_ = head[:head.index('module\n')]
    return copyright_, imports, trim_docs('/-! ### ' + body)


ok = True
for name, (part, doc, theorems) in CHALLENGES.items():
    cr, imports, base = split('Base')
    _, imports2, spec = split(part)
    assert imports == imports2
    text = (cr + 'module\n\n' + '\n'.join(imports) + '\n\n@[expose] public section\n\n/-!\n' + doc
            + '\n\nEvery declaration imports Mathlib only.  The definitions are those of the library'
            + '\n(`GQ2/Vocabulary/`), copied by `scripts/palomar/make_challenge.py` with shortened docstrings.\n-/\n\n'
            + base.rstrip() + '\n\n' + spec.rstrip() + '\n\n/-! ### The statement -/\n' + theorems)
    path = os.path.join(REPO, name + '.lean')
    if '--check' in sys.argv:
        if not os.path.exists(path) or open(path).read() != text:
            print(f'{name}.lean is out of date; run scripts/palomar/make_challenge.py')
            ok = False
    else:
        open(path, 'w').write(text)
        print(f'{name}.lean: {len(text.splitlines())} lines, {len(text.encode())} bytes')
sys.exit(0 if ok else 1)
