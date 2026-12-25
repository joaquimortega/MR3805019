# Blueprint: sampling of real multivariate polynomials
Paper: R. J. Berman, J. Ortega-Cerdà, Amer. J. Math. 140 (2018), 789–820. The PDF is authoritative (`literature/`, local); the TeX is an older version with the same mathematics.
The `.lean` files of `RealSampling/` are the source of the statements; the documents `Mxx_*.md` contain the proofs, in the detail needed to formalize them.

| Module | Lean files | Paper | Depends on |
|---|---|---|---|
| M00 | `Defs`, `Equilibrium` | Sections 1, 2.1, 2.2 | |
| M01 | `Algebra/PolySpace`, `Algebra/HilbertFunction`, `Geometry/Relation` | `dim H_k = d kⁿ + O(k^{n-1})` | M00 |
| M02 | `Hilbert/Kernel`, `Hilbert/Transport` | (1.7), claim p. 814, transport plans | M00 |
| M03 | `Hilbert/OffDiagonal` | Theorem 17, claim p. 812 | M01, M02 |
| M04 | `Hilbert/Sampling` | Theorem 1 | M03 |
| M05 | `Hilbert/Interpolation` | Theorem 5 | M03 |
| M06 | `OneVariable/Doubling`, `/Tube`, `/Jackson` | one-variable tools | |
| M07 | `Geometry/Analyticity`, `/Charts`, `/Volume` | charts, volume | M01 |
| M08 | `Tube/BernsteinWalsh`, `/Majorant`, `/Complexification` | Theorem 10, Lemma 8, (2.7) | M06, M07 |
| M09 | `Estimates/Bernstein`, `/Peak`, `/Kernel` | Theorem 9, (1.4), (2.4) | M03, M08 |
| M10 | `Estimates/Converse` | Theorem 11 | M07 |
| M11 | `Estimates/Carleson`, `/Separation`, `/Nets` | Prop. 12, Cor. 13, Prop. 14–16, Theorem 3 | M02, M09, M10 |
| M12 | `Convex/Interval`, `/Ball`, `/Domain` | Theorem 4 | M01, M02, M04, M06 |
| M13 | `Extremal/LowerBound`, `/Siciak` (+ vendored `Extremal/Hormander`) | Proposition 7 | M07, M08 |
| M14 | `OneVariable/OrthogonalPolynomials` | Section 3.4 | M02 |
| M15 | `Examples/Circle`, `/Oval` | Example 6; a remark on Theorem 3 | M01 |
| M16 | `Main` | Theorems 1–5 | all, also M18, M19 |
| M17 | `Convex/Equilibrium` (+ copied `Pluripotential/`) | (1.8) for the convex domains of Theorem 4 | M02, M12, M13 |
| M18 | `Variety/Convergence`, `Variety/Existence`, `Pluripotential/Variety/` | (1.8) for all real algebraic varieties | M01, M13, M17 |
| M19 | `Variety/CompactSmooth`, `Pluripotential/TaylorPolynomial`, `Pluripotential/Variety/{Trace,Density,LocallyBounded}` | the equilibrium measure of a compact smooth `M` | M07, M08, M09, M13, M18 |

**No quoted result is assumed.** The theorem of Berman, Boucksom and Witt Nyström, (1.8): `N_k⁻¹ B_k μ → μeq`, was a hypothesis in the first version; it is proved now for all varieties (M18), and in a simpler way for the convex
domains (M17). The core of every theorem that uses it is proved for an arbitrary weak limit of the Bergman measures.

**What is proved in another way than in the paper, and why.** (a) Theorem 10: the paper uses Guillemin–Stenzel and Demailly's theory of Monge–Ampère measures of pseudospheres; we use Bernstein's
inequality on horizontal lines, one variable at a time. (b) The bound `sup_{near M} |p| ≤ C^k ∫_M |p|`: the paper quotes Sadullaev and Brudnyi; we count zeros with an algebraic relation and use
Cartan's identity. (c) The lower bound in (1.4): the paper solves `∂̄` on a resolution of the projective closure of `X`; we use explicit peak polynomials. (d) Theorem 1: the points are those of `Λ_{k+1}`,
so that the moderate growth is not needed. (e) Theorem 3 for all `q`: direct proofs instead of interpolation, because the *lower* inequality does not interpolate.

**Notation.** `H_k = polySpace M k`, `N_k = dimPoly M k`, `ν_k = e^{-kφ}μ = weightedMeasure μ φ k`, `⟨f,g⟩` in `L²(ν)`, `V_ℂ = complexification M`.
Constants `C` may change from line to line and never depend on `k`, `p`, `q` or the point, unless said.
