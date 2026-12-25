# Formalization of Berman–Ortega-Cerdà, *Sampling of real multivariate polynomials and pluripotential theory* (2018)

A Lean 4 / Mathlib formalization of

> R. J. Berman, J. Ortega-Cerdà, *Sampling of real multivariate polynomials and pluripotential theory*, Amer. J. Math. 140 (2018), no. 3, 789–820. MR3805019.

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

`M ⊆ ℝᵐ`, `H_k(M)` is the space of the restrictions to `M` of the real polynomials of total degree at most `k`, with the norm of `L²(e^{-kφ}μ)`, `N_k` its dimension and `K_k` its reproducing kernel. A sequence of finite sets `Λ_k ⊆ M` is *sampling* (*interpolating*) if the normalized kernels at the points of `Λ_k` are
a frame (a Riesz sequence) of `H_k(M)` with constants that do not depend on `k`.

| Paper | Lean (namespace `RealSampling`) |
|---|---|
| **Theorem 1**: a sampling sequence satisfies `lim inf N_k⁻¹ ∑ δ_λ ≥ μ_eq` (without the hypothesis of moderate growth) | `theorem1`; without the equilibrium measure: `IsSampling.liminfGE` |
| **Theorem 2**: `K_k(x,x) ≃ kⁿ` on a smooth compact variety, and the density condition | `theorem2_kernel`, `theorem2_density` |
| **Theorem 3**: `M` is algebraic iff it satisfies a Bernstein inequality iff it has sampling sequences | `theorem3` |
| **Theorem 4**: `K_k(x,x) ≃ min(kⁿ/√d(x), kⁿ⁺¹)` on a smooth convex domain, and the density condition | `theorem4_kernel`, `theorem4_density` |
| **Theorem 5**: an interpolating sequence satisfies `lim sup N_k⁻¹ ∑ δ_λ ≤ μ_eq` | `theorem5`; for all weighted measures with the Bernstein–Markov property: `theorem5_general` |
| Example 6: the circle and its complexification | `mem_polySpace_circle_iff`, `bijOn_complexification_circle` |
| **Proposition 7**: `v_M ≃ \|Im z\|` near `M`; the equilibrium measure is comparable to the volume | `proposition7`, `exists_equilibrium_bounds` |
| **Lemma 8** | `lemma8` |
| **Theorem 9**: Bernstein inequality in `L^q`, `1 ≤ q ≤ ∞` | `theorem9` |
| **Theorem 10** and the remark: the integral on a tube of radius `1/k` in the complexification | `theorem10`, `theorem10_sup` |
| **Theorem 11**: the converse of Theorem 9 | `theorem11` |
| **Proposition 12**, **Corollary 13**, **Propositions 14, 15, 16**: Carleson measures, separation, nets | `proposition12`, `corollary13`, `proposition14`, `proposition15`, `exists_isNet`, `proposition16`, `proposition16_sup` |
| **Theorem 17** and the claim: off-diagonal estimate of the kernel | `theorem17`, `IsKernel.integral_sub_sq_mul_sq` |
| Section 3.1, claim: `⟨x_n, y_n⟩ ∈ [0, 1]` for the dual frame | `IsL2Space.exists_dual_frame` |
| (1.7), existence of the kernels | `IsKernel.isGreatest_diag`, `exists_isPolyKernel` |
| Theorem 4: the equilibrium measure of a convex domain is comparable to `d(x)^{-1/2}dx` | `exists_equilibrium_bounds_convex` |
| (1.8): convergence of the Bergman measures to the equilibrium measure (Berman, Boucksom, Witt Nyström), on every real algebraic variety | `bermanBoucksomWittNystrom`; for the convex domains, with a simpler proof: `IsSmoothConvexDomain.bermanBoucksomWittNystrom` |
| The equilibrium measure is unique, and it exists for every compact smooth variety (Theorems 2 and 5) and for the convex domains (Theorem 4) | `IsEquilibriumMeasure.unique`, `existsUnique_isEquilibriumMeasure`, `IsSmoothConvexDomain.exists_isEquilibriumMeasure`; for other weighted measures with the Bernstein–Markov property, if the extremal functions are locally bounded on `X` and `X` has a regular chart of dimension `n`: `exists_isEquilibriumMeasure` |
| Theorems 2 and 5 with the equilibrium measure in the conclusion: there is exactly one, and the density conditions hold for it | `theorem2_exists`, `theorem5_exists` |
| Section 3.4: zeros of orthogonal polynomials and the sampling equality | `IsOrthogonalSeq.card_roots`, `IsOrthogonalSeq.integral_sq_eq`, `IsOrthogonalSeq.tendsto_sub` |
| "Algebraic" in Theorem 3 cannot mean "zero set": an oval of `y² = x³ - x` | `isCompact_oval`, `isSmoothSubmanifold_oval`, `hasAlgebraicDimLE_oval`, `not_isAlgebraicSet_oval` |

The definitions are in [`RealSampling/Defs.lean`](RealSampling/Defs.lean) and [`RealSampling/Equilibrium.lean`](RealSampling/Equilibrium.lean) (extremal function, Monge–Ampère measure, equilibrium measure).

## The theorem of Berman, Boucksom and Witt Nyström

The paper uses one deep result of the literature, its formula (1.8):

> R. Berman, S. Boucksom, D. Witt Nyström, *Fekete points and convergence towards equilibrium measures on complex manifolds*, Acta Math. 207 (2011), 1–27: under the Bernstein–Markov property, `N_k⁻¹ K_k(x,x) e^{-kφ} μ` converges weakly to the normalized equilibrium measure.

In the first version it was an explicit hypothesis. **It is now proved** (`bermanBoucksomWittNystrom`) in the generality in which the paper uses it: `M` any subset of `ℝᵐ` whose Zariski closure has dimension at most `n`, `φ` continuous, `μ` finite, non-degenerate, with compact support and with the Bernstein–Markov property. The complexification `X` of `M` may be singular or reducible, and the extremal function need not be continuous. So no theorem of this repository has a hypothesis from the literature.

The proof is not the one of the Acta paper, which works on compact complex manifolds with the Bedford–Taylor theory, the energy functional and its differentiability; for singular `X` one would also need a resolution of singularities. Here only Monge–Ampère measures of smooth functions appear. In short ([`blueprint/M18_Varieties.md`](blueprint/M18_Varieties.md)):

- `X` is a branched covering of `ℂⁿ` with `d` sheets (Noether normalization with control of the degrees, primitive element). The analysis is done on the unramified part `X°`.
- Gram determinants for `(μ, φ)` are compared with those of smooth plurisubharmonic weights on `ℂᵐ`, whose Bergman functions are estimated directly. The auxiliary measure is Lebesgue measure lifted to `X°` plus `e^{-εk}μ`.
- No mass is lost at the singular points, at the branch points or at infinity: a pointwise estimate for the polynomials divisible by a high power of the discriminant, and a dimension count.
- The extremal function is approximated by increasing sequences of smooth functions; the only property that is needed follows from the monotonicity of the Gram determinants, without quasicontinuity.

For the convex domains of Theorem 4 there is an independent simpler proof ([`blueprint/M17_ConvexEquilibrium.md`](blueprint/M17_ConvexEquilibrium.md)).
The general files are in `Pluripotential/`; those for `ℂⁿ` come from the formalization of MR4348905.

**The equilibrium measure.** It is defined by its characterization on the regular points of the complexification: the Monge–Ampère measure of the regularized extremal function, for every decreasing sequence of smooth plurisubharmonic functions. This determines it (`IsEquilibriumMeasure.unique`). Its existence, the theorem of Bedford and Taylor, is proved for every compact smooth `M`, not empty, of Theorems 2 and 5 (`existsUnique_isEquilibriumMeasure`, [`blueprint/M19_CompactSmooth.md`](blueprint/M19_CompactSmooth.md); `X` can be singular, also at points of `M`), and for the convex domains of Theorem 4. In the general setting of Theorem 1 it is proved only if the functions of the envelope are locally bounded on `X` and `X` has a regular chart of dimension `n` (`exists_isEquilibriumMeasure`); both conditions are necessary. So `theorem1` and `theorem5_general` are about any measure with the defining property.

The other results that the paper quotes are proved too: the estimates of Sadullaev, Brudnyi, Demailly, Guillemin–Stenzel and Nevai are replaced by direct proofs, and Hörmander's theorem in `ℂᵐ` is proved.

## What the formalization found

The main theorems are correct with small precisions. [`NOTEBOOK.md`](NOTEBOOK.md) lists the errors and gaps, all of them repaired; the main ones:

- **Theorem 3** (1): "algebraic" must mean "contained in an algebraic set of the same dimension". With "zero set of polynomials" the theorem is false (`not_isAlgebraicSet_oval`).
- **Theorem 1** (2): the proof uses the moderate growth at the points of `Λ_k`, which can be outside the support of `μ`, where it is not assumed. A change in the proof repairs it, and then the hypothesis is not needed.
- **Theorem 5** (3) is stated for all varieties, but its proof is for smooth compact ones; another proof gives it in general.
- **Theorem 9 and Proposition 16** (4, 11): the interpolation between `q = 1` and `q = ∞` is not justified; the proof for `q = 1` works for all `q`.
- **Section 3.4** (7): the zeros of the orthogonal polynomials are in the convex hull of the support of the measure, not in the support.

A corrected version of the paper is [`fixed/sampling_real_fixed.pdf`](fixed/sampling_real_fixed.pdf).

## Status

**No `sorry`, and no hypothesis from the literature.** (`theorem1` and `theorem5_general` speak of a given equilibrium measure; in that generality its existence is not proved, see above.) The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 48 theorems are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`RealSamplingChallenge.lean`](RealSamplingChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library (26425 lines, 69 files, and `Pluripotential/`, 17140 lines, 36 files) builds without warnings with the Mathlib standard linter set; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

The files of `RealSampling/Extremal/Hormander/` (Hörmander's theorem in `ℂᵐ`) are adapted from the formalization of MR3459956. The files of `Pluripotential/` for `ℂⁿ` are copied from that of MR4348905, with small changes ([`Pluripotential/SOURCE.md`](Pluripotential/SOURCE.md)); `Pluripotential/Variety/` and the files that it needs are new.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (Hilbert–Serre theorem, Krull dimension of polynomial rings, Poincaré inequality, complexification of real analytic maps, Levi forms), and the library `AnalysisToolkit` `v0.3.0` (private repository `joaquimortega/AnalysisToolkit`, which fixes the versions of the other two).

```sh
lake exe cache get
lake build RealSampling
```

## Repository

| Path | Content |
|---|---|
| `RealSampling/` | the formalization: `Defs.lean`, `Equilibrium.lean`, `Main.lean`; `Hilbert/` (frames, Riesz sequences, transport), `Algebra/`, `OneVariable/`, `Geometry/`, `Tube/`, `Estimates/`, `Convex/`, `Extremal/`, `Variety/`, `Examples/` |
| `Pluripotential/` | the convergence of Bergman measures in `ℂⁿ` and on affine varieties (`Variety/`); it does not import the paper |
| `RealSamplingChallenge.lean`, `RealSamplingSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews: statements and proof documents before the implementation (rv1–rv5), the final text of Theorem 4 (rv6), and for the theorem on varieties the proof document, the statements and the final text (`bbwnB_*`), and the same for the equilibrium measure of a compact smooth variety (`bbwnD_*`) |
| `NOTEBOOK.md` | errors, gaps, choices and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6 (`Convex/Equilibrium.lean` and most of `Variety/`: Claude Opus 5.6). License: Apache-2.0.
