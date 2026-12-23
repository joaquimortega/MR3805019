# rv1: `Defs`, `Equilibrium`, `Main` and the statements of `comparator/challenge.json`

Checked against the PDF (pp. 789–820). Lean checks: `scratch/rv1_a.lean` (elaborated types, coercions, Haar measure on `Cn n`), `scratch/rv1_b.lean` (an instance of `IsEquilibriumMeasure`, no `sorry`).
"By hand" means a paper argument of the referee, not a Lean proof.

## Verdicts
| File | Verdict |
|---|---|
| `Defs.lean` | correct; docstring changes only |
| `Equilibrium.lean` | definitions correct; `BermanBoucksomWittNystrom` must get its hypotheses (finding 1) |
| `Main.lean` | `theorem1`, `theorem5_general`: `n` is not tied to `M` (finding 1). The others are correct |
| the other statements of `challenge.json` | no false statement found; minor remarks |

No blocker: no false theorem and no inconsistent set of hypotheses was found. One major finding.

## Findings

**1. MAJOR. `BermanBoucksomWittNystrom`, `theorem1`, `theorem5_general`: the dimension `n` is free, and for a wrong `n` the hypothesis is not an instance of the theorem; it is false.**
`theorem1` and `theorem5_general` assume only `IsAlgebraicSet M`; `n` occurs only in `hBBW` and `hν`. If the complexification has components of different dimensions, a lower-dimensional one can carry an `IsEquilibriumMeasure`.
Example (by hand): `M = {x = 0} ∪ {(1,0)} ⊂ ℝ²`, `φ = 0`, `μ` = length on `{0}×[-1,1]` plus `δ_(1,0)`, `n = 0`. The only 0-dimensional regular chart of `X` is the isolated point, the density of `IsMongeAmpere` is `1` for `n = 0`, and the envelope is locally bounded.
So `ν = δ_(1,0)` satisfies `IsEquilibriumMeasure 0 M μ.support 0 ν`. But `N_k = k + 2`, and `N_k⁻¹B_kμ` converges to the arcsine measure of the segment: `BermanBoucksomWittNystrom 0 M μ 0 K` is false. The same happens for a plane and a line in `ℝ³` with `n = 1`.
The theorems remain true (the hypothesis is false there), but the docstring "for the weighted measure on the `n`-dimensional variety" is not what the `Prop` says. The `Prop` also does not mention that `(μ, φ)` is a weighted measure or that `K` is its kernel, so it is not a true sentence for all arguments.
*Fix*, both parts:
```lean
def BermanBoucksomWittNystrom (n : ℕ) (M : Set (Rn m)) (μ : Measure M) (φ : M → ℝ)
    (K : ℕ → M → M → ℝ) : Prop :=
  HasAlgebraicDimLE n M → IsWeightedMeasure M μ φ → IsPolyKernel M μ φ K → BernsteinMarkov μ φ K →
    ∀ ν, IsEquilibriumMeasure n M μ.support φ ν → BergmanConvergence M μ φ K ((ν univ)⁻¹ • ν)
```
and add `(ha : HasAlgebraicDimLE n M)` to `theorem1` and `theorem5_general`. This is the paper's "`n`-dimensional variety". `≤` is enough: if the dimension is `< n` there is no `n`-dimensional chart, `singular` gives `ν = 0`, against `ne_zero`.
Theorem 4 then needs `HasAlgebraicDimLE n (univ : Set (Rn n))` (from `hasAlgebraicDimLE_iff`) and `IsSmoothConvexDomain.isWeightedMeasure`; Theorems 2 and 5 have everything. Update M16 in `M15_Examples.md`.

**2. minor. `BermanBoucksomWittNystrom`, docstring: the published theorem is for a line bundle on a compact complex *manifold*; here `X̄` may be singular and reducible.**
Reducible `X` occurs already in Theorem 2 (two disjoint circles). The paper quotes [2] in the same generality (p. 795, p. 813), so this is faithful, but the reader should be told. The extension looks right (by hand, a sketch and not a full proof):
(a) singular: pull back to a resolution; `H_k(X)` has codimension `o(kⁿ)` in the sections there, so the Bergman measures differ by `o(kⁿ)` in mass;
(b) reducible: `H_k(X) ⊂ ⊕H_k(X_i)` with codimension `O(k^{n-1})`; the envelope on `X_i` does not see the other components (add `ε log|f|²`, `f` zero on the others), and the masses are `deg X_i`; components of dimension `< n` contribute `O(k^{n-1})` to the trace.
The least clear step is that the Bernstein–Markov property passes to each component when the pieces of `supp μ` meet other components.
*Fix*: one sentence in the docstring and a NOTEBOOK entry.

**3. minor. "Algebraic" as `HasAlgebraicDimLE`: right reading, but the link with the printed words is missing.**
The reading is the one that makes Theorem 3 true: the proofs of Theorems 11 and 3 give only `dim H_k = O(kⁿ)`, and the oval shows that "Bernstein ⟹ zero set" is false. For Theorems 2 and 5, "`n`-dimensional, nonsingular" contains `HasAlgebraicDimLE n M`, so the Lean statements are more general than the paper.
For Theorem 3 the printed implication "`M` is the zero set of polynomials ⟹ Bernstein" needs `IsAlgebraicSet M → IsSmoothSubmanifold n M → HasAlgebraicDimLE n M`. This is true (Zariski-dense regular real points and invariance of dimension) but it is not stated.
*Fix*: add the lemma if it is cheap; otherwise say in the docstring of `theorem3` and in NOTEBOOK that it is a known fact that is not proved here.

**4. minor. Proposition 7 is only partly in `challenge.json`.** `proposition7` is (2.3) and the local boundedness near `M`. Not stated: "`M` is non-pluripolar" as `locallyBounded` on all of `X`, "regular" (M13 has a NOTEBOOK line), and (2.4) for the equilibrium measure itself (`IsVolumeForm.exists_limit_bounds` is for a weak limit).
*Fix*: add the corollary "`hBBW` and `hν` imply (2.4) for `(ν univ)⁻¹ • ν`"; it is one line from `exists_limit_bounds`, and it is needed in `theorem2_density` anyway. The same for Theorem 4 and `d^{-1/2}`. Describe the rest in NOTEBOOK.

**5. minor. `theorem10`, `theorem10_sup`, `lemma8` are for real polynomials.** The paper is ambiguous (`H_k(X)` is complex on p. 797). The complex case follows from `p = p₁ + ip₂`. *Fix*: say so in the docstring, or state them for `MvPolynomial (Fin m) ℂ`.

**6. minor. `IsEquilibriumMeasure`: say why it determines `ν`.** Suggested docstring: "`ν` is unique: near each point a psh function is the decreasing limit of its convolutions, so `isMongeAmpere` with small `Ω'` fixes `ν` on the regular part, and `singular` fixes the rest. Existence is the theorem of Bedford and Taylor; it is not proved here."
Without this a reader may fear that `IsMongeAmpere` is vacuous (it is, for a `u` that is no decreasing limit; here `locallyBounded` excludes that).

## What was checked and is correct

**Equilibrium measure.**
- *Weights.* `u = k⁻¹log|p|²` has growth `log(1+‖z‖²)` and `u ≤ φ` on `K` means `|p|²e^{-kφ} ≤ 1`. This is the normalization of the paper; it is that of [2] with `φ = 2φ_[2]`.
- *`IsLelong`.* Upper semicontinuity and the submean inequality on all affine circles is plurisubharmonicity; `u` is bounded below, so the integral is never junk. Truncation `max u b` does not change the envelope, because `φ` is bounded on the compact `K`.
- *`extremal`, `extremalReg`.* `sSup` of an unbounded set is `0` only outside `X`; on `X`, `locallyBounded` excludes it, and `𝓝[X] z` sees only `X`. If `K = ∅`, `locallyBounded` fails; if the family is empty, `v = 0`, and for `n ≥ 1` `ν = 0`, excluded by `ne_zero`. `M = ∅`: `ne_zero` fails.
- *`complexHessian`.* `¼(∂_{x_i} - i∂_{y_i})(∂_{x_j} + i∂_{y_j})u` agrees with the code; `PosSemidef` is the Levi condition (transposition does not matter). The volume of `Cn n` is a Haar measure (Lean), with mass `1` for `n = 0` (Lean).
- *`mongeAmpereDensity`.* `log(1+|z|²)` has mass `1`. The factor is the same in all charts and components, as is needed when `X` is reducible.
- *`IsMongeAmpere`.* Bedford–Taylor: for locally bounded psh `u`, all decreasing smooth psh sequences give the same limit; `Ω' ⊂ Ω` makes such sequences exist. The integrals are of continuous functions with compact support.
- *`IsRegularChart`.* `X ∩ U` is an `n`-dimensional complex submanifold exactly at the regular points of dimension `n`; the topology of `X` is that of the chart, so the regularization agrees.
- *Instances.* The point, `n = m = 0`: proved in Lean (`scratch/rv1_b.lean`). The circle: `v = 2|log|τ||`, mass `2`, arc length, `N_k = 2k+1` (by hand). The segment: density equal to the arcsine density, mass `1` (numerical). Convex bodies in `M = ℝⁿ`: `idealOf univ = 0`, `X = ℂⁿ`, the chart `F = id` (by hand).

**`Defs`.** `IsKernel`, `IsPolyKernel`: unique under `IsWeightedMeasure`; `K_k(a,a) > 0` at every `a ∈ M` because `1 ∈ H_k`, so no division by zero in `IsSampling`, `IsInterpolating`. Hausdorff measure instead of Riemannian volume: a constant factor. `n = 0`: finite sets, counting measure; all the statements hold. `M = ∅`: `ringKrullDim = ⊥`; all hold or are vacuous. `ModerateGrowth` and `BernsteinMarkov` at `k = 0` are harmless.
`IsNonsingularVariety.rank_eq` is needed and right: `y³ = x³(1+x²)` is a smooth submanifold and is singular at `0`. `IsSmoothConvexDomain`: `{ρ = 0} = ∂Ω`, since `dρ ≠ 0` there. `BernsteinInequality`: constants give `0 ≤ 0`; `q = ∞` is the essential supremum.

**Theorem 1 without moderate growth: correct.** Proof of M04 checked: points of `Λ_{k+1}`, vectors `K_k(a,·)/√K_{k+1}(a,a)`, `φ` bounded on `supp μ`, `(y_i-x_i)K_k(y,x) ∈ H_{k+1}`, `N_{k+1}/N_k → 1`. The gap of the paper is real: (2.2) is assumed on `supp μ`, but the points of `Λ_k` are only in `M`. `theorem5_general` (M05) is also correct, for noncompact `M` and bounded test functions.

**Theorem 2–5.** Densities: `vol n M (∂Ω) = 0` implies `ν(∂Ω) = 0` by (2.4); no measurability of `Ω` is needed. Theorem 4: `ν` has no mass on `∂Ω`, and `domainMeasure Ω (∂A) = 0` ignores only that set. `LiminfGE` with unbounded test functions is true (monotone limits); `LimsupLE` rightly has bounded ones.

**Other statements.** Theorem 9, 11; Prop. 12, 14, 15, 16 (`ε₀` independent of `q`, and in the `L^∞` version of the net constant), Cor. 13; `exists_isNet`; Theorem 10 with `C^q`; Theorem 17 for `n = 0` (increments are eventually `0`); the claims on pp. 812 and 814; (1.7); Section 3.4 with `q_{k+1}` and the convex hull; circle; oval: all true as written.

## For NOTEBOOK
- p. 803, Lemma 8: `U_k = {|y| ≤ 1/k}` can be unbounded for compact nonsingular `M`. Example: `w²(1+z⁴) = 1 - z²`: `M ⊂ {|z| ≤ 1}`, `X` nonsingular, but `w ~ ±i/z → 0` for real `z → ±∞`. Then `Vol U_k` and the integrals need not be finite. Fix: `d(z,M) < 1/k`, as in Theorem 9 (`complexTube`).
- p. 794, Theorem 5: "equipped with the Lebesgue measure" needs `M` compact (finite measure); the proof also needs it nonsingular (Prop. 15). `theorem5_general` removes both.
- p. 815: moderate growth is used at points of `Λ_k` that may be outside `supp μ`; not needed.
- p. 793, Theorem 3: meaning of "algebraic" (finding 3).
- p. 795 and p. 813: (1.8) is quoted from [2] for singular or reducible `X` (finding 2).
