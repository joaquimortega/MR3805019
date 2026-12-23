# rv4: M09–M13 (`Estimates/*`, `Convex/*`, `Extremal/*`)
Read: the PDF (pp. 789–819), Defs, Equilibrium, the blueprints M06–M13, all the Lean files of the scope, the statements of `Tube/*`, `Geometry/*`, `OneVariable/Jackson`, `Hilbert/*` (black boxes), and the Hörmander files of MR3459956.
Checks: `scratch/rv4_names.lean` (compiled with `lbuild --file`; the single error is the wrong name of finding 1), numerical tests listed at the end. Nothing was proved in Lean.

## Verdicts
| Module | Lean statements | Written proof |
|---|---|---|
| M09 | true as written, keep | correct except measurability (1, major) and one interface (2, major) |
| M10 | true as written; the Poincaré lemma is redundant (5b) | correct; two small gaps (5, 6) |
| M11 | true as written, keep | correct; depends on (2) |
| M12 | true as written, keep | correct except the constant of Bernstein's inequality (3, major) |
| M13 | true as written, keep | correct; the reference for one Levi form is wrong (4, major); small gaps (7–11) |

No blocker. No statement of the scope has to change; one public lemma must be added in M07 (finding 1) and one in M09 (finding 2).

## Major
**1. `theorem9` (M09): measurability of `∇ₜp` is needed.** The blueprint says "measurability of the gradient is not needed for the upper bound". In the pinned Mathlib `eLpNorm f p μ = ∞` when `f` is not `AEStronglyMeasurable` (`LpSeminorm/Defs.lean`, l. 101), so the left side of `BernsteinInequality` is `∞` until measurability is proved. This concerns `q<∞` and `q=∞`.
Also `eLpNorm_eq_lintegral_rpow_enorm` does not exist; the name is `eLpNorm_eq_lintegral_rpow_eNorm_toReal`, with the hypothesis `AEStronglyMeasurable f μ`.
*Fix*: add to `Geometry/Charts.lean`
`theorem continuous_tangentialGradient (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) (p : MvPolynomial (Fin m) ℝ) : Continuous (tangentialGradient M p)`.
Proof: near `a∈M` take the chart `g`, `u=P(x-a)` (continuous in `x`), `A=Dg(u)`, injective. The tangent space at `g(u)` is the range of `A` (already proved in M07), and the projection on it is `A(AᵀA)⁻¹Aᵀ`, continuous in `u`.
The statement of `theorem9` is true and does not change. In `theorem11` the measurability follows from the hypothesis when the right side is finite.

**2. `abs_sub_le_sup` (M09, used in M11): it cannot be private.** The blueprint says "export this as a private lemma; it is also used in M11" (`proposition16_sup`). A private lemma is not visible in `Nets.lean`, and it is not in the Lean files. *Fix*: declare in `Estimates/Bernstein.lean`, public:
`theorem exists_abs_sub_le_sup (hM) (hs) (ha) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k, ∀ B : ℝ, (∀ x, |f x| ≤ B) → ∀ x x', dist x x' ≤ 1 / (2 * k) → |f x - f x'| ≤ C * B * (k * dist x x')`.
The proof of the blueprint gives this with `y=x`: for `z∈B(x,1/(2k))` both distances to `z` are `≤1/k`; the `q`-th root of `vol(M)/vol(B)` tends to `1` for fixed `k`.

**3. `exists_sq_eval_le_interval` (M12), case `sinθ₀<1/(4k)`: the toolkit does not have `|T'|≤k max|T|`.** `norm_eval_derivative_le_of_forall_circle` is for algebraic polynomials on the circle; for a trigonometric polynomial of degree `k` it gives `3k` (the header of `CirclePolynomials/Bernstein.lean` says so). With `3k` the half-maximum interval is `|θ-θ₁|≤1/(6k)`, where only `|sinθ|≥(2/π)/(6k)=1/(3πk)` can be reached, which is less than `1/(4k)`. The step fails as written.
*Fix*: put the threshold at `1/(10k)` (`1/(3πk)>1/(10k)`).
 * `sinθ₀≥1/(10k)`: `sinθ₀p²≤11CkA`, `p²≤110Ck²A`.
 * `sinθ₀<1/(10k)`: `max p²≤4·110Ck²A=440Ck²A` and `sinθ₀p²≤44CkA`.
The rest of the case is right: a point at distance `≥1/(6k)` from `πℤ` exists because the interval has half length `≤1/6<π/4`.

**4. Siciak, step 2 (M13): `LogNorm.lean` does not give the Levi form of `log(|z-z₀|²+κ)`.** `LogNorm.lean` and `Levi.levi_half_log_nonneg` treat `log|F|` and `½log(|F|²+δ²)` for one scalar holomorphic `F`. For `m≥2` the weight is the logarithm of a sum of `m` squares. I found no such lemma in the vendored project, Tau Ceti or the toolkit.
Replacing it by `Σᵢlog(|zᵢ-z₀ᵢ|²+κ)` does not work: that weight is not bounded below on the support of `∂̄χ` uniformly in `κ`.
*Fix*: new lemma `0 ≤ levi (fun z ↦ log (‖z - a‖ ^ 2 + κ)) z v`, `κ>0`. With `r²=‖z-a‖²` the Levi form is `‖v‖²/(r²+κ)-|⟨z-a,v⟩|²/(r²+κ)²≥κ‖v‖²/(r²+κ)²`.
Use `TauCeti.leviForm_scalar_comp_apply` with `φ=log(·+κ)` and `levi_norm_sub_sq`; or take the pullback to the line. `LogNorm.lean` is then not needed at all.

## Minor
**5. `theorem11` (M10): `exists_lintegral_chart_le` needs a measurable `F : ℝᵐ → ℝ≥0∞`.** `|∇ₜp|^q` lives on `M`. *Fix*: `F(y)=1_{g(cube)}(y)·‖D(p∘g)(P(y-a))‖^q` (`measurable_fderiv`, `g(cube)` compact); `F∘g=‖D(p∘g)‖^q` on the cube and `F≤2^q|∇ₜp|^q` on `M`, by `norm_fderiv_le`, inside `lintegral_mono`.
**5b. Simplification: the Poincaré inequality is in Tau Ceti.** `TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex` (`Analysis/Sobolev/Poincare/Wirtinger/Basic.lean`): `Ω` convex and bounded, `u∈C¹(Ω)`, `S⊆Ω` with `μ(S)≠0`, `1≤p`, in `∫⁻` form, constant `(μ(B(0,1))·(diam Ω)^{n+1}/μ(S))^p`.
For the cube of half side `s` and `S=Ω` the constant is `(2ω_n n^{(n+1)/2}s)^p`, that is `(C_n s)^p`: all that `theorem11` needs. *Fix*: delete `integral_sub_average_rpow_le` (it is true, but redundant) or derive it with this constant; the change of variables and Fubini argument of the blueprint disappears, and one stays in `lintegral`.
**6. `theorem11`, `q=∞`.** The hypothesis bounds the *essential* sup of `|∇ₜp|`; the proof uses `sup|DF|` everywhere. Add: the bound holds a.e. in the cube by the measure comparison, and everywhere by continuity of `D(p∘g)`.
**7. Siciak, step 3: `B(x,t)` must not meet `B(z₀,2s)`,** otherwise `v` is not holomorphic there. *Fix*: require also `t≤d(z₀,M)/2`; since `2s<d(z₀,M)/2`, the balls are disjoint.
**8. Siciak, step 1: "Levi form `≥0`" from the submean property is not in the vendored files** (`le_circle_integral` is the converse). Add a lemma: for `u∈C²`, `r⁻²(avg_θu(z+re^{iθ}v)-u(z))→levi u z v` (Taylor of order 2). Use the circled cut-offs `Levi.exists_isCutoff` as mollifier: circled is enough for `u_τ≥u`, and I found only `ContDiffBump.neg` (symmetry under `x↦-x`) for Mathlib's bumps.
The inequality for `|v(z₀)|²` is `Levi.weighted_submean` with `p=2`, `φ=0`, `M=0` and kernel (circled cut-off)`·(|w|²+κ)^{-m}`.
**9. `M=∅` in Siciak.** The remark is under `m=0`, but the case occurs for every `m`; treat it first (the hypothesis with `p=1`, `B=0` gives `1≤0`), since `d(z₀,M)` is used later.
**10. `exists_subharmonic_le_mul_im`: the maximum principle must be written by hand.** `TauCeti.SubharmonicOn` requires continuity, and `v` is only u.s.c. Proof: `w=v-Bω-β` on the half disc `U`; `limsup w≤-β` at every boundary point. If `sup_U w>0` it is attained on a compact subset of `U` (`UpperSemicontinuousOn.exists_isMaxOn`); take a maximum point with maximal `Im`; the submean property on a small circle about it gives a contradiction, because `w` is smaller than the maximum on the open upper half of the circle. The corner points are correct as written.
**11. Prop. 7: two facts to state.** (a) `P_ℂ(G(w)-a)=w` on the polydisc (identity theorem from `IsGraphChart.proj`). It is used for `|w|≤|z-a|` in the covering, for `|y|≤|Im z|`, and in M08 (`theorem10`); it is not a field of `IsComplexChart`. Put it as a lemma in `Charts.lean`.
(b) `u_τ→u` pointwise: `u≤u_τ` and `limsup u_τ≤u` by upper semicontinuity. Use dominated convergence (all is bounded on compacts) and not monotone convergence: the monotonicity in `τ` is not proved.
**12. Vendoring list (M13).** The import closure of `Hormander.lean` is `Defs` (only `Cn`, `levi`, `IsTest`), `WeaklyHolomorphic`, `Levi`, `BasicEstimate`, `Hormander/{Weighted,Mollify,Estimate,Duality}`, `Hormander`; `LogNorm` is not in it. The eight Tau Ceti modules that they import exist in the store of this project, and the toolchain and pins of the two projects agree.
**13. Separated sets (M11).** Mathlib has `Metric.IsSeparated` (strict `ε < edist`), `Metric.IsCover.of_maximal_isSeparated` (cover with `≤ε`) and `Metric.maximalSeparatedSet`. So `d(x,a)≤ε/(2k)<ε/k` in `exists_isNet`, and `d(a,a')≤ε/k` in Prop. 14: both proofs still work.
**14. Library names, M12.** `TauCeti.integral_eq_integral_toSphere_integral_Ioi` (polar coordinates), `LinearIsometryEquiv.map_toSphere` (invariance; model: `measurePreserving_sphereMap` in MR2418285 and MR2726443), `Measure.toSphere.instIsOpenPosMeasure` (non-degeneracy on the sphere), `integral_subtype_comap`, `MeasurableEquiv.Set.univ`: all exist.
`exists_colouring` exists in MR2956935 (relations on `Fin n`, "at most `N` neighbours, itself included"). For Poincaré see 5b.
**15. README, dependencies.** M12 uses also M01 (`Ball.lean` imports `HilbertFunction`), M11 uses M02 (`exists_dual_basis`), M13 uses M07.

## What was re-derived and is right
* **Peak functions.** Degree `2⌊k/2⌋`, `k=1` separate, `4N>n`; constants independent of `x`, `k`; `n=0` included; no use of algebraicity.
* **Majorant arguments** (Theorem 9 `q<∞`, (1.4), Props. 12, 14, 15, 16): the distances to the auxiliary point are `≤1/k` in every use; `C` does not depend on `q`; `ε₀=1/(4C_M(C+1))` works for all `q≥1` at once because `2C_Mε≤1`.
* **(2.4), `exists_dimPoly_bounds`**: `M≠∅` is needed only for the lower bound, and it is a hypothesis; in `exists_limit_bounds` it follows from the probability measure.
* **M10**: constant `2ⁿ(2√n s)^q`; `N=⌈Ak⌉`, `N_k≤L(A+1)ⁿkⁿ`; `n=0` and `M=∅` are fine.
* **M12 interval, lower bound**: `∫≤C(sinθ₀/k+1/k²)`, end points included.
* **M12 ball**: cube for `|x|≤1/2`; `[1/4,1]` times sphere for `|x|>1/2`; `n=1` included. **Cube**: `k<n` separate.
* **M12 domain**: interior ball with `r≤c/A` (convexity is not used); `min(r,d)≤r-|x-a|` in both cases; the supporting hyperplane at the nearest point is tangent; `n=0` is true in `exists_interior_ball` (`infDist x ∅=0`), and `1≤n` is necessary in (1.5) (for `n=0` the right side is `0`).
* **M13**: `b=|Im arccos|`, growth constant `log 2`, `b≥arsinh|Im ζ|`; junk values `log 0` are harmless (`u_N=0≤b`). Siciak: the order of the choices `δ,η → τ,t,s → C₄ → R' → ε=R'⁻² → k → κ_k` is not circular, since `C₄` does not depend on `R'`. Hörmander's hypotheses hold: weight smooth, Levi form `≥ε|v|²` uniformly on `ℂᵐ` (with finding 4), `∂̄χ` closed with compact support, and `C₁` independent of `k` and `κ`.
* **Prop. 7**: `|x_j+ζ(θρ/2)y_j/|y|_∞|≤(3/4)θρ` for `|ζ|≤1`; the point is at `|ζ|=2|y|_∞/(θρ)≤1/2`.

## Candidates for NOTEBOOK.md
* p. 803, Theorem 9: "the others follow by interpolation". The operator `p↦∇ₜp` is defined only on the subspace `H_k`, so interpolation between `q=1` and `q=∞` is not immediate, as for Prop. 16. The majorant gives all `q` directly.
* p. 817, lower bound for the cube: `B_Q≃ΠB_I(x_i)` is the kernel of the tensor product (degree `≤k` in each variable), which is larger than the space of total degree `≤k`. One must take degree `⌊k/n⌋` in each variable, and `k<n` separately.
* p. 818, upper bound for the ball: the estimate of `B_J` is stated only for `x>1/2`; the points near the centre need another argument (a cube inside the ball), because the kernel with weight `ρdρ` is large at `ρ=0`.
* p. 808, Prop. 12: the test function controls the balls of radius `δ/k`; the passage to radius `1/k` needs a covering.
* p. 807 and p. 811: `N_k=O(kⁿ)` gives "contained in an algebraic set of dimension `n`".

## Numerical tests
Interval, `k≤200`: `K(t,t)(√(1-t²)/k+1/k²)∈[0.32,2.47]`. Peak polynomials, `k≤100`: ratio to `√(1-t²)/k+1/k²` at most `4.2`. Disc, `k≤60`: `K/min(k²/√d,k³)∈[0.055,1.6]`. Poincaré in the square, `q=1,1.5,3`: worst ratio `0.045`. `b=|Im arccos|`, `|Im ζ|≤sinh b`, `b-½log(1+|ζ|²)≤log 2`: confirmed. Levi form of `log(|z|²+κ)`, `m=1,2,3`: formula confirmed. `(2/π)arg((1+z)/(1-z))≤(16/3π)Im z` for `|z|≤1/2`: confirmed.
