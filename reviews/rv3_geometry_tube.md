# rv3: one variable, geometry, tube (M06, M07, M08)

Scope: `OneVariable/{Doubling,Tube,Jackson}`, `Geometry/{Analyticity,Charts,Volume}`, `Tube/*` and the blueprints M06, M07, M08.
Method: every estimate re-derived by hand, with the constants and the order of the quantifiers; PDF pp. 802–807 read; library names checked with `#check` (`scratch/rv3_a.lean`) or `grep`; numerical and symbolic checks
(horizontal lines for `q=1, 3/2, 3`; interval to disc for `N≤16`; `arcsin` on the strip; Jackson kernels `N≤3`, `k<60`; the recursion of finding 5 for `l≤3`). A check of a finite sample is only a sanity test; the proofs are what I verified.

## Verdicts
| Module | Lean statements | Blueprint |
|---|---|---|
| M06 | all true | correct; the library shortcut for Cartan's identity does not apply (F1); the tube proof can be shortened (F4) |
| M07 | all true | analyticity proof correct, in one and several variables; one auxiliary claim on tangent cones is false as written (F2) |
| M08 | all true | correct; details to repair (F8–F11) |

**No blocker. No Lean statement has to change.** Two majors (F1, F2), both in the written proofs.

## Majors
**F1. `norm_le_of_card_zeros_le` (M06): Mathlib's Cartan formula cannot be used.** The blueprint says that `ValueDistribution.characteristic…` "is exactly this average". All those theorems (`characteristic_top_eq_circleAverage_add_circleAverage`,
`circleAverage_circleAverage_eq_proximity_top`, `circleIntegrable_circleAverage_log_norm_sub`) need `Meromorphic f` on the whole of `ℂ`; here `f` is analytic only near `closedBall 0 R`, also in the application. "Subharmonicity of `log⁺`" is not in Mathlib in the needed form either.
*Fix*: a proof with no integrability question. Put `g=f/(2m)`, `K=log(1+sup_{|z|≤R}|g|)≥0`, `L(z,c)=log|g(z)-c|≤K` for `|c|=1`.
 (a) For fixed `z`: `avg_{|c|=1}L=log⁺|g(z)|` (`circleAverage_log_norm_sub_const_eq_posLog`, with `norm_sub_rev`).
 (b) For `|c|=1`, `2mc∉S`: `AnalyticOnNhd.circleAverage_log_norm` gives `avg_{|z|=R}L≤log|g(0)-c|+p log(R/r)`. All zeros have `|u|>r`; the zeros with `|u|=R` contribute `log 1=0`; `g(0)≠c` because `|g(0)|≤1/2`.
 (c) `K-L≥0` is jointly measurable (extend `f` by `0` off the closed ball), so Tonelli (`lintegral_lintegral_swap`) and `log⁺|g(0)|=0` give `avg_{|z|=R}log⁺|g|≤p log(R/r)`. The set `S` only removes finitely many angles.
 (d) Pointwise, without Fubini: if `|g(w)|≤1` nothing to do. Otherwise Poisson–Jensen is in Mathlib, `MeromorphicOn.log_norm_meromorphicTrailingCoeffAt` (`JensenFormula.lean`): the divisor is `≥0` and `log|canonicalFactor|≥0`, so `log|g(w)|≤avg(P_w log|g|)≤avg(P_w log⁺|g|)≤3 avg log⁺|g|`.
 The bound `P_w≤(R+|w|)/(R-|w|)≤3` is `re_herglotzRieszKernel_le` with `poissonKernel_eq_re_herglotzRieszKernel`. The constant `2m(R/r)^{3p}` of the statement is right.

**F2. M07, "Tangential gradient": "`tangentConeAt ℝ M (g u)` = range of `Dg(u)` for `|u|_∞<ρ`" is false for a general `IsGraphChart`.** `exists_eq` controls only the points of `M` at distance `≤ρ` from `a`, and `|g(u)-a|` can be larger than `ρ`.
Counterexample: `n=1`, `m=2`, `a=0`, `P(x,y)=x`, `g(u)=(u,u)`, `M=g([-ρ,ρ])∪{(0.9ρ,y):|y-0.9ρ|≤0.05ρ}`. All the fields hold (the segment is at distance `>ρ` from `0`), but at `g(0.9ρ)` the tangent space is `ℝ²`.
The two Lean theorems are true. *Fix*: prove two lemmas. (i) `range Dg(u) ⊆ tangentConeAt ℝ M (g u)` for `|u|_∞<ρ`: enough for `norm_fderiv_le`. (ii) Equality of the spans if moreover `dist (g u) a < ρ`: used at `u=0` for `norm_tangentialGradient_le`, and it is the case needed by the lemma that rv4 (its finding 1) asks to add.
For (i) Mathlib has `HasFDerivWithinAt.mapsTo_tangent_cone` (the name `mapsTo_tangentConeAt` of the blueprint does not exist), with `tangentConeAt_mono`; for (ii) `exists_fun_of_mem_tangentConeAt`, `tangentConeAt_inter_nhds`.

## Minors
**F3. `exists_finite_forall_divisor_le`: zeros on the boundary.** `A(z,f(z))=0` is known only on the closed disc, but the order at a point with `|z|=R` sees a full neighbourhood. *Fix*: say that `z↦A(z,f(z))` is analytic near `closedBall 0 R` and zero on the open disc, so it is zero near every point of the closed disc (identity theorem). Then
`a=(c-f)h` holds near each point. The case `f≡c` near a point gives `a=0`, excluded. `p=0` and constant `f` are fine (`divisor` is `0` for a function that is identically zero, a harmless junk value).

**F4. `exists_setIntegral_tube_le`: explicit constants, and no case of small `k`.** For `z=x+iy`, `|x|≤1/2`, any `y`, write `z=(3/4)sin(α+iβ)`, `|α|≤π/2`. Then `|sin α|=|x|/((3/4)cosh β)≤2/3`, `cos α≥√5/3`, `|sinh β|=|y|/((3/4)cos α)≤(4/√5)|y|`, so `|β|≤2|y|`, `|cos θ|≥√5/3`, and `|ψ'|²≤(9/16)(1+4/5)` for `|y|≤1/2`
(numerically: maximum of `|β|/|y|` `1.7888`, minimum of `|cos θ|` `0.7454`). So take `c₁=2`, `c₂=√5/3`, no `b₁`. The strip is in `|z|≤√2/2<4/5`, and `(Ak+1)/k≤A+1`, so the argument works for all `k≥1` and the last paragraph ("for small `k`") can be deleted.
There is no complex `arcsin` in Mathlib: use `Complex.sin_surjective` and reduce `Re θ` with `sin(π-θ)=sin θ` and periodicity; injectivity on `|Re θ|<π/2` from `Complex.sin_eq_sin_iff`.

**F5. Analyticity in several variables: correct. Four simplifications.**
 (a) *Squarefree*: from `d·P=G²R` with `d∈ℝ[x]`, `d≠0`, one gets `(GR)(x,h(x))=0` at every point of `U`, since the square of a zero factor is zero. No density or continuity is needed.
 (b) *Recursion*: with `R_0=y`, `e_l=2l`: `R_{l+1}=P_y(P_y∂_σR_l-P_σ∂_yR_l)-2l·R_l(P_yP_{yσ}-P_σP_{yy})` and `∂_σ^lh̃=R_l/P_y^{2l}` on the graph. Checked symbolically for `l≤3`. The blueprint leaves the formula open.
 (c) *Only real `x'`*: `H` is holomorphic in `(x',ζ)` in any case (`TauCeti.analyticAt_circleIntegral`). The equality `H=h̃` on `r/2<|ζ|<r` is needed only for real `x'`, so `c_j=0` is needed only on `ℝ^{n-1}`: omit the step to `ℂ^{n-1}`.
 (d) *Glueing on the annulus*: substitute `w=h₀(ζ)+v`, `Φ((x',ζ),v)=P(x',ζ,h₀(ζ)+v)`, and apply at each `((0,ζ₀),0)` the theorem `AnalyticAt.exists_analyticAt_eventually_eq_zero_iff` (Tau Ceti `Analysis/Analytic/Inverse`, already built): locally `Φ=0 ⇔ v=g_j(x',ζ)`, `g_j(0,ζ)=0`. A finite cover, `ε=min ε_j`,
 then `δ` with `|g_j|<ε` for `|x'|<δ`: the `g_j` agree on the overlaps. The same theorem closes the one-variable case (`Φ(t,v)=0`, `Φ_v(0,0)=b(0)≠0`).
 State also that `P(x',·,·)≠0` for `x'` near `0`: `D(0,t₀)≠0` for one `t₀`, so `D(x',t₀)≠0`. `n=0` is trivial and has to be split off.
 I checked the orders of vanishing in one variable: `h-T=O(t^{2r+2})` with `deg T=2r+1`, `P(t,T)=O(t^{2r+2})`, order of `P_y(t,T)` exactly `r`, division by `t^{2r+1}`. All correct. Tau Ceti `Geometry/RealAlgebraic/Nash` does not contain the result: `IsNashAt` assumes analyticity.

**F6. Wrong or missing library references.**
 * `circleAverage_log_norm_sub_const_eq_posLog` is in `Mathlib/Analysis/SpecialFunctions/Integrals/PosLog.lean`; there is no file `PosLogEqCircleAverage.lean`.
 * M07 cites Tau Ceti `Analysis/Complex/RealIdentity` and `RealChart` for the extension and the identity theorem at real points. `RealIdentity` is for one variable; `RealChart` is about real coordinates of plane maps. The right file is `Analysis/Analytic/Complexification/Basic.lean`: `exists_complexification_pi` (extension of an analytic map),
 `eventually_eq_zero_of_eventually_real`, `eventuallyEq_of_eventually_real`. It is stated on `ι→ℂ`, not on `EuclideanSpace`, and it is **not built** in the store: `scripts/build_tauceti_module TauCeti.Analysis.Analytic.Complexification.Basic`.
 * Submean value property of `|F|^q`: `AnalyticOnNhd.norm_rpow_le_setAverage_ball` (Tau Ceti `Analysis/Complex/JensenFormula`, built), one variable at a time.
 * Measure on `ℂⁿ`: `volume` on `Cn n` comes from the real inner product. That it is the product measure is `PiLp.volume_preserving_symm_measurableEquiv_toLp` (Tau Ceti `MeasureTheory/Measure/Haar/InnerProductSpace`, built; the instance for `Cn n` elaborates, `scratch/rv3_a.lean`). Mathlib has only real factors. All the Fubini steps of M08 need it: name it in M08.
 * Constant between `μH[d]` and Lebesgue measure: `InnerProductSpace.euclideanHausdorffMeasure_eq_volume` with `Measure.euclideanHausdorffMeasure_def` is shorter than uniqueness of Haar measure, for `Rn n` and for `Cn n` (`finrank ℝ = 2n`).
 * Density of `{q≠0}` in the polydisc: `MvPolynomial.funext_set`. `T_M'(1)=M²`: `Polynomial.Chebyshev.derivative_T_eval_one`.

**F7. `exists_peak`, lower bound.** The constant is not given. `sin x≥x-x³/6` and `sin(θ/2)≤θ/2` give `D_M≥1-M²θ²/12`; `M≤2k` and Bernoulli give `Q≥1-Nk²θ²/3≥1/2` for `kθ≤√(3/(2N))`; with `θ≤π√t`, `c=√(3/(2N))/π` for `N≥1`, `c=1` for `N=0`. The upper bounds are right, `C=max(2,2πN)^{2N}` (`k|θ|≤1` and `>1` separately).

**F8. `exists_norm_le_of_relation`, `m=0`.** `norm_le_of_card_zeros_le` needs `0<m`. Instead of the identity theorem apply it with `m+ε` and let `ε→0`. The scaling `r=r₀/2` and the order of the quantifiers (`r` before `J`, `C` after `J`) are right, because `r₀` in `exists_radius_norm_le_mul_integral` does not depend on `D`.

**F9. `theorem10_sup`: the radius of the covering.** The polydisc of radius `1/k` about `w` must be in `tube(θρ,2,k)`: this needs `|Re w_j|+1/k<θρ/2`, and `s_i≤θρ/2` is not enough. *Fix*: `s_i≤θρ/4`, `1/k≤θρ/8`.

**F10. `lemma8`, `n=0`.** `c=1/(4√n)` is `1/0`. *Fix*: `c=1/(4(n+1))`, since `√n≤n+1`. Also fix `c` in the volume lower bound of M07 in the same way and the case `n=0` disappears.

**F11. `exists_isMajorant`: measurability and two `θ`.** Continuity in `u` of the integral over a moving polydisc is more than is needed. With the integrand `1_{|w_j-u_j|<4/k}·1_{polydisc(θρ)}(w)|F_i(w)|^q`, jointly measurable because `F_i` is continuous on the compact polydisc, use `StronglyMeasurable.integral_prod_right`.
The factor `1_{polydisc}` is essential, since `G_i` is arbitrary outside. The `θ` of `exists_setIntegral_tube_chart_le` and the `θ` of `exists_norm_chart_le` (used for `k<k₀`) are two different existentials: the proof works with each its own, but the text uses one letter.
I checked all the inclusions: `4/k≤θρ/4`, `|Re w|<θρ/8+4/k≤θρ/2`, Cauchy with radius `1/k` from `2/k`, mean values inside `3/k<4/k`; the powers `k^{2n}·k^{-n}·k^{-n}`; and the constants, all of the form `C^q` with `C` independent of `q` and `k`.

**F12. `theorem10`, `theorem10_sup`, `lemma8` hold for `k≥k₀`; the paper has no restriction.** Say it in the docstrings and in the README. For `theorem10_sup` it can be removed at once (`k≥1`): for `k<k₀` the tube is bounded, `sup_M|p|` is a norm on the finite-dimensional space `H_k(M)`, and `p=0` on `M` implies `p=0` on `complexification M`,
so the supremum on the tube is a seminorm on it. For `theorem10` one would need in addition `μH[2n](X∩ball)<∞`, also near singular points of `X` far from `M`: not worth it.

**F13. `vol`.** Mathlib's `μH[n]` on `ℝⁿ` is a multiple, not equal to 1 for `n≥2`, of Lebesgue measure. The docstring "the volume `dV_M` is the Hausdorff measure" should say "up to a constant that depends on `n`", or use `μHE[n]`. No statement of my scope is affected.

## Checks without findings
* `exists_norm_eval_le_mul_integral`: nodes, distances `≥(2/3)h|i-j|`, `(N+1)^N/N!≤e^{N+1}`; `C^N` works for `N≥1`: `|Q(z)|≤(3(N+1)/2)·3^N·e^{N+1}∫|Q|` for `r=1`. Observed value of the constant per degree `≤2.3` for `N≤16`, against `10.6` or more from the proof.
* `exists_radius_norm_le_mul_integral`: `r=1/(16C₀)`, `16^A≥12D`, absorption `≤1/2`.
* `integral_norm_trigPoly_rpow_le`: both signs of `b`; the toolkit theorem `circleAverage_norm_eval_rpow_le_pow_mul` has the stated form.
* `exists_setIntegral_tube_le_pi`: induction, with factors `(2a/k)^{i-1}2^{n-i}`; `max(1,2a)^n` goes into `C^q`.
* `exists_graphChart`, `exists_complexChart`: uniformity (`ρ_a/2`, `ρ_a/4`), the relation from `exists_relation` with `k=1`, norm of the complexified isometry `1`.
* `Volume`: the constants depend only on `m,n`. In the lower bound the measurability of `g(S)` is not needed: for `E` Borel, `|S∩g⁻¹E|≤c_n⁻¹μH(g(S∩g⁻¹E))≤c_n⁻¹μH(E∩g(S))`. Also right for `ρ≤0`, `r<0`, `n=0`, `M=∅`.
* `exists_complexTube_subset`, `lemma8` (with F10): the map `Ψ`, `rank_eq`, `P_ℂ(G(w)-a)=w`.

## NOTEBOOK
* p. 803, Lemma 8: `U_k={|y|≤1/k}` can be unbounded, of infinite volume, for compact nonsingular `M`. Example in `ℝ²`: `x²(x²+y²-3)+1=0`. It is irreducible, without singular points, `M` is two ovals (`y²≤3`), and for real `y→∞` the points `x≈±i/y` of `X` satisfy `|Im|→0`. The set must be `{d(z,M)<1/k}`, as in Theorem 10.
 (rv1 has another example.)
* p. 803, proof of Lemma 8: "integrate over `x∈X`" should be `x∈M`.
* p. 806, end of the proof of Theorem 10: `u(R)≤(C+log‖p‖)k` should be `u(R)≤Ck+log‖p‖`; only this gives `u(1/k)≤u(0)+C` from (2.6), together with a lower bound of `u(0)` by `log‖p‖-C`.
* Simplification: Theorem 10 with one-variable tools only (Bernstein on horizontal lines and counting of zeros), for all `q≥1` with constant `C^q`; from this `q=∞` follows.
