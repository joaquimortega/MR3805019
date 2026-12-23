# M07 `Geometry/Analyticity`, `Geometry/Charts`, `Geometry/Volume`
## Analyticity: a smooth function with `P(x,h(x))=0`, `P≠0`, is analytic
Not in the paper: it is used implicitly ("complexification of M"). Known for Nash functions (Bochnak–Coste–Roy, Prop. 8.1.8).
**Reduction.** Let `P≠0` have minimal degree in `y` among the nonzero relations on a neighbourhood of the point `a=0` (a connected open set). Over the field `K=ℝ(x)`, `P` is squarefree: if `P=G²R` (up to a denominator), `GR` is a relation where the denominators do not vanish (a dense set), so everywhere by continuity, of smaller degree.
In characteristic `0`, squarefree = separable, so there are `A,B∈ℝ[x][y]`, `D∈ℝ[x]`, `D≠0`, with `AP+BP_y=D(x)`. (`deg_yP≥1` because `P(x)=0` on an open set gives `P=0`.) On the graph: `B(x,h)P_y(x,h)=D(x)`.
**One variable.** `D(t)=t^su(t)`, `u(0)≠0`, so `P_y(t,h(t))` (smooth) vanishes at `0` of finite order `r≤s`: `P_y(t,h(t))=t^re(t)`, `e` continuous, `e(0)≠0`. Let `T` be the Taylor polynomial of `h` of degree `2r+1`; `h=T+t^{r+1}v`, `v(t)=O(t^{r+1})`, `v` continuous near `0`, `v(0)=0`. Expand in `y`:
`0=P(t,h)=P(t,T)+P_y(t,T)t^{r+1}v+t^{2r+2}v²P₂(t,t^{r+1}v)`, `P₂` polynomial. `P(t,T)=P(t,T)-P(t,h)=O(t^{2r+2})`, so `P(t,T)=t^{2r+2}a(t)`; `P_y(t,T)=P_y(t,h)+O(t^{2r+2})`, so the polynomial `P_y(t,T)=t^rb(t)`, `b(0)=e(0)≠0`. Dividing by `t^{2r+1}`:
`Φ(t,v)=t a(t)+b(t)v+t v²P₂(t,t^{r+1}v)=0` for `t≠0`, and also at `t=0`. `Φ` is a polynomial, `Φ(0,0)=0`, `Φ_v(0,0)=b(0)≠0`: by the analytic implicit function theorem the solution `v` with `v→0` is unique, so `v` is analytic. (Mathlib: `HasStrictFDerivAt.implicitFunction`, `AnalyticAt` inverse function theorem; Tau Ceti `Geometry/RealAlgebraic/Nash/Implicit`.)
At a point `a≠0` translate.
**Several variables.** Choose a direction `e` with `D(te)≢0` (the leading form of `D` at `0` does not vanish identically) and linear coordinates `x=(x',t)`, `e=(0,1)`. On the line `x'=0`: `h(0,t)` is analytic near `0` by the case `n=1` (`P(0,t,·)≠0` because of the Bezout identity), so it extends to a holomorphic `h₀(ζ)`, `|ζ|<3r`, with `D(0,ζ)≠0` for `0<|ζ|<3r`;
also `[−3r,3r]⊂` domain of `h(0,·)`. The identities `P(0,ζ,h₀)=0`, `B P_y=D` extend to complex `ζ`, so `P_y(0,ζ,h₀(ζ))≠0` for `0<|ζ|<3r`.
 *Implicit function along the circle*: for `x'∈ℂ^{n-1}` small and `ζ` in the annulus `U={r/2<|ζ|<2r}` there is a unique continuous `h̃(x',ζ)` near `h₀(ζ)` with `P=0`; it is holomorphic. (Compactness of the closed annulus; local uniqueness gives the glueing.) For real `x'` small and `t∈U` real, `h̃(x',t)=h(x',t)`.
 *Laurent coefficients*: for `j≥1` let `c_j(x')=(1/2πi)∮_{|η|=r}h̃(x',η)η^{j-1}dη`, holomorphic near `0`. Claim `c_j≡0`. Fix `v∈ℝ^{n-1}`; it is enough that all the derivatives at `σ=0` of `σ↦c_j(σv)` vanish (then `c_j(σv)=0` for real `v`, so `c_j=0` near `0` in `ℝ^{n-1}`, and then in `ℂ^{n-1}`).
 `∂_σ^lh̃(σv,ζ)=R_l(σ,ζ,h̃)/P_y(σv,ζ,h̃)^{e_l}` with a polynomial `R_l` (induction: `∂_σh̃=-(∂_vP)/P_y`), and the same formula holds for the real function `h(σv,t)` where `P_y≠0`. At `σ=0`: `m_l(ζ)=R_l(0,ζ,h₀(ζ))/P_y(0,ζ,h₀(ζ))^{e_l}` is holomorphic in `0<|ζ|<3r`, meromorphic at `0`,
 and for real `t≠0` it is `∂_σ^lh(σv,t)|_{σ=0}`, which is bounded because `h` is smooth. A meromorphic function bounded on `(0,ε)` has a removable singularity. So `∮m_l(η)η^{j-1}dη=0` for `j≥1`. ∎(claim)
 *Extension*: so for `x'` near `0`, `H(x',ζ)=(1/2πi)∮_{|η|=r}h̃(x',η)/(η-ζ)dη` is holomorphic in `(x',ζ)`, `|ζ|<r`, and extends `h̃` from the annulus (its Laurent series has no negative powers). For real `x'` near `0` the function `h(x',·)` is analytic on `(-2r,2r)` by the case `n=1` at each point
 (`P(x',·,·)`, `D(x',·)≢0`), and it coincides with `H(x',·)` on `(r/2,r)`; by the identity theorem on `(-r,r)`. So `h=H` near `0`: analytic. (Osgood/Hartogs: `H` is continuous and separately holomorphic, Tau Ceti `CauchyIntegralPolydisc`; or differentiate under the integral.)
 In Lean do it in `ℝ^{n-1}×ℝ` by a linear equivalence.
**Simplifications (review rv3, F5; follow them).** (a) *Squarefree*: from `d·P=G²R`, `d∈ℝ[x]`, `d≠0`, one gets `(GR)(x,h(x))=0` at every point, since the square of a zero factor is zero: no density or continuity needed.
(b) *Recursion*: `R_0=y`, `e_l=2l`, `R_{l+1}=P_y(P_y∂_σR_l-P_σ∂_yR_l)-2l·R_l(P_yP_{yσ}-P_σP_{yy})`, `∂_σ^lh̃=R_l/P_y^{2l}` on the graph.
(c) *Only real `x'`*: `H` is holomorphic in `(x',ζ)` in any case (`TauCeti.analyticAt_circleIntegral`); `H=h̃` on the annulus and `c_j=0` are needed only for real `x'`.
(d) *Glueing on the annulus*: `w=h₀(ζ)+v`, `Φ((x',ζ),v)=P(x',ζ,h₀(ζ)+v)`; at each `((0,ζ₀),0)` apply `AnalyticAt.exists_analyticAt_eventually_eq_zero_iff` (Tau Ceti `Analysis/Analytic/Inverse`): locally `Φ=0⇔v=g_j(x',ζ)`, `g_j(0,ζ)=0`; finite cover, `ε=min ε_j`, `δ` with `|g_j|<ε` for `|x'|<δ`: the `g_j` agree on the overlaps. The same theorem closes the one-variable case.
(e) `P(x',·,·)≠0` for `x'` near `0`: `D(0,t₀)≠0` for one `t₀`, so `D(x',t₀)≠0`. `n=0` is trivial and is split off.
## Charts
**`exists_graphChart`.** At `a∈M` the parametrization `γ:V→M` of `IsSmoothSubmanifold`, `γ(u₀)=a`. Let `P` be the composition of the orthogonal projection on the range `T` of `Dγ(u₀)` with a linear isometry `T≅ℝⁿ`, `‖P‖≤1`. `u↦P(γ(u)-a)` is a local diffeomorphism at `u₀` (inverse function theorem, `ContDiffAt.toOpenPartialHomeomorph`); `g_a`=`γ∘`inverse,
so `P(g_a(u)-a)=u`, `Dg_a(0)` is an isometry (inverse of `P|_T`), so `g_a` is `3/2`-Lipschitz in a small ball. `M∩U` is the image of `γ` and `h` is continuous, so points of `M` near `a` are in the image: there is `ρ_a` with all the properties for `a` and radius `ρ_a`.
*Uniformity*: for `a'=g_a(u')` with `|u'|_∞≤ρ_a/2` use the same `P` and `g(u)=g_a(u'+u)`, radius `ρ_a/4`: `P(g(u)-a')=u`; for `y∈M`, `|y-a'|≤ρ_a/4`: `|y-a|≤…`; choose the neighbourhood of `a` smaller so that `|a'-a|≤ρ_a/4`. By compactness of `M` finitely many neighbourhoods cover `M`; `ρ`=minimum, `≤1`; all the properties pass to smaller radii.
**`exists_complexChart`.** Each coordinate `g_i` is smooth and satisfies a polynomial relation: `exists_relation` with `ℓ`=the affine functions `P(x-a)_i`, `k=1`, `p=x_i`: `A(u,g_i(u))=0`, `A≠0`. By `analyticOnNhd_of_relation`, `g_a` is analytic near `0`, so it extends to a holomorphic `G_a` on a polydisc (sum of the power series; Tau Ceti
`Analysis/Analytic/Complexification/Basic`: `exists_complexification_pi`, `eventually_eq_zero_of_eventually_real`, `eventuallyEq_of_eventually_real`, stated on `ι→ℂ`). Reduce `ρ_a` so that `‖DG_a(z)-DG_a(0)‖≤1/2`: `2`-Lipschitz (`DG_a(0)` is the complexification of an isometry, norm `1`). The same uniformity argument: `G(z)=G_a(u'+z)`.
**Tangential gradient.** (`tangentConeAt ℝ M (g u)`=range of `Dg(u)` for all `|u|_∞<ρ` is FALSE for a general `IsGraphChart`: `exists_eq` controls only points at distance `≤ρ` from `a`.) Prove: (i) range `Dg(u)⊆tangentConeAt ℝ M (g u)` for `|u|_∞<ρ` (`HasFDerivWithinAt.mapsTo_tangent_cone`, `tangentConeAt_mono`): enough for `norm_fderiv_le`.
(ii) If moreover `dist (g u) a<ρ`: equality of the spans: if `c_jd_j→y`, `g(u)+d_j∈M`, then `g(u)+d_j=g(u+w_j)`, `w_j=P d_j`, `c_jw_j→Py`, `c_jd_j→Dg(u)Py` (`exists_fun_of_mem_tangentConeAt`, `tangentConeAt_inter_nhds`). Used at `u=0` for `norm_tangentialGradient_le`, and for `u` near `0` in `continuous_tangentialGradient`.
Let `τ=∇_tp(x)`, `F=p∘g`. For `w∈ℝⁿ`: `DF(u)w=⟨∇p,Dg(u)w⟩=⟨τ,Dg(u)w⟩`. (i) `τ=Dg(0)w` with `|w|=|Pτ|≤|τ|`: `|τ|²=DF(0)w≤‖DF(0)‖|τ|`. (ii) `|DF(u)w|≤|τ|·2|w|`.
**`continuous_tangentialGradient`.** Near `a∈M` take the chart, `u=P(x-a)`, `A=Dg(u)` injective; the tangent space is the range of `A` and the projection on it is `A(AᵀA)⁻¹Aᵀ`, continuous in `u`.
**`proj_complex`.** Identity theorem from `IsGraphChart.proj`; it gives `|w_i|≤|G(w)-a|` and `|Im w_i|≤|Im G(w)|`.
## Volume
`vol n M=μH[n]` on the subtype; `g:cube→M` is `2`-Lipschitz with `1`-Lipschitz inverse `P(·-a)`. `μH[n]` on `ℝⁿ` (Euclidean) is `c_n·`Lebesgue, `0<c_n<∞` (`InnerProductSpace.euclideanHausdorffMeasure_eq_volume` with `Measure.euclideanHausdorffMeasure_def`, for `Rn n` and `Cn n`; or Mathlib `isAddHaarMeasure_hausdorffMeasure`, `MeasureTheory.Measure.addHaarMeasure_unique`). So for a Borel `E⊂g(cube)`: `c_n|g⁻¹E|≤μH(E)≤2^nc_n|g⁻¹E|`
(`LipschitzOnWith.hausdorffMeasure_image_le`; the inclusion of the subtype is an isometry: `Isometry.hausdorffMeasure_image`). Both lemmas for functions: the measures `g_*(dx|_{S})` and `vol|_{g(S)}` are comparable, then `lintegral_mono'` and `lintegral_map`.
**Balls.** `r≤ρ`: `closedBall x r⊂g(cube r)`, `|cube r|=(2r)^n`; for `r>ρ` use the finite total volume: a finite number of balls of radius `ρ` cover `M`. Lower bound: `g(cube(r/(4(n+1))))⊂ball x r` for `r≤ρ`, and for `ρ<r≤1` monotonicity.
**`isL2Space_vol`.** A continuous function that vanishes a.e. vanishes, because each ball has positive volume.

## Implementation notes (`Charts`, `Volume`)
* Charts are built from a germ defined on a Euclidean ball (`IsGerm`, private) that is exact near the centre (`g (P (y - a)) = y`); a translation of the parameter then gives all nearby
  centres, with `ρ = σ/(4(n+1))`. The germ is `2`-Lipschitz directly (not `3/2`).
* SIMPLIFICATION: in `continuous_tangentialGradient` the projection `A (AᵀA)⁻¹ Aᵀ` is checked with `Submodule.eq_starProjection_of_mem_of_inner_eq_zero`. The equality of tangent space and range of `Dg`
  (`dist (g u) a < ρ`, rv3 F2) is proved with the retraction `z ↦ g (P (z - a))` and `HasFDerivWithinAt.unique_on`.
* Volume balls: lower bound with the cube of half side `ρr/(4(n+1))` for all `r ≤ 1`, so no case distinction (and `n = 0` needs none).
* Public helpers for later modules: `norm_apply_le_norm_euclidean` (`PiLp.norm_apply_le`, kept for `Tube/`), `norm_toCn`, `norm_le_succ_mul`, `IsGraphChart.proj_mem_cube`, `contDiff_eval`.
* The germ is built in two private steps: `exists_contraction_norm_comp_eq` (projection on the tangent plane) and `exists_graph_reparametrization` (inverse function theorem).

## Implementation notes (`Analyticity`)
* The polynomial of minimal degree is not taken on a neighbourhood: the relations of `h` on `U` form a radical ideal of `ℝ[x][y]` (`isRadical_iInf_ker`) and `exists_mem_bezout` takes a nonzero element of minimal degree in it.
* The direction `e` is `z - x₀` for a point `z` with `D z ≠ 0`; the change of coordinates comes from Mathlib's `SeparatingDual.exists_continuousLinearEquiv_apply_eq`. The substitution is packaged in the private lemma `exists_change_of_variables`.
* The one-variable case is split along the text: `exists_taylor_polynomial`, `exists_factorisation`, `exists_evalEval_expansion`, `analyticAt_of_expansion`.
* `exists_slice_extension` no longer assumes that `D` is independent of `y` over `ℂ` (only over `ℝ`).
