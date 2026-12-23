# M08 `Tube/BernsteinWalsh`, `Tube/Majorant`, `Tube/Complexification`
## Bernstein–Walsh with the `L¹` norm
**`exists_norm_le_of_relation`.** Let `r₀` be the radius of `exists_radius_norm_le_mul_integral`; put `r=r₀/2`. *One variable*: let `f` be analytic near the closed unit disc with a relation of degree `≤Jk` in `z`. With `p=Jk`, `R=1`, `norm_le_of_card_zeros_le` (and `exists_finite_forall_divisor_le`): if `|f|≤m` on `|z|≤r`
then `|f|≤2m(1/r)^{3Jk}≤D^km` on `|z|≤1/2`, `D=2r^{-3J}` (`norm_le_of_card_zeros_le` needs `m>0`: apply it with `m+ε`, `ε→0`). So `z↦f(z/2)` satisfies the hypothesis of the lemma with radius `r₀`: `|f(z)|≤C^k∫_{-r}^r|f|`, `|z|≤r`.
*Several variables*: write `z=(z_i,z')`. The relation `A(z,w)=Σ_jA_j(z)w^j`: some coefficient of a monomial `z_i^lw^j` is a nonzero polynomial `q(z')`; the set `q≠0` is dense. For `z'` in the polydisc with `q(z')≠0` the slice `A(·,z',w)≠0` has degree `≤Jk` in `z_i`: the one-variable bound holds. Both sides are continuous in `z'`, so it holds for all `z'` in the closed polydisc.
Iterate over `i=1..n`: `|F(z)|≤C^k∫|F(t_1,z_2,…)|dt_1≤C^{2k}∬…≤C^{nk}∫_{cube r}|F|` (Fubini on the cube; induct on the number of real variables. In Lean: `MeasurableEquiv.piFinSuccAbove`, or induct on `n` for functions on `Fin n→ℂ`, the relation being used only through the property "for each `i` and each `z'`, the slice bound holds").
**`exists_norm_chart_le`.** `θ=r`, `F(z)=p(G(ρz))`. Relation: `exists_relation` with `ℓ`=components of `P(x-a)`: `A(u,p(g(u)))=0` on `cube ρ`; the function `z↦A(z,p(G(z)))` is holomorphic on the polydisc and vanishes on the real points, so it is zero (Tau Ceti `Analysis/Analytic/Complexification/Basic`). Rescaling `A(ρz,w)` keeps `A≠0` and the degrees.
Then `∫_{cube θρ}|p∘g|≤C∫_M|p|dV` (`exists_lintegral_chart_le`). (This is (2.7) and the estimate of `u(R)` in the paper.)
*Measure on `Cn n`*: `volume` comes from the real inner product; that it is the product measure is `PiLp.volume_preserving_symm_measurableEquiv_toLp` (Tau Ceti `MeasureTheory/Measure/Haar/InnerProductSpace`). All the Fubini steps need it. Density of `{q≠0}`: `MvPolynomial.funext_set`.
## Theorem 10 and majorants
**`exists_setIntegral_tube_le_pi`.** Scale to `r=1` (`a` becomes `a/r`). Write `Φ_i` for the integral over `z_1..z_i` in the tube and `u_{i+1}..u_n` in the cube. By the one-variable lemma applied to the variable `i`, the others fixed in the polydisc: `Φ_i≤(C^q/k)(Φ_{i-1}+I^q·(measure of the other factors))`. The factors have measure `≤C/k` or `2`. Induct:
`Φ_n≤C^qk^{-n}(Φ_0+I^q)`.
**`exists_setIntegral_tube_chart_le`.** `θ` of `exists_norm_chart_le`, `F=p∘G`, `r=θρ`, `E=C`, `I=∫_M|p|dV≤vol(M)^{1-1/q}(∫|p|^q)^{1/q}` (Hölder), `I^q≤C^q∫|p|^q`. The integral on the cube is `≤C∫_M|p|^q`.
**`exists_isMajorant`.** Fix `ρ` of `exists_complexChart`, finitely many charts are not needed: for each `y∈M` choose a chart `(P_y,g_y,G_y)`. *Measurability of `S` in `y`* is then a problem, so fix a finite set `a_1..a_L∈M` with `M⊂∪B(a_i,θρ/16)` and charts at the `a_i`. Let `h=c/k`, with `c≤θρ/16` small to be fixed.
For `k` large (`1/k≤θρ/16`): `S(y)=C_1^qk^{2n}Σ_i1_{B(a_i,θρ/8)}(y)∫_{w∈ℂⁿ, |w_j-P_i(y-a_i)_j|<4/k ∀j}|p(G_i(w))|^qdA(w)·1_{…}`: measurable in `y`: the integrand `1_{|w_j-u_j|<4/k}·1_{polydisc(θρ)}(w)|F_i(w)|^q` is jointly measurable (`F_i` is continuous on the compact polydisc; the factor `1_{polydisc}` is essential, `G_i` is arbitrary outside), `StronglyMeasurable.integral_prod_right`. (The `θ` of `exists_setIntegral_tube_chart_le` and the `θ` of `exists_norm_chart_le` are different.)
 * *Integral*: `∫_MS dV≤C^qk^{2n}Σ_i∫_{|u|_∞≤θρ/8}∫_{|w-u|<4/k}|F_i(w)|^qdA du≤C^qk^{2n}(8/k)^nΣ_i∫_{tube(θρ,4,k)}|F_i|^q≤C^q∫|p|^q`: the points `w` have `|Re w|<θρ/8+4/k≤θρ/2`, `|Im w|<4/k`. (For this `k≥k₀` with `4/k≤θρ/4`.)
 * *Values*: `x,y∈M`, `|x-y|≤1/k`, `y∈B(a_i,θρ/16)`: `x=g_i(u)`, `y=g_i(v)`, `|u-v|≤1/k`. `|F_i(u)|^q≤` mean of `|F_i|^q` in the polydisc `|w-u|<1/k` (submean value property for `|F|^q`: `AnalyticOnNhd.norm_rpow_le_setAverage_ball`, Tau Ceti `Analysis/Complex/JensenFormula`, one variable at a time) `≤π^{-n}k^{2n}∫_{|w-v|<4/k}|F_i|^q`.
 * *Differences*: for `u,u'` with `|u-v|,|u'-v|≤1/k`, the segment is in the same ball, `|∇F_i|≤C k sup_{|w-v|<2/k}|F_i|` (Cauchy) and each value is bounded by the mean in `|w-v|<4/k`. So `|F(u)-F(u')|^q≤(Ck|u-u'|)^q·k^{2n}∫…`, `|u-u'|≤|x-x'|`.
 * *Small `k<k₀`*: `S=C^q∫|p|^q` constant. `sup_M|p|≤C^{k₀}∫|p|` (`exists_norm_chart_le` at `z=0`), and `|p(x)-p(x')|≤C sup…|x-x'|`: if `|x-x'|≤cρ` by Cauchy in a chart at `x`, otherwise `2sup|p|≤(2/(cρ))|x-x'|sup|p|`. `k|x-x'|≥|x-x'|`.
## Complexification
**`exists_complexTube_subset`.** `G(polydisc)⊂V_ℂ`: for `p∈I(M)`, `p∘G` vanishes at real points, so it is zero. For the local equality at `a∈M`: there are `p_1..p_{m-n}∈I(M)` with independent gradients at `a`; `Z={p_1=…=p_{m-n}=0}` in `ℂᵐ`. The map `Ψ(z)=(P_ℂ(z-a),p_1(z),…,p_{m-n}(z))` has invertible differential at `a`
(real matrix; `ker(∇p_j)=T_aM` because `T_aM⊂ker` and dimensions agree (`rank_eq`), and `P` is injective on `T_aM`), so it is injective in a ball. If `z∈V_ℂ` is near `a`, `w=P_ℂ(z-a)` is small and `Ψ(z)=(w,0)=Ψ(G(w))`, so `z=G(w)`.
**`theorem10`.** By compactness finitely many `a_i` with balls `B(a_i,s_i/2)` cover `M`; for `1/k<min s_i/2` every `z∈complexTube M (1/k)` is in some `B(a_i,s_i)`, `z=G_i(w)`, `|w_j|≤|z-a_i|`, `|Im w_j|≤|Im z|≤1/k` (`P` real; `|Im z|≤d(z,ℝᵐ)`), `|Re w_j|<θρ/2` if `s_i≤θρ/2` (reduce `s_i`). `G_i` is `2`-Lipschitz: `μH[2n](G_i(E))≤2^{2n}μH[2n](E)`, and on `ℂⁿ` (real dimension `2n`)
`μH[2n]` is a multiple of Lebesgue measure. So the integral is `≤CΣ_i∫_{tube(θρ,1,k)}|p∘G_i|^q` and apply `exists_setIntegral_tube_chart_le`. (Lintegral version: the function is continuous and nonnegative.)
**`theorem10_sup`.** For `z=G_i(w)` as above, `|p(z)|^q≤C^qk^{2n}∫_{tube(θρ,2,k)}|p∘G_i|^q≤C^qk^nvol(M)B^q` for every `q≥1`; take the `q`-th root and `q→∞` with `k` fixed. Here the polydisc of radius `1/k` about `w` must be in `tube(θρ,2,k)`: take `s_i≤θρ/4`, `1/k≤θρ/8`. This is for `k≥k₀`. For each of the finitely many `1≤k<k₀`: the tube is bounded, `sup_M|p|` is a norm on `H_k(M)` (finite-dimensional), `p=0` on `M` implies `p=0` on `complexification M`, so the supremum on the tube is a seminorm on `H_k(M)`, hence `≤C sup_M|p|`. (`M=∅`: the tube is empty.)
**`lemma8`.** The volume of the tube is `≤Ck^{-n}` (`theorem10` with `p=1`, `q=1`). `∫_M|p|²dV≤C k^n∫_{tube}|p|²`: for `x=g_i(u)`, `|p(x)|²≤Ck^{2n}∫_{|w-u|<c/k}|p∘G_i|²`, integrate in `u` and use Fubini; `G_i(w)∈complexTube` if `|w-u|<c/k`, `c=1/(4(n+1))`; and `μH[2n](G_i(E))≥c|E|` because `P_ℂ` is Lipschitz.
NOTEBOOK: in the paper `U_k={z∈X:|y|≤1/k}`; this set can be unbounded even if `M` is compact, so the neighbourhood must be `{d(z,M)<1/k}`.

## Implementation notes
* New file `Tube/Polydisc`: retraction onto the polydisc, slices, identity theorem from the real cube, sub-mean-value inequality for `‖F‖^q` on polydiscs, the two Fubini/Cauchy estimates.
* `exists_norm_le_of_relation` (SIMPLIFICATION): no decomposition `z=(z_i,z')` is needed. The slice bound holds where one coefficient `A_j ≠ 0` does not vanish, and such points are dense along segments. `F` is composed with the
  retraction onto the polydisc, so that all integrands are continuous on `ℂⁿ`. The iteration over the variables uses `MeasureTheory.lmarginal`.
* The differences in `exists_isMajorant` (SIMPLIFICATION): Cauchy's estimate is applied to `t ↦ F(u+t(u'-u))`, without gradient.
* `exists_complexTube_subset`: injectivity of `Ψ` comes from the strict derivative and an antilipschitz constant; no inverse function theorem.
* `theorem10_sup`: for `k<k₀` finitely many points of `M` separate `H_k(M)`; a basis of `H_k(M)` is bounded on the tube.
* The hypothesis `ρ ≤ 1` of the document was not used and is removed from `exists_norm_chart_le` and
  `exists_setIntegral_tube_chart_le`. `lemma8` has no bound on the degree of `p`.
* Files: the tube estimate (`tube`, `exists_setIntegral_tube_le_pi`, `exists_setIntegral_tube_chart_le`) is in
  `Tube/TubeEstimate`, the majorants in `Tube/Majorant`; the complexification of `P` and
  `IsNonsingularVariety.exists_complexTube_subset` are in `Tube/LocalComplexification`, Theorem 10 and
  Lemma 8 in `Tube/Complexification`.
* Shared steps: `le_pow_mul_lintegral_pi_of_update` (iteration over the variables), `polyRetract`
  (retraction onto a polydisc) and `segmentMeasure` (real segment in `ℂ`), in `Tube/Polydisc`.
* Names: `rpow_integral_le` is now `rpow_integral_abs_le`; `reV`, `imV`, `cproj` are now `reCoords`,
  `imCoords`, `complexifyCLM`.
