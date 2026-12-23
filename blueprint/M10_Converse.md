# M10 `Estimates/Converse` (Theorem 11)
**Poincaré inequality.** Tau Ceti `lintegral_enorm_sub_setAverage_rpow_le_of_convex` (`Analysis/Sobolev/Poincare/Wirtinger/Basic`), with `Ω=S=` a cube of half side `s`: the constant is `μ(B(0,1))(2√n s)^{n+1}/(2s)^n=C_n s`. This replaces `2ⁿ(2√n s)^q` below by `(C_ns)^q`.
**Theorem 11.** Let `|∇_tp|_q≤C₀deg(p)|p|_q`. Fix `ρ` of `exists_graphChart`, points `a_1..a_L` with `M=∪B(a_i,ρ/2)`, charts `g_i`. For an integer `N≥1` divide `cube(ρ/2)` in `N^n` closed cubes `Q_{ij}` of half side `s=ρ/(2N)` (they cover it). Let `p` have degree `≤k`, `k≥1`, and suppose that all the averages of `p∘g_i` on `Q_{ij}` vanish. `q<∞`:
`∫_M|p|^q≤CΣ_i∫_{cube(ρ/2)}|p∘g_i|^q≤CΣ_{ij}∫_{Q_{ij}}|p∘g_i-avg|^q≤C2^n(2√n s)^qΣ_i∫_{cube(ρ/2)}|D(p∘g_i)|^q≤(C's)^q∫_M|∇_tp|^q≤(C'sC₀k)^q∫_M|p|^q`
(`C` independent of `s`, `k`; the measure comparison of M07 and `norm_fderiv_le`). If `N=⌈Ak⌉` with `A` large, `C'sC₀k<1`, so `∫|p|^q=0` and `p=0` on `M`. `q=∞`: for `u∈Q_{ij}`, `|p∘g_i(u)|≤sup_{v∈Q}|F(u)-F(v)|≤2√n s·sup|DF|≤C'sC₀k sup|p|`.
So the linear map `H_k→ℝ^{L N^n}`, `p↦`averages, is injective: `N_k≤L⌈Ak⌉^n≤Ck^n`, and `hasAlgebraicDimLE_iff` gives the claim. The integrability of the gradient is needed only for `lintegral`: use `lintegral` everywhere.
The paper takes balls `B_M(λ,ε/k)` of an `ε`-net instead of cubes in charts; with cubes no net and no Poincaré inequality on `M` are needed. The function `p` is a polynomial representative of degree `≤k` of the element of `H_k`.
*Details* (review rv4): (i) `exists_lintegral_chart_le` needs a measurable function on `ℝᵐ`: `F(y)=1_{g(cube)}(y)‖D(p∘g)(P(y-a))‖^q`, `F≤2^q|∇_tp|^q` on `M` by `norm_fderiv_le`. (ii) For `q=∞` the hypothesis bounds the essential supremum of `|∇_tp|`; it passes to the cube a.e. by the comparison of measures and everywhere by continuity of `D(p∘g)`.

## Implementation notes
* Theorem 11 is proved. The cubes are closed boxes, disjoint up to null sets; Poincaré is Tau Ceti's, with constant `2 vol(B(0,1)) √n^{n+1} s`.
* SIMPLIFICATION: for `q = ∞` the gradient bound holds everywhere on `M` (continuity of `∇ₜp` and positivity of the volume on open sets), so no a.e. argument in the cube is needed.
* SIMPLIFICATION: the measurable function on `ℝᵐ` for `exists_lintegral_chart_le` is `y ↦ ‖D(p∘g)(P(y-a))‖^q`, without an indicator.
* The proof is split into `polyFun_eq_zero_of_mean_zero_top` (`q = ∞`), `polyFun_ae_eq_zero_of_mean_zero` (`q < ∞`) and the dimension count `dimPoly_le_card_mul_pow`.
