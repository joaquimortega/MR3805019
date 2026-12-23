# M09 `Estimates/Bernstein`, `Estimates/Peak`, `Estimates/Kernel`
**Theorem 9.** Let `p` have degree `d`. `d=0`: the gradient is `0`. `d≥1`, `k=d`, `S` a majorant for `q<∞`. For `y∈M`: `|∇_tp(y)|^q≤(2k)^qS(y)`: with a chart at `y`, `|D(p∘g)(0)w|=lim|p(g(tw))-p(y)|/t≤k·2|w|·S(y)^{1/q}` (`diff` with `x'=y`, `dist(g(tw),y)≤2t|w|`), then `norm_tangentialGradient_le`.
Integrate: `‖∇_tp‖_q≤2kC‖p‖_q` with `C` independent of `q`. (`eLpNorm` for `q<∞`: `eLpNorm_eq_lintegral_rpow_eNorm_toReal`; in this Mathlib `eLpNorm f=∞` if `f` is not a.e. strongly measurable: use `continuous_tangentialGradient`.) *`q=∞`*: `|p|≤B` everywhere (a.e. bound and continuity). For all finite `q`: `S(y)≤` … use `value`/`diff` in the ball:
integrate `|∇_tp(y)|^q≤(2k)^qS(y)`; this is an integral of `S`, not a pointwise bound, so go through a ball: for `x,x'∈B(y,1/(2k))` and all `z∈B(y,1/(2k))`: `|p(x)-p(x')|^q≤(k|x-x'|)^qS(z)`; average over `z`: `≤(k|x-x'|)^qC^q vol(M)B^q/vol(B(y,1/(2k)))`. Take `q`-th roots and `q→∞`: `|p(x)-p(x')|≤CBk|x-x'|`.
This is the public lemma `exists_abs_sub_le_sup` (with `y=x`: for `z∈B(x,1/(2k))` both distances to `z` are `≤1/k`), which is also used in M11.
**`exists_sq_le_mul_integral`.** `q=2`: `f(x)²≤S(y)` for `y∈B(x,1/k)`; average: `f(x)²vol(B(x,1/k))≤∫S≤C²∫f²`, and `vol(B)≥ck^{-n}`.
**`exists_peak_polySpace`.** `M⊂B(x,R)` for every `x∈M`, `R=diam M+1`. `N` with `4N>n`, say `N=n+1`; `k'=⌊k/2⌋`. If `k'=0` (`k=1`) take `f=1`. `f(y)=Q(|y-x|²/R²)`, `Q` from `exists_peak N` with degree `≤k'`; `f` is a polynomial of degree `≤2k'≤k`. `f≥1/2` for `|y-x|≤cR/k'`.
`∫f²≤C²∫(1+k'|y-x|/R)^{-4N}dV(y)`; dyadic shells: `B(x,R/k')` and `2^jR/k'≤|y-x|<2^{j+1}R/k'`: `≤CΣ_j2^{-4Nj}(2^{j+1}R/k')^n≤C'k'^{-n}≤C''k^{-n}`. (Or layer cake.)
**Kernel.** `w` is continuous and positive on the compact `M`, so `1/C≤w≤C`. `isL2Space_vol` gives the non-degeneracy. Upper bound: `K(x,x)=f(x)`, `f=K(x,·)`, `f(x)²≤Ck^n∫f²dV≤C'k^n∫f²dμ=C'k^nK(x,x)`. Lower bound: `1=f(x)²≤K(x,x)∫f²dμ≤K(x,x)Ck^{-n}` (`IsKernel.sq_le`).
Bernstein–Markov: `Ck^n≤C_εe^{εk}`; `k=0` separately (`K_0` is bounded: `K_0(x,x)=1/μ(M)`, constant). Moderate growth: `(k+1)^n≤2^nk^n`, `k=0` separately (`K_0(x,x)>0` constant).
`exists_dimPoly_bounds`: integrate `K(x,x)`. **(2.4)**: for `f≥0` continuous, `N_k⁻¹∫fK_k(x,x)dμ` is between `c∫f dV` and `C∫f dV`; pass to the limit; two finite measures with `∫f dμ₁≤∫f dμ₂` for all continuous `f≥0` satisfy `μ₁≤μ₂` (regularity, compact metric space).

## Implementation notes
* All statements of M09 are proved. Used as black boxes: `exists_isMajorant`, the volume and chart lemmas of M07, `continuous_tangentialGradient`, `exists_peak` and `continuous_of_mem_polySpace`.
* SIMPLIFICATION: the peak integral uses the finite dyadic bound `(1+s)^{-p} ≤ 1_{s≤1}+Σ_{j≤J}2^{-pj}1_{s≤2^{j+1}}` for `s ≤ 2^J`, with `p = 4(n+1)`.
* SIMPLIFICATION: the three cases of Theorem 9 use one lemma: a Lipschitz bound `L` at `y` gives `‖∇ₜp(y)‖ ≤ 2L`. For `k = 0` in Bernstein–Markov, `K_0 ≤ K_1` (comparison of kernels).
* New public lemma `isOpenPosMeasure_vol` (in `Estimates/Bernstein`).
* Theorem 9 is split into the private lemmas `bernsteinInequality_top` and `bernsteinInequality_of_ne_top`; the peak functions into `exists_polyFun_eq_eval_sq_dist` and `integral_sq_le_of_decay`.
