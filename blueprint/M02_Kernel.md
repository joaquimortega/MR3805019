# M02 `Hilbert/Kernel`, `Hilbert/Transport`
**Setting.** `V` finite-dimensional, `V⊂L²(ν)` injectively. The form `⟨f,g⟩=∫fg dν` on `V` is an inner product. Give `V` a private `InnerProductSpace.Core` (or transport to `Lp ℝ 2 ν` through the injective linear map `f↦toLp f`; the second is easier: the image
is a finite-dimensional subspace, `stdOrthonormalBasis` gives the basis). `exists_isONB_sum`: an orthonormal basis of `V` and one of the orthogonal complement of `V` in `W`.

**Kernel.** `K(x,y)=Σe_i(x)e_i(y)`: `mem`, `reproducing` are direct (existence). *Any* kernel has this form: `K(x,·)∈V`, so `K(x,y)=Σ⟨K(x,·),e_i⟩e_i(y)=Σe_i(x)e_i(y)`. Uniqueness, symmetry, `integral_diag` (`Σ∫e_i²`), `integrable_diag` follow.
`diag_eq`: `f=K(x,·)` in `reproducing`. `sq_le`: Cauchy–Schwarz (`f(x)=⟨K(x,·),f⟩`, `‖K(x,·)‖²=K(x,x)`). `isGreatest_diag`: attained at `f=K(x,·)`, `K(x,x)²/K(x,x)`. `diag_le_mul`: `f=K(x,·)∈V⊂W`:
`K(x,x)²≤K'(x,x)∫f²dν'≤C K'(x,x)K(x,x)`; if `K(x,x)=0` the claim is `0≤CK'(x,x)`: so the statement has the hypothesis `0 ≤ C`.

**Dual frame (claim p. 814).** `T:V→V`, `Tf=Σ_a⟨f,v_a⟩v_a`, symmetric, `⟨Tf,f⟩≥A‖f‖²`, so invertible. `g_a=T⁻¹v_a`. For `f∈V`: `f=T T⁻¹f`, hence `f=T⁻¹Tf=Σ⟨f,v_a⟩g_a`. With `f=g_a`: `g_a=Σ_b⟨g_a,v_b⟩g_b`; multiply by `v_a`… as in the paper:
`⟨v_a,g_a⟩=⟨Tg_a,g_a⟩=Σ_b⟨g_a,v_b⟩²≥⟨g_a,v_a⟩²`, so `t=⟨v_a,g_a⟩` satisfies `t≥t²`, `0≤t≤1`. Norm: `A‖g_a‖²≤⟨Tg_a,g_a⟩=t≤1`.
In Lean `T` can be avoided: minimise? No: use `LinearMap.injective_iff_surjective` for `T` on `V`.

**Dual basis.** `F=span{v_a}`; the lower inequality makes `v_a` linearly independent, so there are `g_a∈F` with `⟨v_b,g_a⟩=δ_{ab}` (Riesz in the finite-dimensional `F`). `g_a=Σc_bv_b`, `‖g_a‖²=Σc_b⟨v_b,g_a⟩=c_a`, `Ac_a²≤A Σc_b²≤‖g_a‖²=c_a`, so `c_a≤1/A`.

**Transport (`abs_sum_sub_integral_le`).** The difference is `Σ_a∫(f(a)-f(x))v_a(x)g_a(x)dν`; `|f(a)-f(x)|≤L d(a,x)`; Cauchy–Schwarz in `L²(ν)` for each `a` and then for the sum: `≤L Σ_a A_a^{1/2}B_a^{1/2}≤L(AB)^{1/2}`. Integrability of `f v_a g_a`: `|f(x)|≤|f(a)|+L d(a,x)`.
This is the estimate of the "complex" Wasserstein distance in the paper; the dual form (Lipschitz functions) is all that is used, so no Wasserstein distance is defined.

**Weak limits.** `liminfGE_of_lipschitz`: `X` is proper; every continuous `f≥0` is the increasing limit of `f_j` Lipschitz with compact support: `f_j(x)=χ_j(x)·inf_y(min(f(y),j)+j d(x,y))`, `χ_j(x)=min(1,(j+1-d(x,x_0))^+)`: the infimum is `j`-Lipschitz, `≤j`, increasing in `j`, with limit `f`; `f_j` is `2j`-Lipschitz. (`Ω=univ` apart if `infDist · Ωᶜ` is used.) Then `∫f_jdσ₀≤liminf∫f_jdσ_k≤liminf∫f dσ_k` and monotone
convergence. Measures of open sets: `1_Ω` is the increasing limit of continuous functions (`thickenedIndicator` of the complement, or the same argument with `f=1_Ω` lower semicontinuous). `frontier`: `Ω⊂int Ω∪∂Ω`.
`limsupLE_of_lipschitz`: for bounded `f≤B`, `f_j(x)=sup_y(f(y)-j d(x,y))` is `j`-Lipschitz, `≤B`, decreasing to `f`; `limsup∫f dσ_k≤limsup∫f_jdσ_k≤∫f_jdσ₀→∫f dσ₀` (dominated convergence, `σ₀` probability). `frontier`: `thickenedIndicator` of the closure.

## Implementation notes
* The inner product space is the image of `V` in `Lp ℝ 2 ν` (`IsL2Space.Model`, private).
* SIMPLIFICATION. `liminfGE_of_lipschitz` uses `f_j(x) = min (g_j x) (j - d(x,x₀))⁺`, where
  `g_j x = inf_y (min(f y, j) + j d(x,y))`, instead of the product with a cut-off.
* The dual frame and dual basis are first proved in an abstract finite-dimensional inner product
  space (`dual_frame_aux`, `dual_basis_aux`); the dual basis comes from the Gram map.
* After the implementation the unused hypothesis `hV` was removed from `IsKernel.eq_sum` and `IsKernel.diag_le_mul`, and the instances of the section `Weak` are assumed only where they are used.
* `memLp_of_continuous_of_compl` and `integrable_of_continuous_of_compl` are in `Hilbert/Kernel`, with `IsKernel.div_const_mem` (the normalized kernels belong to `V`).
* `Hilbert/Transport` has the Cauchy–Schwarz inequality for finite families `abs_sum_integral_mul_le` and the integral against a counting measure `lintegral_countingMeasure_ofReal`.
