# M04 `Hilbert/Sampling` (Theorem 1)
Let `S⊂M` be compact with `μ(Sᶜ)=0`, `|φ|≤c₀` on `S`, `‖x‖≤R` on `S`. Then for all `k` and `f≥0`: `e^{-c₀}∫f dν_k≤∫f dν_{k+1}≤e^{c₀}∫f dν_k`.
`K_k(a,a)>0` for every `a∈M`: the constant `1∈H_k`.
**Number of points.** For an orthonormal basis `e_i` of `H_k`: `Σ_{a∈Λ_k}1=Σ_aΣ_ie_i(a)²/K_k(a,a)≤C Σ_i‖e_i‖²=CN_k`.
**Weights.** NOTEBOOK: in the paper the points are `Λ_k` and the moderate growth is used to pass from degree `k` to `k+1`; it is assumed only on `supp μ`, but the points `λ` may be outside. We avoid the problem with the points of `Λ_{k+1}`, `k≥1`.
Let `v_a=K_k(a,·)/√K_{k+1}(a,a)`, `a∈Λ_{k+1}`. For `f∈H_k⊂H_{k+1}`: `⟨f,v_a⟩_{ν_k}=f(a)/√K_{k+1}(a,a)`, so by (1.1) in degree `k+1`, `Σ⟨f,v_a⟩²≥C⁻¹∫f²dν_{k+1}≥C⁻¹e^{-c₀}‖f‖²_{ν_k}`. `exists_dual_frame` gives `g_a`, `c_a=⟨v_a,g_a⟩∈[0,1]`, `‖g_a‖²≤C'`.
*Second marginal*: `Σ_av_a(x)g_a(x)=K_k(x,x)`: put `f=K_k(x,·)` in the reconstruction and evaluate at `x`: `K_k(x,x)=Σ_a⟨K_k(x,·),v_a⟩g_a(x)=Σ_av_a(x)g_a(x)`.
*Transport*: `Σ_a∫|a-x|²v_a(x)²dν_k(x)=∫Σ_iΣ_a((a_i-x_i)K_k(a,x))²/K_{k+1}(a,a)dν_k(x)`. For fixed `x`, `y↦(y_i-x_i)K_k(y,x)∈H_{k+1}`; upper inequality (1.1) in degree `k+1`:
`≤C∬|y-x|²K_k(y,x)²dν_{k+1}(y)dν_k(x)≤Ce^{c₀}·2mR²(N_k-N_{k-1})≤C'N_k/k` (`integral_dist_sq_mul_sq_le`, `exists_dimPoly_succ_sub_le`). And `Σ_a‖g_a‖²≤C'#Λ_{k+1}≤C''N_{k+1}≤C'''N_k` (quotient bounded).
`abs_sum_sub_integral_le` with `X=M`: error `≤L(C N_k/k·CN_k)^{1/2}`; divide by `N_k`: `≤CL/√k`.
**Theorem 1.** `M` is closed in `ℝᵐ`, so proper. By `liminfGE_of_lipschitz` take `f≥0` Lipschitz with compact support. `N_k⁻¹Σ_{Λ_{k+1}}f(a)≥N_k⁻¹Σc_af(a)≥N_k⁻¹∫fB_kdμ-CL/√k→∫f dμeq` (`BergmanConvergence`). And `N_{k+1}⁻¹Σ_{Λ_{k+1}}f=(N_k/N_{k+1})·N_k⁻¹Σ_{Λ_{k+1}}f` with
`N_k/N_{k+1}→1`. So the liminf along `k+1` is `≥∫f dμeq`; shift the index (`Filter.liminf_nat_add`). Pass between `ℝ` and `ℝ≥0∞` with `ENNReal.ofReal`.

## Implementation notes
* The written proof is followed. `M = ∅` is treated apart (constant `0`).
* The bound `N_{k+1} ≤ C N_k` comes from the convergence `N_{k+1} / N_k → 1` (a convergent sequence is bounded).
* The comparison of the norms of degree `k` and `k + 1` in the sampling inequalities is the private lemma `sampling_succ`.
