# M03 `Hilbert/OffDiagonal` (Theorem 17)
**Trace formula.** With `K(x,y)=Σ_ie_i(x)e_i(y)`: `∬f(x)²K(x,y)²=∫f(x)²K(x,x)dν(x)=Σ_i∫f²e_i²` (by `diag_eq`), the same for `f(y)²` (symmetry of `K`), and `∬f(x)f(y)K(x,y)²=Σ_{i,j}∬f(x)f(y)e_i(x)e_i(y)e_j(x)e_j(y)=Σ_{ij}(∫fe_ie_j)²`.
Everything is a finite sum of products of integrals, so Fubini is trivial (`integral_mul_const`, `integral_finsetSum`): expand `(f(x)-f(y))²K²` and integrate in `y` first. This is the claim of p. 812 with traces written in a basis: `Tr T_{f²}=Σ⟨f²e_i,e_i⟩`, `Tr T_f²=Σ_{ij}⟨fe_i,e_j⟩²`.
**Estimate.** Take the basis of `V` adapted to `W` (`exists_isONB_sum`). For `e_i∈W`, `fe_i∈V`, so `Σ_j⟨fe_i,e_j⟩²=‖fe_i‖²=∫f²e_i²`: the contribution is `0`. For the other `dim V-dim W` indices: `0≤∫f²e_i²≤B²`, and the subtracted sum is `≥0`. Total `≤2B²(dim V-dim W)`.
**`integral_dist_sq_mul_sq_le`.** `|x-y|²=Σ_i(x_i-y_i)²`; use the estimate with `f=x_i`, `V=H_{k+1}`, `W=H_k`, `B=R`.
**Theorem 17.** `S` is compact, so `‖x‖≤R` on `S`; `k=j+1`; `HasAlgebraicDimLE.exists_dimPoly_succ_sub_le` gives `N_k-N_{k-1}≤Ck^n/k`. (`μ_k` is any sequence of finite non-degenerate measures on a fixed compact set; the kernel is unique.)
**`IsWeightedMeasure.isL2Space`.** The density `e^{-kφ}` is continuous and positive; polynomials are bounded on the compact set of full measure, so they are in `L²`. A.e. zero for `ν_k` iff a.e. zero for `μ` (`withDensity_absolutelyContinuous'`), then `nondegenerate`.

## Implementation notes
* The written proof is followed. Fubini and `[SFinite ν]` are not needed (rv2, F7).
* `OffDiagonal.lean` also contains the facts shared by M04 and M05: `IsWeightedMeasure.exists_isCompact_bounds`, `IsPolyKernel.diag_pos`,
  `sum_integral_dist_sq_mul_le` (the first marginal of both transport plans) and `inv_mul_sqrt_mul_le`.
* Also shared by M04 and M05: `integral_dist_sq_mul_sq_le_div` (the estimate in degree `k` in terms of `N_k / k`) and `sum_integral_dist_sq_mul_div_sqrt_le` (first marginal for normalized kernels).
