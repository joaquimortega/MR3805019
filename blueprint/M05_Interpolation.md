# M05 `Hilbert/Interpolation` (Theorem 5)
`κ_a=K_k(a,·)/√K_k(a,a)`, `a∈Λ_k`. Facts as in M04: `K_k(a,a)>0`.
**`card_le`.** The lower inequality makes the `κ_a∈H_k` linearly independent.
**(3.2) (`exists_sum_le`).** Duality: for `f∈H_k`, `c_a=f(a)/√K(a,a)=⟨f,κ_a⟩`: `Σc_a²=⟨f,Σc_aκ_a⟩≤‖f‖(CΣc_a²)^{1/2}`.
**Common part.** `exists_dual_basis` gives `g_a∈F=span κ_a`, `⟨κ_b,g_a⟩=δ_{ab}`, `‖g_a‖²≤C`. `κ(x)=Σ_aκ_a(x)g_a(x)` is the diagonal of the kernel of `F` (`g_a` is the dual basis: for `f∈F`, `f=Σ_a⟨f,g_a⟩κ_a`; with `f=` kernel of `F` at `x`), so `0≤κ(x)≤K_k(x,x)` by `diag_le_mul` with `F≤H_k`, `C=1`.
First marginal: `⟨κ_a,g_a⟩=1`. So the difference in the statement is `N_k⁻¹Σ_a∫(f(a)-f(x))κ_a(x)g_a(x)dν_k(x)`.
**`exists_abs_le_of_bessel` (the paper).** As in M04: `Σ_a∫|a-x|²κ_a²≤C∬|y-x|²K_k(y,x)²dν_k dν_k≤C'N_k/k`, where the hypothesis is used for `y↦(y_i-x_i)K_k(y,x)∈H_{k+1}`; and `Σ‖g_a‖²≤CN_k`.
**`exists_abs_le` (all weighted measures).** `k≥2`. Let `K'` be the kernel of `H_{k-1}` in `L²(ν_k)`, `W` the orthogonal complement of `H_{k-1}` in `H_k`, `κ_a=α_a+β_a`, `α_a=K'(a,·)/√K_k(a,a)∈H_{k-1}` the projection of `κ_a` (`⟨f,κ_a⟩=f(a)/√K_k(a,a)` for `f∈H_{k-1}`), `β_a∈W`.
 * `Σ_a‖β_a‖²=Σ_aΣ_{w}⟨κ_a,w⟩²≤C dim W=C(N_k-N_{k-1})≤C'N_k/k`, `w` an orthonormal basis of `W`, by (3.2).
 * `Σ_a∫|a-x|²α_a(x)²dν_k=∫Σ_iΣ_a((a_i-x_i)K'(a,x))²/K_k(a,a)`; now `(y_i-x_i)K'(y,x)∈H_k`, so (3.2) gives `≤C∬|y-x|²K'(y,x)²dν_kdν_k≤C(N_{k-1}-N_{k-2})≤C'N_k/k` (`integral_dist_sq_mul_sq_le` for the measure `ν_k` and degree `k-1`).
 * `|Σ_a∫(f(a)-f(x))α_ag_a|≤L(…)^{1/2}(CN_k)^{1/2}`, `|Σ_a∫(f(a)-f(x))β_ag_a|≤2B(Σ‖β_a‖²)^{1/2}(CN_k)^{1/2}`. Divide by `N_k`.
(If `M=∅` both sides are `0`; choose all the constants `≥0`.)
**Theorem 5 (`limsupLE_of_abs_le`).** (`C` may be replaced by `max C 0`.) By `limsupLE_of_lipschitz` take `0≤f≤B` Lipschitz. `N_k⁻¹Σf(a)≤N_k⁻¹∫fκ dν_k+C(L+B)/√k≤N_k⁻¹∫fB_kdμ+C(L+B)/√k`. `f` has no compact support but the measures live on the compact `S`: replace `f` by `fη`, `η` a cut-off equal to `1` on a neighbourhood of `S`;
`∫f dμeq≥∫fη dμeq`. So the limsup is `≤∫fη dμeq≤∫f dμeq`.

## Implementation notes
* SIMPLIFICATION: `‖β_a‖²` is computed directly from the reproducing property, `‖β_a‖² = (K_k(a,a) - K'(a,a)) / K_k(a,a)`, and then expanded in the
  orthonormal basis of `H_k` adapted to `H_{k-1}`; no projection on the orthogonal complement is needed.
* The dual basis, the identity `κ = ` diagonal of the kernel of `span κ_a`, `0 ≤ κ ≤ K_k` and `∑ ‖g_a‖² ≤ C N_k` are in `IsInterpolating.exists_dual`, used by both estimates.
* The steps of `exists_abs_le` are private lemmas: `sum_integral_sq_kernel_sub_le` (the orthogonal part), `integral_dist_sq_mul_sq_le_half` (off-diagonal estimate in degree `k - 1`), `sum_sub_integral_split` (splitting of the error), `abs_sum_integral_sub_mul_le` (error term), `mul_abs_add_le` (final addition).
* The cut-off in `limsupLE_of_abs_le` is Urysohn's lemma (`exists_continuous_one_zero_of_isCompact`), not an explicit function of the norm.
