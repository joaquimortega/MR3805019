# M18. The theorem of Berman, Boucksom and Witt Nyström on real algebraic varieties

Goal: `RealSampling.bermanBoucksomWittNystrom` (`RealSampling/Variety/Convergence.lean`), the statement `BermanBoucksomWittNystrom` for all n, M, μ, φ, K. It removes the hypothesis from `theorem1`, `theorem2_density`, `theorem5`, `theorem5_general`, `exists_equilibrium_bounds`.
The proof was checked line by line by an independent referee (`reviews/bbwnB_plan_check.md`: correct after repairs, which are in this text). Sections 1.1, 4.3-4.4, 5.1, 6.2 and 8.1 were rewritten afterwards, because the Lean proofs are shorter; they and section 11 were checked by a second referee (`reviews/bbwnB_final.md`). That report found a gap in 11(b); the text of section 11 is now the proof that is in the Lean files, and was not reviewed again.

| Section | Lean file | Main statements |
|---|---|---|
| 1.1, 10 | `Pluripotential/Variety/Noether` | `exists_linear_normalization_degree` (1.1(ii) and r = n are in `Variety/Algebra`) |
| 1.2, 1.3 | `Pluripotential/Variety/Elimination` | `exists_elimination` |
| 1.3, 1.4, 1.6 | `Pluripotential/Variety/{CoverDim,ChartNull,Algebra}` | `exists_isCover` (structure `IsCover` in `Defs`) |
| 1.5, 2 | `Pluripotential/Variety/Cover` | `IsCover.exists_isLift`, `IsSheets.liftDensity_eq`, `IsCover.isCompact_exhaustion_le`, `IsLift.ae_comp_chart`, `IsLift.setLIntegral_maDensity_comp_le` |
| 2 | `Pluripotential/Local` | `IsSmoothPshOn.comp`, `maDensity_comp`, `IsSmoothPshOn.exists_isSmoothPsh_eqOn` |
| 8.1 | `Pluripotential/LocalConvergence` | `exists_tendsto_integral_maDensity` |
| 3 | `Pluripotential/Variety/BernsteinWalsh` | `IsCover.le_add_log`, `IsCover.exists_sq_norm_polyEval_le` |
| 4 | `Pluripotential/Regularization`, `Pluripotential/Variety/Envelope` | `IsLocallyBoundedOn.exists_monotone_tendsto`, `IsHolChart.exists_antitone_tendsto` |
| 0 (G1), (G2) | `Pluripotential/Variety/Gram` | `logGramOn_le_add`, `logGramOn_sub_le`, `IsONBOn.setIntegral_bergmanOn_le` |
| 5 | `Pluripotential/Variety/Tightness` | `IsCover.exists_tightness` |
| 6.2 | `Pluripotential/Variety/Mass` | `IsCover.integral_liftDensity_le` |
| 6.1 | `Pluripotential/LocalBergman` | `exists_sq_norm_mul_exp_le`, `eventually_sq_norm_mul_exp_le` |
| 6.1, 6.3 | `Pluripotential/Variety/Bergman` | `IsCover.eventually_integral_bergmanOn_le`, `IsCover.eventually_le_integral_bergmanOn` |
| 7, 9 (S1)-(S4) | `Pluripotential/Variety/Comparison` | `IsCover.tendsto_integral_envelope_sub`, `IsCover.eventually_integral_sub_le` |
| 8.2-8.4, 9 | `Pluripotential/Variety/Convergence` | `tendsto_bergmanOn` |
| link with the paper | `RealSampling/Variety/Convergence` | `bermanBoucksomWittNystrom` |
| 11 | `Pluripotential/Variety/Existence`, `RealSampling/Variety/Existence` | `exists_isEquilibriumOn`, `exists_isEquilibriumMeasure`, `IsEquilibriumMeasure.eq_of_bernsteinMarkov` |

In Lean: ν_k is `refMeasure π lam μ c`, dV on the sheets is `lam` (`IsLift`), MA(u) has the density `liftDensity X π u` with respect to `lam`, 𝒞 is `smoothClass K φ`, V is `envelope K φ`.

# 0. Notation
ℓ(y) = log(1+|y|²) on ℂᵐ, ℓ_n the same on ℂⁿ; H(u) complex Hessian; c_n = n!/πⁿ; ma(u) = c_n det H(u) (`maDensity`), ∫_{ℂⁿ} ma(ℓ_n) = 1. "Smooth psh" = C^∞ with H ≥ 0.
M ⊂ ℝᵐ ⊂ ℂᵐ, J = complex polynomials that vanish on M (its elements are a+ib with a, b real polynomials that vanish on M), X = zeros of J = `complexification M`. H_k = polynomials of degree ≤ k restricted to X (equivalently to M), N_k = dim H_k = `dimPoly M k`.
K = supp μ, compact. V = `extremal K φ`, V* = `extremalReg K φ`. ν is the given equilibrium measure. We may assume that a regular chart exists (else `singular` gives ν = 0, against `ne_zero`), and that V is locally bounded on X (`locallyBounded`).
For a finite measure ρ on X, a weight ψ, and the space H_k with ‖p‖² = ∫|p|²e^{-kψ}dρ a norm: B_k^{ρ,ψ} = Σ|e_i|²e^{-kψ} (orthonormal basis), β_k^{ρ,ψ} = N_k⁻¹B_kρ, a probability measure. L_k(ρ,ψ) = -(kN_k)⁻¹ log det of the Gram matrix in a fixed basis of H_k.
(G1) ‖·‖² ≤ c‖·‖'² gives L_k ≥ L_k' - k⁻¹log c. (G2) L_k(ρ,ψ') - L_k(ρ,ψ) ≤ ∫(ψ'-ψ)dβ_k^{ρ,ψ}. Both as in case A, for an abstract finite dimensional space of functions.

# 1. Algebra: the good part X° of X
**1.1 Linear Noether normalization.** There is a linear change of coordinates of ℂᵐ, y = (x_1..x_r, y_{r+1}..y_m), such that J ∩ ℂ[x_1..x_r] = 0 and for i > r some f_i ∈ J depends only on the variables up to y_i, has total degree e_i and is monic of degree e_i in y_i.
M ≠ ∅, so J is proper. Induction on m: if J = 0, r = m. Otherwise take 0 ≠ f ∈ J of degree e, a direction a with f_e(a) ≠ 0 (leading form), and a as last axis; continue with J ∩ ℂ[first m-1 variables].
Consequences. (i) Every p of degree ≤ k is ≡ Σ_{α ∈ box} q_α(x)y^α mod J with α_i < e_i, deg q_α + |α| ≤ k. (ii) On X, |y| ≤ C(1+|x|). (iii) dim ℂ[x]_{≤k} ≤ N_k ≤ (∏e_i)·C(r+k,r). A chart gives n of the coordinates y_i that are local coordinates of a piece of X, so N_k ≥ C(n+k,n) and r ≥ n; `HasAlgebraicDimLE n M` gives N_k ≤ Ckⁿ and r ≤ n. So **r = n**. π : ℂᵐ → ℂⁿ, y ↦ x.
**1.2 Primitive element.** O = ℂ[x_1..x_n] ⊂ A = ℂ[y]/J, finite, A reduced; L = Frac O; A_L = A ⊗ L is a finite reduced L-algebra, so a finite product of fields L_i (Artinian and reduced), each generated by one element θ_i (characteristic 0). Adding constants of L we may assume that the normalized traces Tr(θ_i)/[L_i : L] are different numbers; then the minimal polynomials are different, hence pairwise coprime, so (θ_i)_i generates A_L; clear the denominator: there is a polynomial y_0 ∈ ℂ[y] with A_L = L[y_0]. d = dim_L A_L. Let P ∈ O[T] be its minimal polynomial with denominators cleared: degree d, squarefree over L because A_L is reduced, so aP + bP' = D_2 with 0 ≠ D_2 ∈ O. Also D_3 y_i ≡ Q_i(x,y_0) and D_4 P(x,y_0) ≡ 0 mod J.
D = product of D_2, D_3, D_4 and the leading coefficient of P; N = deg D; G = {z ∈ ℂⁿ : D(z) ≠ 0}; **X° = {y ∈ X : D(πy) ≠ 0}**.
**1.3 X° → G is a covering with d sheets.** For z ∈ G, T ↦ (z, Q_i(z,T)/D_3(z)) is a bijection from the d simple roots of P(z,·) to the points of X over z. [Into X: for f ∈ J divide f(x,Q/D_3) by P in O[1/D][T]; the remainder is of degree < d and 0 in A_L, so it is 0. Inverse: y_0; y_0(x,Q/D_3) - T is divisible by P in the same way.] The roots are locally holomorphic (implicit function theorem). So each z ∈ G has a ball b ⊂ G and holomorphic σ_1..σ_d : b → ℂᵐ, π∘σ_i = id, with X ∩ π⁻¹(b) the disjoint union of the σ_i(b), each open in X. Each σ_i is an `IsRegularChart`.
**1.4 Dimensions.** |N_k - d kⁿ/n!| ≤ Ck^{n-1} for k ≥ 1, and d ≥ 1. (In Lean the error is C·kⁿ/k for all k ≥ 1 and all n, also n = 0.) If j(N+1) ≤ k, the subspace F_j = D(π·)^j H_{k-j(N+1)} of H_k has codimension ≤ C(j+1)k^{n-1}.
Lower bound: y_0^i x^β, i < d, are independent on X° (a polynomial in T of degree < d with d roots). Upper bound for the restrictions to X°: for the finitely many α of the box, D^c y^α = Σ_{i<d} r_{α,i}(x)y_0^i on X°, so D^cH_k|_{X°} ⊂ ⊕_{i<d} y_0^i ℂ[x]_{≤k+c'}. Kernel: a p ∈ H_k that vanishes on X° is determined by its values on X ∩ {D∘π = 0}, and there Σq_αy^α depends only on q_α mod D: dimension ≤ #box·(C(n+k,n) - C(n+k-N,n)). On X° multiplication by D^j is injective, so dim F_j ≥ dim H_{k-j(N+1)}|_{X°}. d ≥ 1 because N_k ≥ C(n+k,n).
**1.5 Exhaustion.** s(y) = (N+1)ℓ(y) - log|D(πy)|² on X°. s ≥ ℓ - C, and {s ≤ A} is compact in X°.
**1.6 Null sets in charts.** Let F : W → X be a regular chart. Then {D∘π∘F = 0} is a Lebesgue null set of W, and outside it F is a section composed with the local biholomorphic map π∘F; so F⁻¹(null set of ν_X) is null. Proof: by 1.4, C(n+k,n) > dim(H_k restricted to X ∩ {D∘π = 0}) for large k, so for each I ⊂ {1..m} with n elements there is a polynomial R_I ≠ 0 in the y_i, i ∈ I, that vanishes on X ∩ {D∘π = 0}. Near each point of W some y_I∘F is a local biholomorphic map, and {D∘π∘F = 0} ⊂ (y_I∘F)⁻¹{R_I = 0}, null by the theorem for polynomials (`TauCeti/MeasureTheory/Measure/MvPolynomialZeroLocus.lean`).

# 2. The measure ν_X, sheets
ν_X = pull-back to X° of the measure (1+|x|²)^{-n-1}dV on G: ∫f dν_X = ∫_G Σ_{y ∈ X, πy = x} f(y) (1+|x|²)^{-n-1}dV(x). In Lean: finite or countable sum of images by local sections restricted to disjoint Borel sets. It is finite.
For u smooth psh on ℂᵐ (or on a neighbourhood of X°) and y ∈ X°, with σ the section through y: MA(u) is the measure on X° with density ma(u∘σ)(πy) with respect to dV(x). u∘σ is psh, because H(u∘σ) = σ'ᵀ H(u) σ̄'.

# 3. Bernstein-Walsh on X°
**Let v be smooth psh on ℂᵐ, v ≤ ℓ + C_v, and v ≤ B on X° ∩ π⁻¹(closed ball(a,r)). Then v(y) ≤ B + log⁺(|πy-a|²/r²) on X°.**
Otherwise it fails at some y_1 with |πy_1-a| > r. On Y = {y ∈ X° : |πy-a| ≥ r} put, with x = πy,
Φ_η = v - B - log(|x-a|²/r²) + η[log|D(x)|² + log(1+|x-a|²) - (N+3)log(|x-a|²/r²)].
Φ_η → -∞ when D(x) → 0 or x → ∞ (v - log|x|² is bounded above on X by 1.1(ii)), so Φ_η has a maximum on Y. On |x-a| = r it is ≤ Cη, and Φ_η(y_1) → a positive number when η → 0. So for small η the maximum is at y_2 with |x_2-a| > r. Along ζ ↦ a+ζ(x_2-a), lifted by the section through y_2, all terms have Laplacian ≥ 0 at ζ = 1, and that of log(1+|x-a|²) is > 0. At a maximum the Laplacian is ≤ 0: contradiction.
For a polynomial q of degree ≤ k, k ≥ 1 (k = 0 is trivial): apply it to k⁻¹log(|q|²+τ), τ → 0: |q|² ≤ M on X° ∩ π⁻¹(ball) gives |q|² ≤ M·C^k(1+|y|²)^k on X°.

# 4. The envelope
**4.1** 𝒞 = {v smooth psh on ℂᵐ, v ≤ ℓ + C_v, v ≥ ℓ - C_v', v < φ on K}. 𝒞 is convex. For u, v ∈ 𝒞 there is m ∈ 𝒞 with m ≥ max(u,v) (regularized maximum with a small parameter; K is compact). On X, V = sup of 𝒞: for u ∈ `lelongBelow` and δ > 0, smooth max(u, ℓ - C) - δ (`IsLelong.exists_smoothing`; on the compact K the smoothings are < φ in the end, by upper semicontinuity). So V is lower semicontinuous on X, hence Borel.
**4.2** V ≤ B on the compact X ∩ π⁻¹(closed unit ball), so by section 3, **V ≤ ℓ + C on X°**. Also V ≤ φ on K.
**4.3** There is an increasing sequence v_j ∈ 𝒞 with v_j → V at every point of X. (V is the supremum on X of a family of continuous functions, so of a countable subfamily: `exists_countable_lowerSemicontinuous_isLUB`; 𝒞 is directed.) Let F : W → X be a regular chart, u_j = v_j∘F, increasing, smooth psh, with limit P = V∘F, locally bounded. ρ_δ radial kernels, P∗ρ_δ is smooth, and it is psh as limit of u_j∗ρ_δ. u_j ≤ u_j∗ρ_δ, so P ≤ P∗ρ_δ; this is continuous, so **P ≤ P* ≤ P∗ρ_δ**, P* the usc regularization, which is V*∘F. At the Lebesgue points P∗ρ_δ → P: so P* = P a.e.
**4.4** On a ball b ⊂⊂ W the functions w_i = P∗ρ_{δ_i}, δ_i ↓ 0, are smooth psh and decrease to P* everywhere. Decreasing: c ↦ u_j∗ρ_{|c|}(z), c ∈ ℂ, is a radial function with the sub-mean value property, so it increases with |c| (maximum principle); j → ∞. Limit: P∗ρ_δ(z) ≤ sup of P on the ball(z,δ), whose limit is P*(z). (4.3 and 4.4 are as in Lean, `Regularization` and `Variety/Envelope`; shorter than the version checked by the referee, which regularized V*.)

# 5. Tightness
**5.1 Lemma.** Let E = X° ∩ π⁻¹(b_0), b_0 ⊂ G a closed ball. Let ρ be a finite measure on X, ψ a weight, C_1 with: ψ ≥ ℓ - C_1 on supp ρ, ρ(X) ≤ C_1, and |p|² ≤ e^{C_1k}‖p‖² on E for all p of degree ≤ k. Then for A ≥ 1 and k ≥ k_0(A): **β_k^{ρ,ψ}(X ∖ {s ≤ A}) ≤ C'/√A**, with C' and k_0 depending only on C_1 (and X, D, b_0).
Proof (as in Lean; simpler than the version with Jensen's inequality that the referee checked). 1 ≤ j, j(N+1) ≤ k, p = D^jq ∈ F_j, deg q ≤ k' = k-j(N+1). |D| ≥ c on b_0, so |q|² ≤ c^{-2j}e^{C_1k}‖p‖² on E, and by section 3 |q|² ≤ e^{Ck}(1+|y|²)^{k'}‖p‖² on X°. So |p|²e^{js}e^{-kψ} = |q|²(1+|y|²)^{j(N+1)}e^{-kψ} ≤ e^{C_2k}‖p‖² on X°, and p = 0 outside X°. Hence on X∖{s ≤ A}: |p|²e^{-kψ} ≤ e^{C_2k-jA}‖p‖², and its integral is ≤ τ‖p‖² with τ = C_1e^{C_2k-jA}. By `setIntegral_bergmanOn_le`, β_k(X∖{s ≤ A}) ≤ codim F_j/N_k + τ. Take j = ⌊k/((N+1)√A)⌋: the first term is O(1/√A) by 1.4, and for √A ≥ (N+1)(C_2+1) the second is ≤ C_1e^{A-k} ≤ 1/√A for k ≥ k_0(A). For smaller A the bound is trivial (total mass 1).
**5.2** It applies to (ν_k, v+th), ν_k = ν_X + c_kμ, 0 < c_k ≤ 1, v ∈ 𝒞, with C' depending only on an upper bound of v+th on a compact neighbourhood of E in X° and on C with v + th ≥ ℓ - C (sub-mean property in the charts). For v_1 ≤ v ≤ V, v_1 ∈ 𝒞 fixed, these bounds do not depend on v. (c_k > 0 is needed: a polynomial can vanish on X° and not on X; the form is definite by `nondegenerate`. The case (μ,φ) is not needed.)

# 6. Bergman measures of smooth weights on X°
ν_k = ν_X + c_kμ, 0 < c_k ≤ e^{-εk}. ψ smooth psh on ℂᵐ, ℓ - C ≤ ψ ≤ Λℓ + C, Λ ≥ 1. g_k(y) = N_k⁻¹B_k(y)(1+|πy|²)^{-n-1} on X°, the density with respect to dV(x) of the part of β_k that comes from ν_X; g = d⁻¹·(density of MA(ψ)).
**6.1 Local estimates** (as in case A, for the functions p∘σ on the ball b instead of polynomials on ℂⁿ; ν_k ≥ ν_X, and the density of ν_X is continuous and positive): B_k ≤ C_A kⁿ on {s ≤ A}, and limsup g_k(y) ≤ g(y) for every y ∈ X° (N_k ~ d kⁿ/n!).
**6.2 Total mass: ∫_{X°}MA(ψ) ≤ dΛⁿ.** For η > 0, T > 0: v = (Λ+η(N+1))ℓ_n∘π, w = ψ + η log|D∘π|² + T, m = v + θ(w-v), θ as in case A (θ = 0 on (-∞,-1], θ(τ) = τ on [1,∞), convex). On X°, w - v ≤ C + T + η log(|D|²/(1+|x|²)^N) - ηℓ_n(x) by 1.1(ii), so m = v outside a compact subset of X°. m is psh, and MA(m) = MA(ψ) where w - v > 1, because log|D∘π|² is pluriharmonic. **Stokes on X°**: if a = b on X° outside a compact subset of X°, then ∫_{X°}(MA(a)-MA(b)) = 0. Take a smooth partition of unity ρ_l on ℂᵐ near the compact set, subordinate to small balls that meet X in one sheet, and f_S = b + Σ_{l∈S}ρ_l(a-b). From f_S to f_{S∪{l}} the function changes only in a compact part of one sheet: after a cut-off this is ∫(ma(u)-ma(v)) = 0 in ℂⁿ (`integral_det_sub_eq_zero`). (As in Lean, `Variety/Mass`; the version checked by the referee moved the Hessian to the partition of unity.) And ∫MA(v) = d(Λ+η(N+1))ⁿ. T → ∞, then η → 0.
**6.3** Tightness (5.2), 6.1, 6.2 give: (a) ∫_{X°}(g_k-g)⁺ → 0. (b) For f Borel, ≥ 0 and bounded on X° ∪ K (ν_k charges only this set): limsup∫f dβ_k ≤ ∫_{X°}f g. [The part c_kμ: on {s ≤ A} at most c_kC_Akⁿμ(K)/N_k → 0; outside, tightness.] (c) For 0 ≤ f ≤ F Borel on X°: liminf∫f dβ_k ≥ ∫f g - F(Λⁿ-1). [∫_{X°}g_k → 1, because the mass of the part c_kμ tends to 0 as in (b); ∫g ≤ Λⁿ; ∫fg_k = F∫g_k - ∫(F-f)g_k.] (d) ∫_{s≤A}g ≥ 1 - C'/√A.

# 7. Increasing sequences
**Let v_j ∈ 𝒞 be increasing with v_j → V a.e. Then ∫_{X°}(V-v_j)MA(v_j) → 0.**
c_k = e^{-k}, L_k = L_k(ν_k,·). a_j = liminf_k (L_k(v_j)-L_k(v_1)) is increasing and bounded by sup(V-v_1) < ∞ (on X° by 4.2, on K because V ≤ φ). For l > j: liminf_k(L_k(v_l)-L_k(v_j)) ≤ a_l - a_j. With u = (v_j+v_l)/2 ≤ v_l: L_k(v_l)-L_k(v_j) ≥ L_k(u)-L_k(v_j) ≥ ½∫(v_l-v_j)dβ_k^{ν_k,u} by (G2) at u, and by 6.3(c), Λ = 1, the liminf of this is ≥ (2d)⁻¹∫(v_l-v_j)MA(u) ≥ (2^{n+1}d)⁻¹∫(v_l-v_j)MA(v_j). So ∫(v_l-v_j)MA(v_j) ≤ 2^{n+1}d(a_∞-a_j). l → ∞ (monotone convergence), then j → ∞. (In Lean, instead of liminf: a bounded increasing chain has only finitely many large steps.)

# 8. Local identification
**8.1 Lemma (only ℂⁿ).** b a ball in ℂⁿ, v_j ≤ w_i smooth psh on b, v_j increasing, w_i decreasing, |v_j|, |w_i| ≤ C, w_j - v_j → 0 a.e. Then for f ∈ C_c^∞(b): lim_j∫f ma(v_j) and lim_i∫f ma(w_i) exist and are equal.
Proof (as in Lean; shorter than the versions of the plan and of the referee: no interpolation, no derivative of the energy along f). *Gluing.* supp f ⊂ b_1 ⊂⊂ b, g(z) = Λ|z-z_0|² - C'' with g < -C-1 on b_1 and g > C+1 near ∂b. Replace v_j by g + θ(v_j-g), w_i the same: smooth psh on ℂⁿ, unchanged on b_1, = g outside a compact subset of b, still monotone and ordered.
*Energy.* For smooth a, b that are equal outside a compact set, E(a,b) = ∫₀¹∫(b-a)ma(a+τ(b-a))dVdτ. E(a,b)+E(b,c) = E(a,c): the 1-form u̇ ↦ ∫u̇ ma(u) is closed, by the symmetry ∫f tr(adj H(w)H(g)) = ∫g tr(adj H(w)H(f)). For psh a, b: E(a,b) ≤ ∫(b-a)ma(a), because ∫χ tr(adj H(w)H(χ)) ≤ 0 (from ∫tr(adj H(w)H(χ²)) = 0 and H(χ²)-2χH(χ) ≥ 0); and for a ≤ b, (n+1)⁻¹∫(b-a)ma(a) ≤ E(a,b), from det H((1-τ)a+τb) ≥ (1-τ)ⁿdet H(a).
*Key step.* Let q = R|z|² with q ± f psh. For a ≤ b psh: **|∫f ma(b) - ∫f ma(a)| ≤ E(a+q, b+q)**, because the left side is |c_n∫₀¹∫(b-a)tr(adj A·H(f))| with A = H(a+τ(b-a)), and |tr(adj A·H(f))| ≤ tr(adj A·H(q)) ≤ det(A+H(q)).
*Conclusion.* E(v_0+q, v_j+q) is increasing and bounded, so E(v_j+q, v_l+q) → 0 and ∫f ma(v_j) is a Cauchy sequence. For fixed j: |∫f ma(w_i) - ∫f ma(v_j)| ≤ E(v_j+q, w_i+q) ≤ ∫(w_i-v_j)ma(v_j+q) → ∫(lim v_l - v_j)ma(v_j+q) (i → ∞, a.e. convergence) ≤ (n+1)lim_lE(v_j+q, v_l+q), small for j large.
**8.2** Let F : W → X be any regular chart, f ∈ C_c^∞ on a small ball b of W. Then **∫f d(F⁻¹ν) = lim_j∫_b f ma(v_j∘F)dV** for the sequence of 4.3. By 8.1, 4.3, 4.4 and `isMongeAmpere` with Ω' = b and the sequence w_i.
In particular, with the sections σ_i and a partition of unity: ∫_{X°}f dν = lim_j∫_{X°}f MA(v_j) for f smooth with compact support in X°.
**8.3 ν(X°) ≥ d**: f = cut-off, 1 on {s ≤ A}: ν(X°) ≥ lim∫f MA(v_j) ≥ d(1-C'/√A) by 6.3(d), C' independent of j.
**8.4 ν(X∖X°) = 0.** By `singular` it is enough to see ν(F(b')∖X°) = 0 for small balls b' in regular charts (countably many are enough). (1.6 is used here, in the change of variables.) f as in 8.2, 0 ≤ f ≤ 1, f = 1 on b'; χ_A a cut-off of X° (a smooth function of s), 1 on {s ≤ A}; (1-χ_A)∘F, extended by 1 where D∘π∘F = 0, is smooth, because s∘F → ∞ there. ∫f(1-χ_A)dν = lim_j∫_b f(1-χ_A)ma(v_j∘F) ≤ limsup_j MA(v_j)(X°∩{s > A}) ≤ dC'/√A, by the change of variables for ma under biholomorphic maps, 6.2 (Λ = 1) and 6.3(d). A → ∞.

# 9. The end
Let g ∈ C_c^∞(ℝᵐ), |g| ≤ R. By `exists_isSmoothPsh_extension` of case A there is h smooth psh on ℂᵐ, h ≤ Bℓ+C, h+R ≥ 0, h = g on K, h ≥ g on ℝᵐ. 0 < t ≤ 1, ε > 0, ν_k = ν_X+e^{-εk}μ, v = v_j, ψ = v_j+th.
(S1) t∫h dβ_k^{μ,φ} ≥ L_k(μ,φ+th)-L_k(μ,φ): (G2).
(S2) L_k(μ,φ+th) ≥ L_k(ν_k,ψ)-ε: v_j ≤ φ on K and μ ≤ e^{εk}ν_k; (G1).
(S3) L_k(μ,φ) ≤ L_k(ν_k,V)+ε+o(1): Bernstein-Markov on K gives, by the definition of V, |p|² ≤ C_εe^{εk}‖p‖²_{μ,φ}e^{kV} on X (with P = C_εe^{εk}‖p‖², c = max_K e^{-kφ}: u = k⁻¹log((|p|²+τ)/(P+τc)) ∈ `lelongBelow`, so |p|²+τ ≤ (P+τc)e^{kV} on X; τ → 0); integrate against ν_k; (G1).
(S4) L_k(ν_k,V)-L_k(ν_k,v_j) ≤ ∫(V-v_j)dβ_k^{ν_k,v_j}, and L_k(ν_k,ψ)-L_k(ν_k,v_j) ≥ t∫h dβ_k^{ν_k,ψ}: (G2).
So ∫h dβ_k^{μ,φ} ≥ ∫h dβ_k^{ν_k,ψ} - t⁻¹∫(V-v_j)dβ_k^{ν_k,v_j} - (2ε+o(1))/t.
Let 0 ≤ χ ≤ 1 be a cut-off of X°, f = χ(h+R), F = max f. 6.3(c) with Λ = 1+tB, MA(ψ) ≥ MA(v_j), and 6.3(b):
liminf_k∫h dβ_k^{μ,φ} ≥ d⁻¹∫f MA(v_j) - R - F((1+tB)ⁿ-1) - (td)⁻¹∫(V-v_j)MA(v_j) - 2ε/t.
ε → 0; j → ∞ (section 7, 8.2); t → 0; χ ↑ 1: **liminf_k∫(g+R)dβ_k^{μ,φ} ≥ d⁻¹∫_{X°}(h+R)dν ≥ d⁻¹∫_{X°}(g+R)dν.**
g = 0, h = 0, R = 1: 1 ≥ ν(X°)/d, so with 8.3 ν(X°) = d. Then liminf∫g dβ_k ≥ d⁻¹∫g dν, the same for -g, so ∫g dβ_k → ∫g dν/ν(M) (8.4). With g supported off K: ν(M∖K) = 0. So for f ∈ C_c(M) only f|_K matters; extend it to ℝᵐ (Tietze) and approximate it uniformly on K by such g; both measures have mass 1. ∎

# 10. Tools
- **1.1 in Lean** (`Variety/Noether`): induction with functions on S, without quotient rings. Start with π = id and the generator 1. If q(πy) = 0 on S with q ≠ 0 of degree e (e ≥ 1, as S is not empty), take a direction a where the leading form of q is not 0, x = t·a + b(w): the relation expresses t^e by terms c(w)t^j, j < e, deg c + j ≤ e, so the products g·t^j, j < e, generate over ℂ[w] with the same control of degrees. It ends when there is no relation. Consequences: every p of degree ≤ k is Σq_j(x)g_j on S with deg q_j + deg g_j ≤ k; and (ii) of 1.1: write y_i^{c+1}, c = max deg g_j, in this form; |y| ≥ λ(1+|x|) with λ large is impossible. In 1.4 the box of monomials y^α is replaced by the g_j. (Finiteness alone, as in Tau Ceti's `exists_linear_normalization_units`, is not enough: on y = x² the projection to x is finite, but |y| is not ≤ C(1+|x|).)
- Mathlib: `IsArtinianRing.equivPi` (reduced Artinian = product of fields), `Field.exists_primitive_element`, `RingTheory/Etale/Field`. No primitive element for products of fields found: do it as in 1.2.
- Tau Ceti `Analysis/Complex/LeviForm/Basic`: `leviForm_log_norm_sq_eq_zero` (log|g|² is pluriharmonic where the holomorphic g is not 0), Levi forms of compositions; `Analysis/Complex/ImplicitFunction`. The Hessian of case A is already expressed with `TauCeti.leviForm`.

# 11. Existence and uniqueness of the equilibrium measure
**Existence** (as in Lean). Hypotheses of section 9 without ν: (μ, φ) with the Bernstein-Markov property, V locally bounded on X, X a covering in the sense of `IsCover`. v_j ∈ 𝒞 increasing with v_j → V on X. By 6.2 and 6.3(d), MA(v_j) has mass exactly d.
(a) *Limits in the charts.* Let F : W → X be a chart, Ω' ⊂ W open, w_i smooth psh on Ω' decreasing to V*∘F. For f ∈ C_c^∞ on a small ball in Ω', by 8.1, lim_i∫f ma(w_i) = lim_j∫f ma(v_j∘F). By a partition of unity the same holds for f ∈ C_c^∞(Ω'). For f continuous: uniform approximation by smooth functions with supports in a fixed compact set, on which the masses are bounded.
(b) *Comparison on ℂᵐ.* Let g ∈ C_c^∞(ℂᵐ), of any sign. There is h smooth psh of logarithmic growth, bounded below, with **h ≥ g on ℂᵐ and h = g on K**: w = g + Λ|Im z|², psh for Λ large, glued to Bℓ - A outside a large ball. (The h of section 9 is ≥ g only on ℝᵐ, which is not enough here, because it is not known yet that the limit measure lives there.) Section 9 with this h and with f = g + R, which is bounded, so that no cut-off is needed, gives liminf_k∫g dβ_k ≥ d⁻¹∫g MA(v_j) - o(1) as j → ∞; with g and -g: for each δ > 0, for j large and then k large, |d⁻¹∫g MA(v_j) - ∫g dβ_k^{μ,φ}| ≤ δ.
(c) The probability measures β_k^{μ,φ} are carried by the compact K; let β be a cluster point and **ν = dβ**. By (b), ∫g MA(v_j) → ∫g dν for g ∈ C_c^∞(ℂᵐ), hence for g ∈ C_c(ℂᵐ): MA(v_j) → ν weakly on ℂᵐ.
(d) *In a chart* F, for f ∈ C_c(W): ∫f ma(v_j∘F) = ∫(f∘F⁻¹)MA(v_j) by the change of variables (F⁻¹ of the bad points is a null set, 1.6), and this tends to ∫(f∘F⁻¹)dν (f∘F⁻¹ extends from F(W) to C_c(ℂᵐ)). With (a) this is `isMongeAmpere`.
(e) `singular`: ν(X∖X°) = 0 by the tightness 6.3(d), uniform in j, and the points of X° are in the sheets, which are charts.
**Uniqueness.** By section 9 every equilibrium measure is carried by K, has mass d, and ν/d is the weak limit of β_k^{μ,φ}, tested with the functions of C_c(ℂᵐ) (those of C_c(M) may be too few, because M need not be locally compact).
**Convex domains.** M = ℝⁿ, X = ℂⁿ, the chart id; V is locally bounded because K has interior points (`hasGrowthBound_of_interior` for the polynomials; for the functions of the Lelong class, `IsLelong.le_of_bernsteinWalsh`, or 1-dimensional discs through the interior of K); Bernstein-Markov: `IsSmoothConvexDomain.bernsteinMarkov`.
