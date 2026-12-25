# Notebook: R. J. Berman, J. Ortega-Cerdà, *Sampling of real multivariate polynomials and pluripotential theory*

Pages are those of the printed version (Amer. J. Math. 140 (2018), 789–820), which is the authoritative source. The TeX file (`sampling_real16.tex`) has the same mathematics; section 5 lists where it differs.
The main theorems are correct with the readings of items 1–3. The names in parentheses are those of the Lean declarations.

## 1. Mistakes, gaps and points that need a precision

1. **Theorem 3, p. 793, and Theorem 11, p. 807: the meaning of "algebraic".** On p. 791 a variety is "cut out by a finite number of polynomials". With this meaning Theorem 3 is false: the bounded component `M` of the cubic `y² = x³ - x` is a smooth compact curve, it satisfies the Bernstein inequality and has uniformly separated sampling families,
   but every polynomial that vanishes on `M` vanishes on the whole cubic (`not_isAlgebraicSet_oval`, `hasAlgebraicDimLE_oval`). The proof shows that `dim P_k(M) = O(kⁿ)`, that is, that `M` is contained in an algebraic set of the same dimension `n`. *Fix*: this is the right meaning of "algebraic" in both theorems (`HasAlgebraicDimLE`). All the results of Section 2 hold with it.
2. **Theorem 1, proof, p. 815: the use of the moderate growth.** "`B_{k+1} ≃ B_k` in `M`" is used at the points `λ ∈ Λ_k`, but (2.2) is assumed only on the support of `μ`, and the points of a sampling sequence can be outside. *Fix, which also removes the hypothesis (2.2)*: compare the space `H_k` with the points of `Λ_{k+1}`; that is, use the frame
   `K_k(λ,·)/√K_{k+1}(λ,λ)`, `λ ∈ Λ_{k+1}`, of `H_k`. The function `y ↦ (y_i - x_i) K_k(y, x)` has degree `k+1`, so the sampling inequality in degree `k+1` applies to it, and `N_{k+1}/N_k → 1` (`IsSampling.exists_weights`, `theorem1`). So Theorem 1 holds without the moderate growth.
3. **Theorem 5, p. 794.** The statement has "an affine real algebraic variety equipped with the Lebesgue measure", but the proof uses Propositions 13 and 15, which are for smooth compact `M`. *Fix*: assume it (`theorem5`). In fact the theorem holds for every weighted measure with the Bernstein–Markov property, without these propositions (`theorem5_general`): split the dual basis pairing
   with the orthogonal decomposition `H_k = H_{k-1} ⊕ W_k`; the part in `W_k` is negligible because `dim W_k = O(N_k/k)`.
4. **Proposition 16, p. 810, and Theorem 3 for all `q`: interpolation.** The inequality `∫|p|^q ≤ C k⁻ⁿ ∑|p(λ)|^q` is proved for `q = 1` and `q = ∞`, and "by interpolation" for the other `q`. It is an estimate for the inverse of the restriction operator, which is defined only on a subspace of `ℓ^q`, so the interpolation theorem does not apply directly.
   *Fix*: the proof for `q = 1` works for each `q` with constants of the form `C^q`, and then `ε₀` does not depend on `q` (`proposition16`).
5. **The definition of `ε`-net, p. 807 and p. 809.** The constant `C_M` must be fixed before `ε`: in Proposition 16, `ε₀` depends on it.
6. **Lemma 8, p. 803: the neighbourhood `U_k`.** The set of all points of `X` with `|y| ≤ 1/k` need not be a small neighbourhood of `M`, not even bounded, because `X` can approach `ℝᵐ` at infinity (example: `w²(1+z⁴) = 1-z²`, where `w ~ ±i/z` for real `z → ±∞`). *Fix*: `U_k = {z ∈ X : d(z, M) < 1/k}`, as in the proof of Theorem 9 (`lemma8`). With it the inequality holds for all polynomials, whatever their degree.
7. **Section 3.4, p. 819: the zeros of the orthogonal polynomials.** They are contained in the convex hull of the support of `μ`, not in the support: for `μ` symmetric on `[-2,-1] ∪ [1,2]`, the polynomial of degree one is `x`. Also, the points must be the `k+1` zeros of `q_{k+1}`, the orthogonal polynomial of degree `k+1` (printed: "the set of `k+1` zeros of `q_k`", "`q_{k+1}` is the `k`th orthogonal polynomial").
   (`IsOrthogonalSeq.card_roots`.)
8. **Theorem 1, proof, p. 813.** The constants satisfy `0 ≤ c_λ ≤ 1`, not `c_λ < 1` (for an orthonormal basis they are `1`). This is what the claim of p. 814 proves, and it is enough.
9. **Theorem 4, p. 817–818.** The upper bound for the ball is written only for `n = 2`. In all dimensions: the space spanned by `ρʲ Y(ω)`, `j ≤ k`, `Y` a polynomial of degree `≤ k` on the sphere; the kernel of the sphere is constant by invariance, of size `k^{n-1}`. For the points with `|x| ≤ 1/2` one compares with a cube centred at `x`.
10. **(1.5) and `n`.** Theorem 4 needs `n ≥ 1`; the bound `k/√d` holds up to the end points only in the form `min(k/√d, k²)`. The estimates of the Christoffel function of the interval, quoted from Nevai, are proved (`exists_sq_eval_le_interval`, `exists_peak_interval`).

11. **Theorem 9, p. 803.** "The others follow by interpolation": the operator `p ↦ ∇ₜp` is defined only on polynomials, so interpolation between `q = 1` and `q = ∞` is not immediate. The proof for `q = 1` works for all `q` (`theorem9`).
12. **Theorem 4, p. 817, lower bound.** `B_Q ≃ ∏ B_I(x_i)` is the kernel of the polynomials of degree `≤ k` in each variable, a space larger than the one of total degree `≤ k`. For a lower bound one must take degree `⌊k/n⌋` in each variable (`exists_peak_cube`).
13. **(1.8), p. 795 and p. 813.** The theorem of Berman, Boucksom and Witt Nyström is stated in [2] for compact complex manifolds, and it is used here on the projective closure of `X`, which can be singular or reducible (two disjoint circles in Theorem 2). The extension (resolution of singularities; the components) is not discussed. *The statement is true in the generality used in the paper*, and it is proved here (`bermanBoucksomWittNystrom`, `blueprint/M18_Varieties.md`), in another way than in [2] and without resolution of singularities: item 2.8. For the convex domains of Theorem 4 there is a simpler proof (`IsSmoothConvexDomain.bermanBoucksomWittNystrom`, `blueprint/M17_ConvexEquilibrium.md`).
14. **Proposition 7.** "`M` is non-pluripolar and regular" is used only near `M`. We prove (2.3) and the local uniform boundedness of the envelope in a neighbourhood of `M` (`proposition7`), and (2.4) from (1.4) and (1.8) (`exists_equilibrium_bounds`). The regularity on all of `X` (`v^* = v`) is not formalized.

## 2. What is proved in another way, and why

1. **Theorem 10 (tube estimate).** The paper uses the exhaustion of Guillemin and Stenzel and Demailly's theorems on the Monge–Ampère measures of pseudospheres, which are far from Mathlib. We use holomorphic charts and Bernstein's inequality `‖T(· + iy)‖_q ≤ e^{N|y|}‖T‖_q` for trigonometric polynomials, one variable at a time, after a truncation of the Taylor series. It gives all `1 ≤ q ≤ ∞` with constants `C^q`.
2. **Bernstein–Walsh estimate near `M`, and (2.7).** The paper quotes Sadullaev and Brudnyi. We prove `sup_{near M}|p| ≤ C^k ∫_M |p|`: by a dimension count, `p` in a chart satisfies an algebraic relation of degree `O(k)`, so it takes each value `O(k)` times in a disc; Cartan's identity and Jensen's formula bound its growth.
3. **Lower bound in (1.4).** The paper modifies `sinc²(kz)` with Hörmander's theorem on a resolution of singularities of the closure of `X`. We use the polynomials `Q(|y-x|²/R²)`, where `Q` is made of Jackson's kernel. This is elementary and does not need that `M` is algebraic.
4. **Analytic charts.** A smooth submanifold contained in an algebraic set of the same dimension is analytic. The paper uses the complexification of `M` without comment; it is clear for a nonsingular variety, but it needs a proof with the meaning of item 1.1 (`analyticOnNhd_of_relation`).
5. **Sections 2.4 and 2.5.** All the consequences of Theorem 10 (Theorem 9, Proposition 12, Corollary 13, Propositions 14–16) are obtained from one statement, the existence of a majorant `S` of `|p|^q` on `M` with `∫S ≤ C^q∫|p|^q` (`exists_isMajorant`), instead of integrating each time over the complexification.
6. **Proposition 7.** Upper bound: the paper uses the convexity of `sup v_M` on the levels of the Guillemin–Stenzel distance. We approximate the functions of the Lelong class by polynomials (Siciak), with Hörmander's theorem on `ℂᵐ`, and apply item 2.2 and the maximum principle in a half disc. Lower bound: an explicit function instead of the glueing at `|z| = 2`.
7. **Theorem 1.** No Wasserstein distance is defined: the transport plan of the paper is used to estimate `∫f dσ_k - ∫f dβ_k` for Lipschitz `f`, which is all that is needed.
8. **(1.8), the theorem of Berman, Boucksom and Witt Nyström.** The proof in [2] uses Bedford–Taylor theory, the energy functional and the differentiability of the energy of the envelope, on compact complex manifolds. Ours uses Monge–Ampère measures only of smooth functions. Common to both: `L_k = -(kN_k)⁻¹ log det` of the Gram matrices, its concavity, and the local upper bound of the Bergman function for smooth weights.
   New points: (a) `X` is treated as a branched covering of `ℂⁿ`; the unramified part is enough, because the Bergman measures are uniformly tight there (estimate for the multiples of `D^j`, `D` the discriminant, and a dimension count); (b) the envelope may be discontinuous: if `v_j` increases to the envelope `V` almost everywhere, then `∫(V - v_j) MA(v_j) → 0`, because `L_k` is monotone and bounded and `det H((u+v)/2) ≥ 2⁻ⁿ det H(v)`; (c) the auxiliary measure is the lift of Lebesgue measure plus `e^{-εk}μ`, so that no estimate at the singular points is needed.

## 3. Simplifications

1. Theorem 1 does not need the moderate growth (item 1.2).
2. In Theorem 11, cubes in charts can replace the net and the Poincaré inequality on `M`. The formalization does this, because the Poincaré inequality on small balls of a submanifold would have to be deduced from the one in charts.
3. In Proposition 12, the peak polynomials of item 2.3 can replace the normalized reproducing kernels and Bernstein's inequality. The formalization does this: the peak polynomials are needed anyway.
4. **Theorem 5 without Propositions 13 and 15.** The argument of item 1.3 (the decomposition `H_k = H_{k-1} ⊕ W_k`) is shorter than the one of the paper and holds for all weighted measures with the Bernstein–Markov property. The paper's argument is formalized for its statement (`theorem5`), the short one for the general statement (`theorem5_general`, `IsInterpolating.exists_abs_le`).
5. **The counting of points in balls.** Corollary 13, Propositions 14 and 16 and the existence of nets follow from one packing bound: a `δ`-separated set in a ball of radius `R` has at most `C((R+δ)/δ)ⁿ` points (`exists_card_le_of_separated`).
6. **Theorem 4, kernel of the sphere.** Its size needs only the bound `dim H_k(S^{n-1}) ≤ 2(k+1)^{n-1}`, which follows from the spanning family `x'^α x_n^ε`, `α_i ≤ k`, `ε ≤ 1`; no spherical harmonics (`exists_sq_le_sphere`).
7. **Section 3.4.** The equality `∑ f(x)²/K_k(x,x) = ∫f² dμ` on the zeros needs no orthonormal basis: `f - ∑ (f(x)/K_k(x,x)) K_k(x,·)` has degree `≤ k` and `k+1` zeros, so it is zero.
8. **Theorem 9.** The three cases of the Bernstein inequality (`q = 1`, `1 < q < ∞`, `q = ∞`) follow from one pointwise fact: a Lipschitz bound `L` of `p` near `y` bounds `|∇ₜp(y)|` by `2L`.

## 4. Misprints

1. p. 792, (1.3) and p. 794: `#N_k` must be `N_k` (it is a number).
2. p. 803: in "`∫_M|p_k|²dV_M ≤ C' k⁻ⁿ ∫_X |p_k|² e^{-kv_M^ε} dV_X`" the factor must be `kⁿ`, because `Vol(U_k) ≃ k⁻ⁿ`; so in "`B_k ≥ (kⁿ/C') B_{kv_M^ε}`" the factor must be `k⁻ⁿ/C'`, as in (ii), p. 800.
3. p. 803, proof of Lemma 8: "if we integrate over `x ∈ X`" must be `x ∈ M`.
4. p. 800: "set `φ := log|z|²` when `|z| > 2`" must be `ψ := log|z|²`.
5. p. 806: `u(R) ≤ (C + log‖p‖)k` must be `u(R) ≤ Ck + log‖p‖`.
6. p. 812, first formula, and p. 813: the sign. `½∬|K_k|²(f(x)-f(y))² = Tr T_{f²} - Tr T_f²`, as the claim says; printed: `Tr T_f² - Tr T_{f²}`.
7. p. 812, claim: in the triple integral `K(x,w) K(y,w) K(y,w) f(y) f(w)` one of the two factors `K(y,w)` must be `K(x,y)`. In the line below, `dim V_k = H_k(M) - O(k^{n-1})` must be `dim V_k = dim H_k(M) - O(k^{n-1})`.
8. p. 795: "integrating `B_k` with respect to `dV`" must be "with respect to `dμ`".
9. pp. 814–815: the kernels are normalized with `√B_k(λ)`; with a weight `φ` the norm is `√K_k(λ,λ)`, as in (1.1). p. 817: in the display, the denominator `K_k(x,x)` must be `K_k(λ,λ)`.
10. p. 809 and p. 817: "Proposition 13" is Corollary 13; p. 803: "Theorem 7" is Proposition 7.

## 5. Differences between the printed version and the TeX

Only wording, spelling, the acknowledgements and the format and order of the bibliography (the TeX has the entries [2]–[4], [11]–[12], [23]–[24], [25]–[26] in another order).
