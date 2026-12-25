VERDICT: CORRECT AFTER REPAIRS (the route and all the main steps are correct; the repairs are local, none changes the structure)

# Independent check of `workers/reports/BBWN-B-plan.md` (proof on paper of `BermanBoucksomWittNystrom`)

Checked against `RealSampling/Equilibrium.lean`, `RealSampling/Defs.lean`, the statements (not the proofs) of `Pluripotential/*.lean`, `IsLelong.exists_smoothing`, `hasAlgebraicDimLE_iff`.
"Full" = I rewrote the proof and checked every inequality and sign by hand. "Believed" = standard, not rewritten.

## 1. Table

| Item | Verdict | Remark |
|---|---|---|
| 0 notation, (G1), (G2) | correct (full) | no Nullstellensatz: p ∈ J iff p = 0 on M iff p = 0 on X. The norm on H_k is definite only if c_k > 0 (P3) |
| 1.1 Noether | correct (full) | needs M ≠ ∅ (J proper), so e_i ≥ 1. `hasAlgebraicDimLE_iff` is exactly N_k ≤ Ckⁿ |
| r = n | correct (full) | kⁿ/n! ≤ N_k ≤ C k^r gives r ≥ n; k^r/r! ≤ N_k ≤ Ckⁿ gives r ≤ n |
| 1.2 primitive element | correct (full) | right for reducible X; the lower dimensional components are O-torsion and die in A_L |
| 1.3 roots and points | correct (full) | both directions checked, d simple roots |
| 1.4 dimensions | correct (full) | uniform in j, k; n = 0 and small k need one word (P8) |
| 1.5 exhaustion | correct (full) | X° is closed in {D∘π ≠ 0}, {s ≤ A} is compact |
| 2 ν_X, MA(u) | correct (full) | |
| 3 Bernstein-Walsh | correct (full) | all signs right; k = 0 is separate (P6) |
| 4.1 V = sup 𝒞, lsc | correct (full) | after the subtraction of δ the smoothing is ≥ u - δ, so the direction is right |
| 4.2 | correct (full) | |
| 4.3 sequence, V* | correct (full) | uses the null set of 8.2, which must come before (P5) |
| 4.4 | correct (full) | i ≥ i_0 |
| 5.1 tightness | correct (full) | best new idea of the text; checked also for μ on lower dimensional components |
| 5.2 | repair | c_k = 0 and "do not depend on v" are wrong as stated (P3) |
| 6.1 | correct | local version believed: the proof of case A works for holomorphic functions on a ball, but must be done again |
| 6.2 total mass, Stokes | correct (full) | |
| 6.3 (a)-(d) | correct (full), definition to repair | g_k is not the density of β_k (P4); (b) must allow f bounded only on X° ∪ K (P7) |
| 7 increasing sequences | **correct (full)** | I could not refute it; reason and examples in section 3 |
| 8.1 local lemma | correct, one quotation wrong | "weak continuity of case A" does not apply (P1); shorter proof in 4.1 |
| 8.2, 8.3, 8.4 | correct (full) | small additions (P5, P9) |
| 9 (S1)-(S4), limits | correct (full) | all signs and the order ε, j, t, χ are right |
| 9 last lines | repair | ν(M∖K) = 0 is missing; ν(X°) ≤ d is not proved by "g constant near K" (P2) |
| Degenerate cases | correct | section 5 |
| 10, 11 | reasonable | section 6 |

## 2. Problems, by gravity

**P1 (8.1, wrong quotation).** |∫f ma(u+q_τ) - ∫f ma(u+q_0)| ≤ C_f|τ| "by weak continuity of case A": `exists_abs_integral_maDensity_sub_le` needs `HasLogGrowth L` for both functions, but ũ = g outside a compact set and g = Λ|z-z_0|² - C'' has quadratic growth. The alternative "or the local mass bound" is not proved.
Repair A: c_n|∫f tr(adj H(u+q_σ)H(f))| ≤ C∫_b ma(u+q_σ+|z|²) = C∫_b ma(g+q_σ+|z|²), by `integral_det_sub_eq_zero` (u = g outside a compact subset of b). This does not depend on u.
Repair B (better, removes the estimate): 4.1 below.

**P2 (end of section 9, two missing sentences).**
(a) A test function f of `BergmanConvergence` is in C_c(M), M not closed in ℝᵐ in general. "Uniform approximation on K" needs that ν is carried by K, which is not said. It follows from what is proved: for g ∈ C_c^∞(ℝᵐ∖K), 0 = lim∫g dβ_k = d⁻¹∫g dν, so ν(M∖K) = 0. Then f|_K extends to ℝᵐ (Tietze) and is a uniform limit on K of functions g; both measures have mass 1.
(b) For g = 1 near K the inequality gives 2 ≥ d⁻¹∫_{X°}(g+1)dν, not ν(X°) ≤ d. Take **g = 0, R = 1** (h = 0): 1 ≥ ν(X°)/d at once.

**P3 (5.2).** (a) "0 ≤ c_k ≤ 1": for c_k = 0 the form is not definite when X has components of lower dimension (a polynomial can vanish on X° and not on X). Write 0 < c_k ≤ 1; definiteness comes from `nondegenerate`. (b) "For v ≤ V these bounds do not depend on v": the upper bound does not, but the lower bound ψ ≥ ℓ - C_1 does. Write v_1 ≤ v ≤ V with v_1 ∈ 𝒞 fixed. This is what 8.3 and 8.4 use (C' independent of j), and it is true there.

**P4 (6).** β_k^{ν_k,ψ} has no density with respect to dV(x): μ can be singular or have atoms. Define g_k(y) = N_k⁻¹B_k(y)(1+|πy|²)^{-n-1}. In (c) and (d), ∫g_k → 1 also needs that the mass of N_k⁻¹c_kB_kμ tends to 0: the same argument as in (b).

**P5 (order: 4.3 before 8.2).** "The same with Lebesgue measure" in a chart F needs: N null for ν_X ⇒ F⁻¹(N) null, so {D∘π∘F = 0} must be null already in 4.3. The proof in 8.2 is correct but uses that the zeros of a holomorphic function ≠ 0 on a ball of ℂⁿ are null; I did not find this in Mathlib or Tau Ceti. It can be avoided:
by 1.4, for large k, C(n+k,n) > dim(H_k restricted to X∩{D∘π = 0}), so for each I ⊂ {1..m}, |I| = n, there is a polynomial R_I ≠ 0 in the y_i, i ∈ I, with R_I = 0 on X∩{D∘π = 0}. Near each point of W some y_I∘F is a local biholomorphic map, and {D∘π∘F = 0} ⊂ (y_I∘F)⁻¹{R_I = 0}: null, by the theorem for polynomials (`TauCeti/MeasureTheory/Measure/MvPolynomialZeroLocus.lean`). It also needs no connectedness. Outside this set π∘F is a local biholomorphic map (F = σ∘(π∘F) and F' is injective).

**P6 (3, 5.1).** k⁻¹log(|q|²+τ) needs k ≥ 1, but in 5.1 k' = k - j(N+1) can be 0. Then q is constant and the inequality is trivial (E ≠ ∅ because d ≥ 1). M = 0 is covered by τ → 0.

**P7 (6.3(b) and section 9).** f = V - v_j is bounded on X° ∪ K, not on X. ν_k charges only X° ∪ K; state (b) so. Same remark for the integrability in (G2) for the weights V, v_j (S4).

**P8 (1.4).** For n = 0 the right-hand side is C/k: true with C large (N_k = d for k ≥ k_0; if k' < k_0 then j+1 ≥ ck). Easiest in Lean: state everything for k ≥ k_0, or treat dim H_{k'}|_{X°} ≥ d·k'ⁿ/n! - C(1+k')^{n-1} with n ≥ 1 and n = 0 separately.

**P9 (small additions).**
- 8.4: (1-χ_A)∘F must be extended by 1 where D∘π∘F = 0; it is smooth because s∘F → ∞ there. π∘F need not be injective, but F is, so MA(v_j∘F)-mass = MA(v_j)(F(b)∩...). Lindelöf for the countable family.
- 1.1: a linear change of coordinates changes ℓ by a bounded term; all the classes are invariant. The real structure (for the extension h) is that of the old coordinates.
- 6.2: `integral_mul_det_sub` asks for smooth functions on all of ℂⁿ: multiply m∘σ_i, v∘σ_i by a cut-off that is 1 near supp χ_l (no positivity is needed), and it applies as it is.
- (S3) "6.1 of case A": write the two lines. With M = C_εe^{εk}‖p‖² and c = max_K e^{-kφ}, u = k⁻¹log((|p|²+τ)/(M+τc)) ∈ `lelongBelow`, so |p|²+τ ≤ (M+τc)e^{kV} on X; τ → 0.

## 3. The steps that I tried to break

**Section 3.** Φ_η: v - B - log(|x-a|²/r²) is bounded above at ∞ on X; the bracket is ≤ (N+1-(N+3))log|x|² + C → -∞; at D → 0 with x bounded, v is bounded and η log|D|² → -∞. So {Φ_η ≥ c} is compact in Y. On |x-a| = r: Φ_η ≤ η(log|D|²+log(1+r²)) ≤ Cη. On ζ ↦ a+ζ(x_2-a): v∘σ has Laplacian ≥ 0, log|D|² and log|x-a|² are harmonic near ζ = 1, and log(1+R²|ζ|²) has Laplacian 4R²/(1+R²|ζ|²)² > 0. The contradiction is right. It covers also the case of a component that would not meet the ball.

**5.1.** |p|²e^{js} = |q|²(1+|y|²)^{j(N+1)}, deg q + j(N+1) ≤ k, so the bound e^{Ck} is right. Jensen: s = +∞ outside X° has probability 0 because p = 0 there; s ≥ -C. Markov with s+C. k/j ≤ 2(N+1)√A for k ≥ (N+1)√A, codim F_j/N_k ≤ C(j+1)/k ≤ C''/√A + C/k. Correct, constants as stated.

**6.2.** With s: w - v ≤ C + T - ηs, so m = v outside {s ≤ (C+T+1)/η}. The traces of the sheets are all in the same coordinates x, so the sum over l gives H(Σχ_l) = 0 on π(supp(m-v)). Correct.

**Section 7 (the critical step).** Every inequality is right:
liminf(x_k-y_k) + liminf y_k ≤ liminf x_k gives a_l - a_j; (G2) at u gives L(u)-L(v_j) ≥ ∫(u-v_j)dβ^u = ½∫(v_l-v_j)dβ^u; 6.3(c) with Λ = 1 has no error term; ma((v_j+v_l)/2) ≥ 2⁻ⁿma(v_j).
**Why no quasicontinuity is needed:** the measure in the statement is MA(v_j), which has a smooth density for each fixed j, so sup_l v_l = V a.e. is enough. MA(V*) does not appear. The question whether MA(V*) charges {V < V*} is moved to 8.1, where the same trick is used (ma(ṽ_j+q) is absolutely continuous).
Attempts to refute it:
- n = 1, K with an isolated point p (irregular, V(p) < V*(p)): v_j ≈ max(V+j⁻¹log|z-p|², -c) near p; MA(v_j) has mass 1/j where V - v_j is of order 1; the integral is O(1/j) → 0.
- n = 2, V* = max(0,s_1,s_2), s_i = log|z_i|², V = -1+s_2⁺ on the disc {z_1 = 0}; v_j = max(-1+s_2⁺, s_1/j+(1-1/j)max(s_1,s_2,0)) (toric, convex, piecewise linear). Masses: (1/j)(2-1/j) at s = (-j,0), where V - v_j = 1, and (1-1/j)² at s = 0, where it is 0. Integral = (1/j)(2-1/j) → 0. Total mass 1. (By hand; a variant also by computer.)
- The bound a_∞ < ∞ needs V - v_1 bounded on X° ∪ K: true by 4.2 and V ≤ φ.

**8.1.** dE/dτ = ∫χ ma(u+τχ+q) is right (parts, then d/ds of s·ma(g+q+s(u-g))). (1-τ)ⁿ gives 1/(n+1). ∫χ tr(adj H·H(χ)) = -∫Σadj_{ji}∂_iχ ∂̄_jχ ≤ 0 by the Piola identity and adj H ≥ 0. The bound of E(ṽ_j) and the passage l, i → ∞ use only a.e. equality. The term with g does not depend on u. Interpolation in R is right (degree ≤ n, n+1 nodes). I checked both derivative formulas also numerically (n = 2, radial functions).

**8.2-8.4.** Correct. MA(v_j)(X°∩{s > A}) ≤ d - d(1-C'/√A) uses 6.2 with Λ = 1 and 6.3(d) for the same j, with C' independent of j (P3).

**Section 9.** (S1) (G2) at φ; (S2) v_j ≤ φ on K and μ ≤ e^{εk}ν_k, constant e^{εk}; (S3) constant C_εe^{εk}ν_k(X); (S4) (G2) at v_j, and (G2) at ψ with the opposite sign. The sum is right. The left side does not depend on ε, j, t, χ, so the four limits can be taken in that order; F = max f is fixed before t → 0. Conclusion ν(X°) = d: ≥ from 8.3, ≤ from P2(b).

**Whole theorem, numerically:** M = {xy = 0} ∪ {(2,2)}, μ = length on the two segments [-1,1] + a Dirac mass at (2,2), φ = 0 (reducible, one component of dimension 0 with an atom, n = 1, d = 2): N_k = 2k+2, mass of the point 1/N_k, and ∫(x²+3y⁴)dβ_k = 0.81235 (k = 64), 0.81246 (k = 128), expected 0.8125.

## 4. Simplifications

**4.1 Section 8.1 without the estimate in τ and without interpolation in R (recommended).** Let R_0|z|²+f be psh; Q_1 = R_0|z|²+f, Q_2 = R_0|z|². For Q = Q_1, Q_2 and ρ ≥ 0 put E_ρ(u) = ∫₀¹∫(u-g)ma(g+ρQ+s(u-g)). ρQ is smooth psh, so the first part of the proof gives lim_jE_ρ(ṽ_j) = lim_iE_ρ(w̃_i) ∈ ℝ for ρ = 0,1,..,n. E_ρ(u) is a polynomial in ρ of degree ≤ n, so its derivative at ρ = 0 is a fixed linear combination of these n+1 values: it converges, to the same limit. That derivative is c_n∫₀¹∫(u-g)tr(adj H(g+s(u-g))H(Q)), linear in Q. Subtract Q_1 and Q_2, and use `integral_mul_trace_adjugate` (u-g has compact support): c_n∫₀¹∫f tr(adj H(..)H(u-g)) = ∫f(ma(u)-ma(g)). So ∫f ma(ṽ_j) and ∫f ma(w̃_i) converge to the same number. Existence and equality at the same time; no mass bound, no C_f, no limit t → 0. (Full; also for n = 0.)

**4.2** The tightness of (μ,φ) in 5.2 is never used in section 9: drop it, with the inequality |p|² ≤ e^{C_1k}‖p‖² on E from Bernstein-Markov.
**4.3** g = 0 for ν(X°) ≤ d (P2). d ≥ 1 is immediate: A_L ≠ 0 because O → A is injective.
**4.4** Null sets in charts by polynomials (P5): no theorem on zeros of holomorphic functions.
**4.5** Reuse of the global lemmas: a smooth psh u on a ball b is equal on b_1 ⊂⊂ b to g+θ(u-g), smooth psh on ℂⁿ. With this and cut-offs, `Piola.lean` needs no local version. Put this extension in V5 as its first lemma.
**4.6** 1.2: `IsArtinianRing.equivPi` (reduced Artinian ring = product of fields) and `Field.exists_primitive_element` exist in Mathlib. A structure `Cover` (G, d, local sections, y_0) should hide all the algebra from V6-V10, as the plan says.

## 5. Degenerate cases
- M = ∅: `ne_zero` is false. M finite, n ≥ 1, or dimension < n: there is no chart of dimension n, so `singular` gives ν = 0; excluded.
- n = 0: G = a point, D a constant ≠ 0, X° = X finite, ν_X counting measure, ma = 1, dV a Dirac mass, k^{n-1} = 1/k (P8). Sections 3-9 hold; 8.1 is trivial. m = 0 is included.
- Components of dimension < n that meet K: outside X°, s = +∞, β_k-mass ≤ C'/√A; only V ≤ φ on K is used there. c_kμ gives definiteness. Correct.
- μ with atoms: only B_k ≤ C_Akⁿ on {s ≤ A} is used. Correct.
- k = 0 and small k: L_k needs k ≥ 1; the limit does not see them. K_k is the complex Bergman kernel on the diagonal (a real orthonormal basis is a complex one).
- The hypothesis forces that a point of X outside M in a chart has no mass; this is consistent, not used.

## 6. Sections 10 and 11 (opinion)
Route b is the right choice; reasons against a and c are correct. The sizes are realistic, in the upper half: V2 700-1000 (denominators in O[1/D][T] and passing from A_L to values at points), V9 800-1100 (the local estimates are not a corollary of `Bergman.lean`, 851 lines: there the functions are polynomials on ℂⁿ and the weights ≥ (1+ε)ℓ). V5 becomes 400-650 with 4.1 and 4.5. I expect 5500-7500 in total. Start V2 and 8.1 first; both can be tested alone.
Stage 3 is cheap, not free: 8.1 is for smooth f on small balls, while `IsMongeAmpere` has any open Ω' and continuous f (uniform local mass bound and partition of unity), one must see that the limit measure is carried by K (take h ≥ 0 with h = 0 exactly on K), and a compactness theorem for measures. About 300-500 more lines (sketched, not checked).

## 7. What was only believed
The local version of 6.1 (standard; I re-derived the constant g = d⁻¹ma and the use of the density of ν_X, not every inequality of the Taylor argument); the implicit function theorem and analyticity of holomorphic maps in several variables; the proofs behind the quoted Lean lemmas; the sketch of stage 3; all the line counts.
Quoted statements read and sufficient: `IsLelong.exists_smoothing` (needs `levi ≥ 0` ⇒ `PosSemidef`), `exists_isSmoothPsh_extension` (with r such that K is in the ball), `IsSmoothPsh.regularizedMax`, `exists_smooth_convex_pos_part`, `integral_mul_trace_adjugate`, `integral_mul_det_sub`, `integral_det_sub_eq_zero`, `logGram_le_add`, `logGram_sub_le` (no continuity of the weight, so V is allowed; to be redone for H_k), `isMongeAmpere`, `singular`, `locallyBounded`. Not sufficient: `exists_abs_integral_maDensity_sub_le` in 8.1 (P1).
