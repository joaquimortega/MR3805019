# M19. The equilibrium measure of a compact smooth M exists

Goal. M ⊂ ℝᵐ compact, not empty, `IsSmoothSubmanifold n M`, `HasAlgebraicDimLE n M`. Then there is exactly one ν with `IsEquilibriumMeasure n M univ 0 ν` (`existsUnique_isEquilibriumMeasure`), and Theorems 2 and 5 hold for it. By `exists_isEquilibriumMeasure` (M18, section 11), with μ = `vol n M`, which has the Bernstein-Markov property by `IsVolumeForm.bernsteinMarkov`, two facts are needed:
(I) X = `complexification M` has a regular chart of dimension n;
(II) the functions u ∈ `lelongBelow univ 0` are locally uniformly bounded on X (on all of X, also at its singular points and far from M). It is a case of Sadullaev's theorem, which the paper quotes; the proof here is direct.
Both are true for every such M. X can be singular, also at points of M, and reducible; it has no component of dimension < n (this follows from step 3, it is not used as an input).

Notation as in M18: X° = `goodPart X π D`, G = {D ≠ 0} ⊂ ℂⁿ, sheets σ_i, d of them.

## 1. Holomorphic charts of M, and (I)
At each a ∈ M there is a chart g of M (graph over the cube) with a holomorphic extension G_a : polydisc(ρ) → ℂᵐ, G_a(0) = a, G_a real on the real cube with values in M there (`exists_complexChart`). A linear map is a left inverse of G_a - a (`IsComplexChart.complexifyCLM_sub`), so G_a is an immersion. G_a maps into X: a polynomial that vanishes on M vanishes on the real points of the polydisc, hence on the polydisc.
**Immersed discs.** `IsImmersedIn X W F`: W open, F : W → X holomorphic with injective derivative (the image need not be open in X: X may be singular along it). The two lemmas of `Variety/ChartNull` and the count of dimensions in `Variety/Algebra` use only this. So `exists_isCover` holds with an immersion in place of a regular chart, and then {w ∈ W : D(π(F w)) = 0} is a null set for every immersion F. X is a covering in the sense of `IsCover`; X° is not empty, and a sheet is a regular chart: (I).

## 2. M ∩ X° is dense in M
Let a ∈ M, G_a as above. If D(π(G_a w)) = 0 on a small real cube around 0, then also on the polydisc of the same radius (a holomorphic function that vanishes at the real points), which is not a null set: against step 1. So there are real points w → 0 with D(π(G_a w)) ≠ 0, and G_a(w) ∈ M ∩ X°, G_a(w) → a.

## 3. A relatively open and closed part of X° that contains M ∩ X° is dense in X
**Lemma 3.1.** e holomorphic on G, |e(x)| ≤ C(1+|x|)^c there. Then e is the restriction of a polynomial. (e is locally bounded near {D = 0}: Riemann's extension theorem, `TauCeti.exists_analyticOnNhd_eqOn_sdiff_setOf_forall_eq_zero`, gives an entire function; the bound holds everywhere, because G is dense. Liouville: `exists_mvPolynomial_approx` with R = k+1 gives for each k a polynomial p_k of degree ≤ c with |e(x) - p_k(x)| ≤ 2((|x|+1)/(k+1))^{c+1} sup_{|y|=k+1}|e(y)| for k ≥ 2(|x|+1). The right side is O(1/k) for fixed x, so p_k → e pointwise, and the polynomials of degree ≤ c are a finite dimensional and so closed space.)
**Lemma 3.2.** h : X° → ℂ holomorphic in the sheets, |h(y)| ≤ C(1+|y|)^c. There are polynomials q_0..q_d on ℂⁿ with ∏_i(T - h(σ_i(x))) = Σ_j q_j(x)T^j for x ∈ G. (The coefficients do not depend on the numbering of the sheets, are holomorphic on G and have polynomial growth, because |σ_i(x)| ≤ C(1+|x|).)
**Proposition 3.3.** Let S₀ ⊂ X with X = Zariski closure of S₀, S₀ ∩ X° dense in S₀. Let Y ⊂ X° be open and closed in X°, S₀ ∩ X° ⊂ Y. Then X ⊂ closure(Y).
Proof. Let y_1 ∈ X, ε > 0, B(y_1,ε) ∩ Y = ∅; x_1 = πy_1. Number the fibres over G: τ_1(x)..τ_d(x). Take an ultrafilter on G that converges to x_1 (G is dense). The τ_i(x) are bounded, so τ_i(x) → η_i. Let I = {i : τ_i(x) ∈ Y for most x}. For i ∈ I, |η_i - y_1| ≥ ε. Take a polynomial p with p(y_1) = 1, p(η_i) = 0 for i ∈ I. Apply 3.2 to h = p on Y, h = 0 on X°∖Y (holomorphic in the sheets because Y is open and closed): R(y) := Σ_j q_j(πy)p(y)^j is a polynomial on ℂᵐ, and R(y) = ∏_i(p(y) - h(τ_i(πy))) for πy ∈ G. For y ∈ Y one factor is 0: R = 0 on Y ⊃ S₀∩X°, hence on S₀ (density), hence on X. But R(y_1) = lim Σ_j q_j(x)p(y_1)^j = lim ∏_i(1 - h(τ_i(x))) = ∏_{i∈I}(1 - p(η_i)) = 1. Contradiction.
It is used once, with Y the set of good points of step 4: X ⊂ closure(Y) gives X° ⊂ closure(Y) ∩ X° = Y, and also that **X° is dense in X**, because Y ⊂ X°.

## 4. Local boundedness on X
**Proposition 4.1.** X = Zariski closure of S₀, `IsCover X π D d`, S₀∩X° dense in S₀; K, φ as in `smoothClass K φ`. If the functions of 𝒞 = `smoothClass K φ` are uniformly bounded above near each point of S₀ ∩ X° (on X), then they are locally uniformly bounded above on X (`IsLocallyBoundedOn X K φ`).
Proof. b_0 = closed ball(a,r) ⊂ G, E = X° ∩ π⁻¹(b_0), compact. By Bernstein-Walsh (`IsCover.le_add_log`): (BW) if v ∈ 𝒞 and v ≤ s on E, then v ≤ s + 2log max(1,|πy-a|/r) on X°.
Call y ∈ X° *good* if there are a neighbourhood U of y, 0 < c ≤ 1 and C ≥ 0 with: for all v ∈ 𝒞 and s ≥ 0, if v ≤ s on E then **v ≤ (1-c)s + C on U ∩ X**. Let Y be the set of good points.
- Y is open in X°, and contains S₀ ∩ X° (c = 1).
- Y is closed in X°. Let y ∈ X° be in the closure of Y, B(πy,R) a ball with a section σ through y. σ(B(πy,R)) is open in X, so there is a good y' on the same sheet, y' = σ(x'), |x'-πy| < R/4, and a ball B(x',ε) with v∘σ ≤ (1-c)s+C on it. For |z-πy| < R/4 take the circle z + e^{iθ}(x'-z) in B(πy,R). For 0 ≤ θ ≤ δ = min(1, ε/R) its points are in B(x',ε); on the rest v∘σ ≤ s + C_1 by (BW). The sub-mean value property on this circle gives v(σ(z)) ≤ (1-κc)s + C + C_1, κ = δ/2π. So y is good. (Circles are enough; no volumes.)
- By 3.3, X ⊂ closure(Y), so Y = X°. E is compact: there are c_* > 0 and C_* with v ≤ (1-c_*)s + C_* on E whenever v ≤ s on E, s ≥ 0. E is compact and not empty, so v has a maximum on it, v(e_0). If v(e_0) > 0, take s = v(e_0): c_*s ≤ C_*. So **sup_E v ≤ C_*/c_*** for all v ∈ 𝒞. By (BW) v ≤ C_*/c_* + 2log max(1,|πy-a|/r) on X°, and by continuity of v and the density of X° (3.3), on X. ∎
**4.2 Near M.** K = M, φ = 0. Let a ∈ M ∩ X°. By `exists_bernsteinWalsh_chart` (M13) a complex polynomial of degree ≤ k with |p| ≤ B on M satisfies |p| ≤ A^kB on G_a(polydisc(θρ)); by `IsLelong.le_of_bernsteinWalsh` (Siciak) u ≤ 2log A there, for all u ∈ `lelongBelow univ 0`, in particular for u ∈ 𝒞. Near a, X is one sheet σ_i. π∘G_a has injective derivative at 0 (G_a = σ_i∘π∘G_a near 0), so its image contains a neighbourhood of πa: G_a(polydisc(θρ)) contains a neighbourhood of a in X. So the hypothesis of 4.1 holds with S₀ = M.
**4.3 From the smooth class to the Lelong class.** Let u ∈ `lelongBelow univ 0`, δ > 0. There is a smooth psh w ≥ u - δ of logarithmic growth, w < 0 on M (`exists_smooth_of_mem_lelongBelow`); by `exists_max_le_smoothClass` it is below an element of 𝒞. So the bounds of 4.1 hold for u: (II).

## 5. Statements
- `existsUnique_isEquilibriumMeasure`: exactly one ν.
- `theorem2_exists`, `theorem5_exists`: there is ν, the only equilibrium measure of M, such that the conclusions of Theorem 2 (with the comparison with the volume) and of Theorem 5 hold for all the volume forms μ. The existing theorems do not change.
- M ≠ ∅ is necessary: for M = ∅ there is no ν (`ne_zero`).

## 6. Files
| File | Content |
|---|---|
| `Pluripotential/Variety/{ChartNull,Algebra}` | step 1: `IsImmersedIn`, `exists_isCover_of_isImmersedIn` |
| `Pluripotential/TaylorPolynomial`, `Variety/Trace` | 3.1 `exists_polyEval_eq_of_growth`, 3.2 `IsCover.exists_prod_sub_eq` |
| `Pluripotential/Variety/Density` | 3.3 `IsCover.zariskiHull_subset_closure` |
| `Pluripotential/Variety/LocallyBounded` | 4.1 `IsCover.isLocallyBoundedOn` |
| `RealSampling/Variety/CompactSmooth` | steps 1, 2, 4.2, 4.3, `existsUnique_isEquilibriumMeasure` |
| `RealSampling/Main` | `theorem2_exists`, `theorem5_exists` |

## 7. Review
An independent referee checked this proof line by line and tried to refute the claim (`reviews/bbwnD_plan_statements.md`: correct). A good example is M = {(x²+y²)² = 2x(3x²+y²)}, a compact smooth curve: X has a triple point at 0 ∈ M, a chart of M covers there only the real branch, so 4.1 is really needed. The referee also proved all the statements in Lean; the files are made from that proof. Sections 2, 3.1 and 4.1 were rewritten after this review and checked in `reviews/bbwnD_final.md`.
