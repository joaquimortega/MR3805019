# rv2: Hilbert part (M01, M02, M03, M04, M05, M14, M15)

Scope: `Algebra/*`, `Geometry/Relation`, `Hilbert/*`, `OneVariable/OrthogonalPolynomials`, `Examples/*` and their blueprints.
Method: every statement and estimate re-derived by hand against the PDF; elaborated types printed with coercions (`scripts/lbuild --file`); library names checked by `#check`; two numerical checks
(Hilbert function of the oval, `k ≤ 7`; the identities of M14 for a non-symmetric weight on `[-2,-1]∪[1,2]`, `k ≤ 8`, agreement to 10 digits or more).

## Verdicts
| Module | Lean statements | Blueprint |
|---|---|---|
| M01 | all true | correct; the `S`-module of Hilbert–Serre needs a concrete construction (F2); four names do not exist (F3) |
| M02 | all true | correct; one incomplete formula (F5) |
| M03 | all true | correct |
| M04 | all true | correct |
| M05 | all true | correct |
| M14 | all true | correct after one repair (F4); a shorter proof for the zeros (F6) |
| M15 | all true | circle correct; oval: a false inequality (F1), easy repair |

**No blocker. No change of a Lean statement is necessary.** One major (F1), in a written proof only.

## Findings
**F1. `hasAlgebraicDimLE_oval` (M15), major (proof).** The blueprint claims `N_k ≤ 2(k+1)`, from the basis `1, y` over `ℝ[x]`. This is false for `k ≥ 3`: `N_k = 3k` for `k ≥ 1` (numerical rank 9, 12, 15, 18, 21 for `k = 3,…,7`; `2(k+1)` = 8, 10, 12, 14, 16).
The reason: the reduction `y² → x³ - x` raises the degree. *Fix*: reduce with `x³ → y² + x`, which does not raise the degree. By induction every `p` of degree `≤ k` is, on the oval, `a(y)+b(y)x+c(y)x²` with `deg a ≤ k`, `deg b ≤ k-1`, `deg c ≤ k-2`
(`b = 0` if `k = 0`, `c = 0` if `k ≤ 1`; the induction needs these sharper bounds, because `x · c x² = c y² + c x`); so
`N_k ≤ 3(k+1) ≤ 6k` for `k ≥ 1`, and `hasAlgebraicDimLE_iff` with `C = 6`. The basis `1, y` is still the right one for `not_isAlgebraicSet_oval`, where degrees play no role.

**F2. `exists_hilbertPolynomial` (M01), minor, but the largest hidden cost of the module.** "Let `S` act on `⊕ H_k`" is not directly available: `MvPolynomial.aeval` needs a *commutative* target, so commuting endomorphisms of `⊕ H_k` do not give an `S`-module for free; the grading must also be indexed by `ℤ`.
*Fix*: use the Rees algebra. `B = {p ∈ (M → ℝ)[X] | ∀ d, p.coeff d ∈ H_d}` is a `Subalgebra ℝ` (by `mul_mem_polySpace`, `const_mem_polySpace`; it compiles, see `rees` in `scratch/rv2_x.lean`).
Apply `TauCeti.GradedModule.hilbertSerre_of_adjoin_eq_top` (same file, compiled) with `M = B`, `σ = Option (Fin m)`, `f none = X`, `f (some i) = C(x_i) X`, `ℳ d = {c X^d}` for `d ≥ 0` and `⊥` for `d < 0`. Generation: `x^α X^d = ∏(x_i X)^{α_i} · X^{d-|α|}` for `|α| ≤ d`.
The `Decomposition` is by coefficients; `c ↦ c X^d` is `H_d ≃ ℳ d`, and `Module.length_eq_finrank` converts length to `finrank`.
The theorem already returns the rational polynomial `P`, so `hilbertPoly` and `coeff_mul_invOneSubPow_eq_hilbertPoly_eval` are not needed. The two "alternatives" of the blueprint can be deleted.

**F3. Names (M01, M03), minor.** They do not exist → use:
 * `Polynomial.isBigO_of_degree_le` → `Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq`, `Polynomial.div_tendsto_atTop_zero_of_degree_lt`, or `Polynomial.isEquivalent_atTop_lead`. (`Polynomial.div_tendsto_…` has the infix `atTop`.)
 * `LinearMap.exists_ne_zero_of_finrank_lt…` → `LinearMap.ker_ne_bot_of_finrank_lt`.
 * `MvPolynomial.totalDegree_mul_le` → `MvPolynomial.totalDegree_mul`.
 * `integral_finset_sum` → `MeasureTheory.integral_finsetSum`.
 * Add: `TauCeti.finrank_restrictTotalDegree` (the binomial coefficient of M01 and of the relation), `exists_finite_inj_algHom_of_fg` (finite, not only integral, Noether normalization), `ProperSpace.of_isClosed` (M04, M05).
 Confirmed: `exists_integral_inj_algHom_of_fg`, `TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial` (compiled), `hilbertSerre_field`, `withDensity_absolutelyContinuous'`, `liminf_nat_add`, `LinearMap.injective_iff_surjective`, `thickenedIndicator`, `Polynomial.Chebyshev.T_real_cos`, `U_real_cos`, `Measure.measure_compl_support`.

**F4. `IsOrthogonalSeq.tendsto_sub` (M14), minor (gap).** The last step approximates `f` by a polynomial, "a Lipschitz function"; a polynomial is Lipschitz only on the hull `[α,β]`, but `abs_sum_sub_integral_le` asks for `LipschitzWith L f` on all of `ℝ`.
*Fix*: extend the restriction to `[α,β]` with `LipschitzOnWith.extend_real`; the zeros and `μ`-almost all points are in `[α,β]`, so both averages are unchanged.

**F5. `liminfGE_of_lipschitz` (M02), minor.** The formula for `f_j` contains a literal "…". *Fix*: `f_j(x) = χ_j(x) · inf_y (min(f(y), j) + j d(x,y))`, `χ_j(x) = min(1, (j+1-d(x,x₀))⁺)`. The infimum is `j`-Lipschitz, `≤ j`, increasing in `j`, with limit `f(x)`;
`χ_j` is 1-Lipschitz, increasing, with limit 1 and support in a compact ball; so `f_j` is `2j`-Lipschitz with compact support and increases to `f`. In `LiminfGE.measure_le` treat `Ω = univ` apart if `infDist · Ωᶜ` is used (`infDist x ∅ = 0`).

**F6. `IsOrthogonalSeq.card_roots` (M14), minor (simplification).** "`qr` has constant sign because the multiplicities are even" needs a factorization argument that is unpleasant in Lean. Shorter, with `q = q_{k+1} ⊥ polyLE k`:
 * a root `c` outside `(α,β)`: `q = (x-c)r`, `deg r = k`, `0 = ∫qr = ∫(x-c)r²`, and `x-c` has one sign on the support;
 * a double root: `q = (x-c)²r`, `0 = ∫qr = ∫(x-c)²r²`;
 * an irreducible factor `g` of degree 2 (`Irreducible.degree_le_two`): `q = gr`, `0 = ∫gr²`, and `g` has no real zero, so it has one sign.
 In each case `r` vanishes on the support minus at most one point, which is infinite, so `r = 0`: contradiction. Hence `q` splits with simple roots in `(α,β)`. That `q_0,…,q_k` span `polyLE k` is `Polynomial.Sequence.span_degreeLE`; the blueprint uses it without saying so.

**F7. `IsKernel.integral_sub_sq_mul_sq`, `…_le` (M03), minor.** `[SFinite ν]` is not needed: the proof expands in finite sums of products and never uses Fubini. Drop it, or keep it knowingly.

**F8. Degenerate cases to mention in the proofs, minor.** The statements are true there, but the written proofs divide by `N_k`.
 * `exists_weights`, `exists_abs_le…` with `M = ∅`: both sides are `0`, provided the constant is chosen `≥ 0`.
 * `exists_abs_le_of_bessel` → `limsupLE_of_abs_le` (used in M16): replace `C` by `max C 0` before the bound `C L ≤ C (L+B)`.
 * `exists_isONB`: the expansion `f = Σ⟨f,e_i⟩e_i` holds first a.e. and then everywhere by `eq_zero`.

**F9. Cross-references, minor.** `Geometry/Relation.lean` points to `M07_Geometry.md` (the proof is in M01); `Hilbert/Transport.lean` points to `M04_Sampling.md` (it is in M02); the text of M16 is at the end of `M15_Examples.md`. In M15, the remark that `U` must exclude the other component
 is superfluous for `oval`, whose definition has `x ≤ 0`; near `(0,0)` and `(-1,0)` what is needed is that `U` isolates one branch of `x³ - x = y²` (for instance `|x| < 1/2`, and `x < -3/5`).

## What was checked and is right
* **Edge cases.** `M = ∅` (`N_k = 0`, Krull dimension `⊥`), `m = 0`, `n = 0` (`M` finite, `N_k` eventually constant, so the bound `C/(k+1)` holds), `k = 0`, `V = 0`, `ν = 0` (then `IsL2Space` forces `V = 0`, so a negative `B` or `R` is harmless), empty `Λ_k`.
  The subtractions `N_{k+1} - N_k` and `dim V - dim W` elaborate in `ℝ`; the only subtraction in `ℕ`, in `exists_isONB_sum`, is safe because `V ≤ W`.
* **Junk integrals.** `diag_eq`, `diag_nonneg` need no integrability. Everywhere else `MemLp` gives it; for `f v_a g_a` in the transport lemma use `|f(x)| ≤ |f(a)| + L d(a,x)`.
* **M02.** `diag_le_mul` needs `0 ≤ C` only when `K(x,x) = 0`, as said. Dual frame `t ≥ t²`, `A‖g_a‖² ≤ t ≤ 1`; dual basis `A c_a² ≤ c_a`. Weak limits: `σ_k` need not be finite, `Ω` need not be measurable.
* **M03.** Trace identity and the bound `2B²(dim V - dim W)`; Theorem 17 agrees with the printed statement.
* **M04.** The shift to `Λ_{k+1}` is correct: the lower inequality in degree `k+1` for `f ∈ H_k` gives the frame bound, the upper one is applied to `(y_i-x_i)K_k(y,x) ∈ H_{k+1}`; the error is `C L/√k`. Moderate growth is indeed not used.
* **M05.** The splitting `κ_a = α_a + β_a`: `Σ‖β_a‖² ≤ C(N_k-N_{k-1})`, and `integral_dist_sq_mul_sq_le` in degree `k-1` gives `N_{k-1}-N_{k-2} ≤ C N_{k-1}/(k-1) ≤ 2C N_k/k`; this needs `k ≥ 2`, as stated. The cut-off `η` is applied only to the integral, not to the sum: right, since the points may be outside `S`.
* **M01.** Both bounds in `hasAlgebraicDimLE_iff`; in the relation, `(J+1)(Jk)^n/n! > C_0(2Jk)^n` iff `J+1 > n! 2^n C_0`.
* **M14.** `Σ_x∫(y-x)²κ_x² = h_{k+1} l_k²/(l_{k+1}² h_k) ≤ R²` (confirmed numerically).
* **M15.** Example 6 in both directions; `(2,√6)` is a zero of every polynomial that vanishes on the oval.

## Candidates for NOTEBOOK.md
* p. 795: "integrating `B_k` with respect to `dV` gives `N_k`": it must be `dμ`.
* p. 814–815: the kernels are normalized with `√B_k(λ)`, but `B_k = K_k e^{-kφ}`; with a weight the norm is `√K_k(λ,λ)`, as in (1.1).
* p. 815: moderate growth is assumed only on the support of `μ`, and is used at points `λ` that may be outside (already noted; confirmed).
* p. 817: the denominator `K_k(x,x)` in the display must be `K_k(λ,λ)`; "Proposition 13" is Corollary 13.
* p. 819: zeros in the support of `μ`: false; numerically, for a weight on `[-2,-1]∪[1,2]`, `q_3` has a zero at `0.726`. "`k+1` zeros of `q_k`", "`q_{k+1}` is the `k`th orthogonal polynomial": index shift (already noted).
* Simplification: `IsInterpolating.exists_abs_le` proves Theorem 5 without Proposition 15 and Corollary 13, for all weighted measures; `exists_abs_le_of_bessel` is kept only for fidelity to the paper.
