# M01 `Algebra/PolySpace`, `Algebra/HilbertFunction`, `Geometry/Relation`
**PolySpace.** Direct from the definitions. `mem_polySpace_iff`: `MvPolynomial.mem_restrictTotalDegree`. Finite dimension: image of a finite-dimensional space (`restrictTotalDegree` is spanned by
finitely many monomials). `dimPoly_pos`: constants. `dimPoly_mono`: `Submodule.finrank_mono`. Continuity: `MvPolynomial.continuous_eval`. `mul_mem`: `MvPolynomial.totalDegree_mul`.

**Hilbert–Serre (`exists_hilbertPolynomial`).** Let `R=ℝ[x_1..x_m]/I(M)`, filtered by `R_{≤k}` = image of degree `≤k`; `R_{≤k} ≅ H_k(M)` because the kernel of `p ↦ p|_M` is `I(M)`. Use the Rees algebra `B={p∈(M→ℝ)[X] | ∀d, p.coeff d∈H_d}`, a `Subalgebra ℝ` (`mul_mem_polySpace`, `const_mem_polySpace`; a definition that compiles is `rees` in the review, `reviews/rv2_hilbert.md` F2).
Apply `TauCeti.GradedModule.hilbertSerre_of_adjoin_eq_top` (`TauCeti/Algebra/Module/GradedModule/HilbertSerre.lean`, compiled) with `M=B`, `σ=Option (Fin m)`, `f none=X`, `f (some i)=C(x_i)X`, `ℳ d={cX^d | c∈H_d}` for `d≥0` and `⊥` for `d<0`. Generation: `x^αX^d=Π(x_iX)^{α_i}·X^{d-|α|}`, `|α|≤d`.
The `Decomposition` is by coefficients; `c↦cX^d` is `H_d≃ℳ d`; `Module.length_eq_finrank`. The theorem returns the rational polynomial `P`.

**Increments (`exists_dimPoly_succ_sub_le`).** If `M=∅`, `N_k=0`. Otherwise `N_k≥1`, `P≠0`, `d=deg P`; `P(k+1)-P(k)` has degree `≤d-1` (is `0` if `d=0`), so `(k+1)(P(k+1)-P(k))/P(k+1)` has a finite limit (`Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq`,
`Polynomial.div_tendsto_atTop_zero_of_degree_lt`, `Polynomial.isEquivalent_atTop_lead`), and it is bounded for large `k`; the finitely many remaining `k` only change `C`.
`tendsto_dimPoly_succ_div`: `1 ≤ N_{k+1}/N_k` and `1-N_k/N_{k+1} ≤ C/(k+1)`.

**Dimension (`hasAlgebraicDimLE_iff`).** Let `R=ℝ[x]/I(M)`, `d=krull dim R` (`⊥` if `M=∅`: then both sides are true).
Noether normalization (Mathlib `exists_finite_inj_algHom_of_fg`, `exists_integral_inj_algHom_of_fg`): an injective `ℝ[y_1..y_d]→R` with `R` finite over it; `d` is the Krull dimension (Tau Ceti `ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial`).
 * Upper bound `N_k≤Ck^d`. `R=Σ_{j≤J}ℝ[y]b_j`. `x_i b_j=Σ_l a_{ijl}(y)b_l`, `1=Σ c_l(y)b_l`; let `D≥1` bound the degrees of all `a_{ijl}`, `c_l`. By induction a monomial of degree `≤k` in `x` is `Σ_l e_l(y)b_l` with `deg e_l≤D(k+1)`. So
   `N_k≤J·dim ℝ[y]_{≤D(k+1)}=J·binom(D(k+1)+d,d)≤Ck^d≤Ck^n` for `k≥1`, `d≤n`.
 * Lower bound: the `y_i∈R` are images of polynomials of degree `≤D`; monomials of degree `≤⌊k/D⌋` in `y` are linearly independent in `H_k`, so `N_k≥binom(⌊k/D⌋+d,d)≥ck^d` for `k≥D`. If `N_k≤Ck^n` for all `k≥1`, then `d≤n`.
`HasAlgebraicDimLE.exists_dimPoly_succ_sub_le`: `P` has degree `≤n` by the bound, so `P(k+1)-P(k)=O(k^{n-1})`; for `n=0` it is `0` for large `k`.

**Relation (`exists_relation`).** Let `N_k≤C_0k^n` for `k≥1`. The space of `A(z,w)=Σ_{j≤J}a_j(z)w^j`, `deg a_j≤Jk`, has dimension `(J+1)binom(Jk+n,n)≥(J+1)(Jk)^n/n!`. The map `A↦A(ℓ(x),p(x))|_M` goes to `H_{2Jk}(M)` (degree `≤Jk+Jk`),
of dimension `≤C_0(2Jk)^n`. If `J+1>n!·2^nC_0`, `J≥1`, the kernel is not zero (`LinearMap.ker_ne_bot_of_finrank_lt`; dimensions: `TauCeti.finrank_restrictTotalDegree`). `J` does not depend on `ℓ`, `k`, `p`.

## Implementation notes
* Everything is proved as written above (16 declarations). The Rees algebra is `rees M` in `Algebra/HilbertFunction`; its homogeneous components are `reesPiece M d`.
* SIMPLIFICATION: the lower bound of `hasAlgebraicDimLE_iff` is `N_k ≥ (k/D)^d / d!` for all `k ≥ 1` (no case `k < D`).
* The increments (both forms) follow from one lemma: a positive sequence `v` bounds a sequence `u` up to a constant if both are eventually polynomials with `deg u ≤ deg v`.
* `isInternal_reesPiece` declares the additive group of `rees M` before applying the Mathlib lemma; this avoids an expensive unification of instances.
* `totalDegree_aeval_le` (public in `Algebra/PolySpace`) is now a corollary of `MvPolynomial.totalDegree_aeval_le` of Tau Ceti.
* `sum_exponents_le` (in `Algebra/PolySpace`) and `add_one_pow_div_factorial_le_choose` (in `Algebra/HilbertFunction`) are public helpers. The upper bound uses the private lemma `polySpace_le_map_of_filtration`; the relation of `Geometry/Relation` uses the private counting lemma `exists_linear_relation`.
