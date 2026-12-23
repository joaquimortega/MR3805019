# M11 `Estimates/Carleson`, `Estimates/Separation`, `Estimates/Nets`
Separated sets in Mathlib: `Metric.IsSeparated`, `Metric.IsCover.of_maximal_isSeparated` (cover with `≤ε`), `Metric.maximalSeparatedSet`.
`B_y=ball y (1/k)`; `ck^{-n}≤vol(B_y)≤Ck^{-n}` (M07).
**`exists_lintegral_rpow_le`.** `S` a majorant of `|f|^q`. For every `x`: `|f(x)|^q≤⨍_{B_x}S dV≤c⁻¹k^n∫S(y)1_{d(x,y)<1/k}dV(y)`. Integrate in `ν` and Tonelli: `≤c⁻¹k^n∫S(y)ν(B_y)dV(y)≤c⁻¹B∫S≤c⁻¹C^qB∫|f|^q`. (`ν` is finite because `M` is covered by finitely many balls.) The paper does this with the volume of the complexification.
**Prop. 12.** `⇐`: `q=2`. `⇒`: test with the peak function `f` of `exists_peak_polySpace` at `x`: `¼ν_k(ball x (c/k))≤∫f²dν_k≤C∫f²dV≤C'k^{-n}`. A ball of radius `1/k` is covered by a bounded number of balls of radius `c/k` with centres in `M` (maximal `c/k`-separated set in `B_x`; volumes). The paper uses normalized reproducing kernels and Bernstein's inequality; the peak functions are simpler and equivalent.
**`exists_union_iff`.** `⇒`: a set with separation `ε/k` has `≤C(1/ε)^n+C` points in a ball of radius `1/k` (disjoint balls of radius `min(ε,1)/(2k)`; volumes). `⇐`: graph on `Λ_k`: `a~b` if `d(a,b)<1/k`; degree `≤C`; colouring with `C+1` colours (`exists_colouring`, copy it from `../MR2956935/BeurlingLandau/PlancherelPolya.lean` with a provenance line); `L i k`=colour classes. `ε=1`.
**Cor. 13.** Prop. 12 for `ν_k=k^{-n}Σ_{Λ_k}δ_a`, and `exists_union_iff`: `ν_k(B_x)=k^{-n}#(Λ_k∩B_x)`.
**Prop. 14.** By `exists_kernel_bounds` `K_k(a,a)≃k^n` and `dμ≃dV`; so sampling is `(1/C)∫f²≤k^{-n}ΣΛ f²≤C∫f²` with `dV`. By Cor. 13 the number of points of `Λ_k` in balls of radius `1/k` is `≤C₁`. Let `ε≤1`, `Λ'_k⊂Λ_k` maximal `ε/k`-separated. For each `a∈Λ_k` choose `a'∈Λ'_k`, `d(a,a')<ε/k`; each `a'` is chosen `≤C₁` times.
`f(a)²≤2f(a')²+2|f(a)-f(a')|²≤2f(a')²+2ε²S(y)` for `y∈B(a,(1-ε)/k)`… take `ε≤1/2`, `y∈ball a (1/(2k))`: average: `Σ_a|f(a)-f(a')|²≤ε²Σ_aCk^n∫_{ball a 1/(2k)}S≤ε²C C₁k^n∫f²`. So `k^{-n}Σ_af(a)²≤2C₁k^{-n}Σ_{a'}f(a')²+C₂ε²∫f²`; choose `ε` with `C₂ε²≤1/(2C)`. The upper inequality is clear for a subset.
**Prop. 15.** Let `a≠b` in `Λ_k`. From the dual basis (`exists_dual_basis`) there is `g∈H_k` with `⟨κ_a,g⟩=1`, `⟨κ_b,g⟩=0`, `‖g‖²≤C`: `g(a)=√K(a,a)≥c k^{n/2}`, `g(b)=0`. If `d(a,b)≤1/(2k)`: `|g(a)-g(b)|²≤(k d(a,b))²S(y)`, `y∈ball a (1/(2k))`; average: `≤(k d)²Ck^n∫g²`. So `ck^n≤(kd)²C'k^n`: `d(a,b)≥c/k`.
**`exists_sum_le_succ`.** Prop. 15 and Cor. 13 (sufficiency) for the shifted sequence `Λ'_{k+1}=Λ_k`, `Λ'_0=Λ'_1…=∅` (separation `ε/k≥ε/(k+1)`), `K_k(a,a)≥ck^n≥c'(k+1)^n`.
**`exists_isNet`.** `Λ_k` maximal `ε/(2k)`-separated subset of `M` (finite by compactness; Mathlib `Metric.exists_…maximal separated`/Zorn, or `exists_finite_isCover`-type). Covering: distance `<ε/(2k)+…<ε/k`: maximality gives `d(x,a)<ε/(2k)`. Number of `a` with `d(x,a)<ε/k`: the balls `ball a (ε/(4k))` are disjoint, in `ball x (2ε/k)`: `≤C(2ε/k)^n/(c(ε/(4k))^n)=C'`, independent of `ε`, `k`.
**Card.** Disjoint balls `ball a (ε'/(2k))`, `ε'=min(ε,1)`: `#Λ_k·c(ε'/(2k))^n≤vol(M)`.
**Prop. 16.** `ε<1/2`. `M=∪_aB(a,ε/k)`. `∫|f|^q≤Σ_a∫_{B(a,ε/k)}|f|^q≤2^{q-1}Σ_a(vol(B(a,ε/k))|f(a)|^q+∫_{B(a,ε/k)}|f-f(a)|^q)`, `|f(x)-f(a)|^q≤ε^qS(x)` (`y=x`), overlaps `≤C`: `Σ_a∫…≤ε^qC∫S≤C(C_Mε)^q∫|f|^q`. For all `q≥1`: `2^{q-1}C(C_Mε)^q≤C·(2C_Mε)^q≤C·2C_Mε≤1/2` if `ε₀=1/(4C_M(C+1))`. So
`∫|f|^q≤2^qC'(ε/k)^nΣ|f(a)|^q`. The other inequality: `exists_lintegral_rpow_le` with `ν=k^{-n}Σδ_a`. The constant of `IsMZ` may depend on `q`, `ε`. The paper does `q=1`, quotes `q=∞` and interpolates; NOTEBOOK: the inequality `∫|p|^q≤C k^{-n}Σ|p(λ)|^q` is a bound for the inverse of the restriction operator, defined only on a subspace of `ℓ^q`; interpolation is not immediate.
`proposition16_sup`: `|f(x)|≤|f(a)|+C ε sup|f|` (`exists_abs_sub_le_sup` of M09).
**`IsMZ.hasAlgebraicDimLE`.** `f∈H_k`, `f=0` on `Λ_k` ⟹ `∫|f|^q=0` ⟹ `f=0`. So `N_k≤#Λ_k≤Ck^n` for `k≥1`; `hasAlgebraicDimLE_iff`.
**Theorem 3** (in `Main`): (1)⟹(3) Theorem 9; (3)⟹(2) trivial; (2)⟹(1) Theorem 11; (1)⟹(5) `exists_isNet`, Prop. 16 with `ε<ε₀` depending on the net constant; (5)⟹(4) `q=1`; (4)⟹(1).
NOTEBOOK: "M is algebraic" must mean "contained in an algebraic set of the same dimension": see M15, `Oval`.

## Implementation notes
* All the statements of the module are proved as frozen; the unproved inputs are the theorems of M08 and M09.
* Public helpers in `Estimates/Carleson`: `exists_finset_separated_cover` (finite maximal separated sets),
  `exists_card_le_of_separated` (packing bound), `UniformlySeparated.exists_card_ball_le`,
  `sum_setIntegral_ball_le` (integrals over balls with bounded overlap), `lintegral_countingMeasure`,
  `countingMeasure_apply_eq_ncard_div`. `exists_colouring` is copied from MR2956935.
* SIMPLIFICATION: all counting arguments (Cor. 13, Prop. 14, 16, the nets) use the single packing bound
  `#S ≤ C ((R + δ) / δ)ⁿ` for `δ`-separated points within distance `R` of a point.
* Prop. 14: the two sampling inequalities are first rewritten with `dV` and `k⁻ⁿ` (`exists_sampling_vol`,
  private), which is also used for Prop. 15 and `exists_sum_le_succ`.
