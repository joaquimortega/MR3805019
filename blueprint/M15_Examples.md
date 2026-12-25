# M15 `Examples/Circle`, `Examples/Oval`
**Circle (Example 6).** `⇒`: monomials `cos^aθ sin^bθ`, `a+b≤k`, are trigonometric polynomials of degree `≤k` (induction on the degree with the product formulas). `⇐`: `cos jθ=T_j(cosθ)`, `sin jθ=sinθU_{j-1}(cosθ)` (Mathlib Chebyshev). Every point of the circle is `circlePoint θ`.
**Complexification.** If `p` vanishes on the circle, `p((τ+1/τ)/2,(τ-1/τ)/2i)` is a Laurent polynomial that vanishes for `|τ|=1`, so it is `0`: the image is in the complexification. `x²+y²-1∈I(M)`, so the complexification is in `{z²+w²=1}`; there `τ=z+iw`, `τ⁻¹=z-iw`. Injective: `τ=z+iw`. `|τ|=1` ⟺ `τ⁻¹=τ̄` ⟺ `z=Re τ`, `w=Im τ` real.
**Oval.** `M={y²=x³-x, x≤0}={y²=x³-x,-1≤x≤0}` (`x³-x≥0`): closed and bounded. *Submanifold of dimension 1*: at a point with `y≠0`: `x` is a parameter, `y=±√(x³-x)`; at `(-1,0)` and `(0,0)`: `y` is a parameter, `x³-x=y²` with `3x²-1≠0` (implicit function theorem, `C^∞`). `U` must isolate one branch of `x³-x=y²`: `|x|<1/2` near `(0,0)`, `x<-3/5` near `(-1,0)`.
*Dimension*: reduce with `x³=y²+x`, which does not raise the degree: by induction every `p` of degree `≤k` is `a(y)+b(y)x+c(y)x²` on `M`, with `deg a≤k`, `deg b≤k-1`, `deg c≤k-2` (`b=0` if `k=0`, `c=0` if `k≤1`); so `N_k≤3(k+1)≤6k`; `hasAlgebraicDimLE_iff`. *Not algebraic*: let `p` vanish on `M`; reduce modulo `y²=x³-x`: `p≡a(x)+b(x)y`. On `M` both `(x,±y)` occur, so `a(x)=0`, `b(x)y=0` for `x∈(-1,0)`: `a=b=0`. So `p` vanishes at `(2,√6)`, which is not in `M`.
NOTEBOOK: with "algebraic"="zero set of polynomials", Theorem 3 is false: the oval satisfies the Bernstein inequality by Theorem 9.
**M16 `Main`.** Assembly. Theorem 1: `(ν univ)⁻¹•ν` is a probability measure (`ne_zero`, finite); `hBBW ha hμ hK hBM ν hν` gives `BergmanConvergence`; `IsSampling.liminfGE`; an algebraic set is closed. Theorem 2 density: `μ.support=univ`; `ν(∂Ω)=0` by (2.4); `countingMeasure N S Ω=#(S∩Ω)/N`. Theorem 5: `exists_sum_le_succ`, `exists_abs_le_of_bessel`, `limsupLE_of_abs_le`.
`exists_equilibrium_bounds`: `BergmanConvergence` and `IsVolumeForm.exists_limit_bounds`; `exists_equilibrium_bounds_convex` in the same way, with `IsSmoothConvexDomain.bermanBoucksomWittNystrom` (M17) instead of `hBBW`.

## Implementation notes (`Examples/Circle`, `Examples/Oval`)
* SIMPLIFICATION (oval, dimension): the spanning family `x^i y^j`, `i ≤ 2`, `i + j ≤ k`, and a strong induction on the exponent of `x` with `x³ = y² + x`; the separate degree bounds of `a, b, c` are not needed.
* Shared private facts of the oval: `cubic_pos`, `neg_one_le_of_mem_oval`. Both examples use `polyFun_eq_sum` and `sum_exponents_le` of `Algebra/PolySpace`.

## Implementation notes (`Main`)
* `theorem5` follows the paper (Proposition 15, Corollary 13, `exists_abs_le_of_bessel`). `theorem5_general` uses `IsInterpolating.exists_abs_le`, which holds for every weighted measure and does not need these results (SIMPLIFICATION, NOTEBOOK 1.3).
