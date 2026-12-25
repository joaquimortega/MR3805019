# M17 `Convex/Equilibrium`: the theorem of Berman, Boucksom and Witt Nyström on convex domains

**Goal.** For a smooth bounded convex domain `Ω ⊂ ℝⁿ`, `M = ℝⁿ`, `μ = dx` on `Ω`, `φ = 0`: the statement `BermanBoucksomWittNystrom n univ (domainMeasure Ω) 0 K` is a theorem. Then `theorem4_density` and `exists_equilibrium_bounds_convex` lose the hypothesis `hBBW`. The other five theorems with this hypothesis are about varieties; they lost it later (M18). No definition changes.

**What is used without proof here**: `Pluripotential.tendsto_bergman` and the facts on the polynomial envelope, proved in `Pluripotential/` (copied from MR4348905, `Pluripotential/SOURCE.md`, proofs in `Pluripotential/BLUEPRINT.md`); `IsLelong.le_of_bernsteinWalsh` (M13, Siciak); the kernels (M02); `dimPoly_univ` (M12).

**Notation.** `L ⊂ ℝⁿ` compact with interior points, `S = toCn(L) ⊂ ℂⁿ`, `ι : ℝⁿ → ℂⁿ` the inclusion `toCn`, `V(z) = polyEnvelope S 0 (z) = sup{m⁻¹ log|p(z)|² : m ≥ 1, deg p ≤ m, |p| ≤ 1 on S, p(z) ≠ 0}`, assumed continuous on `ℂⁿ`. `N_k = dimPoly ℝⁿ k = C(n+k,n)`. The measure `μ` on `ℝⁿ` is finite with compact support `L`, and no polynomial `≠ 0` vanishes `μ`-a.e. (`IsWeightedMeasure`).

## Steps
**E1.** `complexification ℝⁿ = ℂⁿ`: a polynomial that vanishes on `ℝⁿ` is `0` (`MvPolynomial.funext`), and it vanishes everywhere.

**E2.** `supp(dx|_Ω) = closure Ω`. `⊆` is `support_domainMeasure_subset`. `⊇`: `x ∈ closure Ω`, `U` an open neighbourhood of `x`; `U ∩ Ω` is open and not empty, so it has positive measure.

**E3.** `v_{L,0} = V`, where `v_{L,0}(z) = extremal L 0 z = sup{u(z) : u Lelong, u ≤ 0 on L}`.
* `V` is itself one of the functions `u`. Continuous, so upper semicontinuous; sub-mean on circles (`isSubmean_polyEnvelope`); `V ≥ 0` (`le_polyEnvelope`, the constant 1 is a competitor); `V ≤ log(1+|z|²) + C` (`HasGrowthBound.hasLogGrowth`, with `HasGrowthBound` from an interior point of `L`); `V ≤ 0` on `S` (`polyEnvelope_le_of_mem`). So no approximation of `max(m⁻¹log|p|², b)` is needed.
* Every such `u` satisfies `u(z) ≤ V(z)`: `IsLelong.le_of_bernsteinWalsh` with `D = e^{V(z)/2} ≥ 1`. Its hypothesis: if `deg p ≤ k`, `k ≥ 1`, `|p| ≤ B` on `L`, then `|p(z)|² ≤ B² e^{kV(z)}` (`sq_norm_le_mul_exp_polyEnvelope` with `M = B²`), that is `|p(z)| ≤ B·D^k` (`B ≥ 0` because `L ≠ ∅`). Conclusion: `u(z) ≤ 2 log D = V(z)`.
* So the set has the maximum `V(z)`, and `sSup` has no junk value.

**E4.** `extremalReg L 0 = V`: by E1 the filter `𝓝[complexification ℝⁿ] z` is `𝓝 z`, and `V` is continuous: `limsup = lim`.

**E5.** Let `ν` be an equilibrium measure (`IsEquilibriumMeasure n univ L 0 ν`): finite, not `0`. The chart `W = ℂⁿ`, `F = h = id` is regular, by E1. `isMongeAmpere` with `Ω' = ℂⁿ`: if `u_j` are smooth psh on `ℂⁿ` and decrease to `V`, then `∫ f (n!/πⁿ) det H(u_j) → ∫ f(ι x) dν(x)` for `f ∈ C_c(ℂⁿ)`. Multiply by `ν(ℝⁿ)⁻¹`: the image `μeq` in `ℂⁿ` of the probability `ν(ℝⁿ)⁻¹ν` satisfies `IsMongeAmpereLimit V c μeq` with `c = ν(ℝⁿ)⁻¹ n!/πⁿ`. (`tendsto_bergman` does not ask anything of `c`.)

**E6.** The image `ι_*μ`. For a complex polynomial `p` let `p₁`, `p₂` be the real polynomials with the real and imaginary parts of the coefficients (`coeffPart`, M13). At a real point `|p(ιx)|² = p₁(x)² + p₂(x)²` (`eval_coeffPart`).
* Admissible in degree `k`: `|p|²` is integrable, because `p₁, p₂ ∈ L²(μ)`; if `p ≠ 0`, one of `p₁, p₂` is not `0` as a polynomial, so not `0` as a function on `ℝⁿ`, so `∫|p|²dι_*μ = ∫p₁² + ∫p₂² > 0` (`IsL2Space.integral_sq_pos`).
* Bernstein–Markov on `S`, if `L = supp μ`: for real `q ∈ H_k` and `x ∈ supp μ`, `q(x)² ≤ K_k(x,x)∫q² ≤ C_ε e^{εk}∫q²` (`IsKernel.sq_le` and the hypothesis `BernsteinMarkov`, the same constant). Add for `p₁`, `p₂`.

**E7.** `K_k(x,x) = B_k(ιx)`, the Bergman function of an orthonormal basis of the complex polynomials of degree `≤ k` in `L²(ι_*μ)`: both are the smallest `T ≥ 0` with `|p(ιx)|² ≤ T∫|p|²` for all `p`. `≥`: `IsPolyONB.bergmanFun_le` and `IsKernel.sq_le` for `p₁, p₂`. `≤`: `IsPolyONB.sq_norm_le` for the polynomial `K_k(x,·)`, whose square integral and whose value at `x` are `K_k(x,x)`: `K_k(x,x)² ≤ B_k(ιx)K_k(x,x)`; if `K_k(x,x) = 0` there is nothing to prove, since `B_k ≥ 0`.

**E8. Theorem.** If `V` is continuous and `L = supp μ` has interior points (it is compact, because `μ` is carried by a compact set), then `BermanBoucksomWittNystrom n univ μ 0 K`. Let `f ∈ C_c(ℝⁿ)`; `F(z) = f(Re z) max(0, 1-|Im z|)` is in `C_c(ℂⁿ)` and `F∘ι = f`. `tendsto_bergman` for `ι_*μ`, `S`, `φ = 0`, `μeq`, `F`, with E5–E7: `N_k⁻¹∫ f K_k(x,x)dμ = #(Idx n k)⁻¹∫ F B_k dι_*μ → ∫F dμeq = ν(ℝⁿ)⁻¹∫f dν`. Remaining hypotheses: `S` is compact and in `ι(ℝⁿ)`; `ι_*μ(Sᶜ) = 0` (the complement of the support is null, `ℝⁿ` is second countable); `μeq` is a probability carried by `ι(ℝⁿ)`.

**E9.** `L = closure Ω` for a smooth bounded convex domain: compact, with interior points, E2, and `V` is continuous by `continuous_polyEnvelope_convex`. The hypothesis `BernsteinMarkov` is part of the statement `BermanBoucksomWittNystrom`; the two theorems obtain it from `IsSmoothConvexDomain.bernsteinMarkov`.

## Implementation notes
* Everything is proved as written above. The statements and this text were checked by an independent agent before the proofs (`reviews/rv5_convex_equilibrium.md`), and another one read the final Lean text (`reviews/rv6_convex_final.md`).
* `M = ℝⁿ` is the set `univ`, so the measures are on the subtype; `toCnVal` is its inclusion in `ℂⁿ`. `coeffPart` and three lemmas on it are now public in `Extremal/Proposition7`.
* After the review the compactness of `L` was removed from the hypotheses of `bermanBoucksomWittNystrom_univ`.

**Existence.** That `ν` exists is not proved here. In MR4348905 it is proved after the commit copied here (`ca00947`, `PolyInterp/Equilibrium/Existence.lean`), for a definition with the chart `id` only; here the definition is for all holomorphic charts, and one would need in addition the change of variables of `det H` under a biholomorphic map.
