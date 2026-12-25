VERDICT: CORRECT AND ACCEPTED (mathematics and all Lean statements; no statement has to change). Some repairs of organization (private theorems, imports, one library layer) are needed before the files can be written as planned; see section 3.

# Referee report 3: `blueprint/M19_CompactSmooth.md` and its Lean statements (job BBWN-D)

Independent referee; I wrote none of the text or statements. Base: commit 907129f of the worktree `bbwn-b`.

**Strongest evidence.** `scratch/ref3_all.lean` (1452 lines, of which about 550 repeat `ChartNull`/`Algebra` and 110 repeat two private proofs) contains proofs of **all 11 statements that have `sorry`**, along the lines of M19, without `sorry`: `#print axioms` gives only `propext, Classical.choice, Quot.sound`, and at its end `example : type_of% @<statement> := @<my proof>` checks that they are the statements of the project. So the main claim is true as Lean reads it, and each statement follows from those before it. What Lean cannot check (that the statements say what the paper needs; hypotheses; examples) is in sections 1, 2 and 4.

## 1. Table

| Item | Verdict | How checked |
|---|---|---|
| Step 1, G_a maps into X, is an immersion | correct | Lean (`ref3_immersed`) |
| Step 1, `ChartNull`/`Algebra` use only `isOpen`, `differentiableOn`, `injective_fderiv`, values in X | correct | Lean: mechanical change of the two files (`ref3_immersion.lean`) |
| (I) from `IsCover` | correct | Lean (`ref3_I`, 5 lines) |
| Step 2, density of M ∩ X° | correct | Lean (in `ref3_cover`) |
| Lemma 3.1 | correct | Lean (`ref3_liouville`, `ref3_growth`) |
| Lemma 3.2 | correct | Lean (`ref3_prod`) |
| Proposition 3.3 | correct | by hand, and Lean (`ref3_density`) |
| Proposition 4.1 | correct, two small omissions in the text | by hand, and Lean (`ref3_locallyBounded`) |
| 4.2 | correct, also if X is singular along M | by hand, and Lean (`ref3_near`) |
| 4.3 | correct; `extremal_eq_envelope` itself cannot be used (circular) | Lean (`ref3_II`) |
| n = 0, m = 0, C < 0, S = ∅, E = ∅ | no problem | by hand; the Lean proofs have no case distinction for them |
| `Immersion.lean` (2 statements) | true, right hypotheses; wrong place (P1) | Lean |
| `Trace.lean` (2) | true, right hypotheses | Lean |
| `Density.lean` (1) | true; `hY` is redundant | Lean |
| `LocallyBounded.lean` (1) | true, right hypotheses | Lean |
| `CompactSmooth.lean` (3) | true; `hMne` not needed in the second | Lean |
| `theorem2_exists`, `theorem5_exists` | true, faithful, consistent with the old theorems; `hMne` necessary | Lean (`ref3_t2`, `ref3_t5`, `ref3_empty`, `ref3_empty_hyp`) |
| Between the statements: measurability, `vol n M`, Bernstein-Markov, support | nothing is missing | Lean (`ref3_eu`, 12 lines) |
| Size | too high: about 750-850 new lines | from the scratch files |

## 2. The proof, line by line (with what was only sketched)

**Step 1.** For p ∈ I(M), p∘G_a is analytic near the closed polydisc and 0 on the real cube, so 0 (`eqOn_zero_polydisc_of_real`): the image is in X. Differentiating `IsComplexChart.proj_complex` gives L∘dG_a(z) = id at the points of the open polydisc. `ChartNull` uses the open image and the inverse h nowhere; `Algebra` uses the chart only in `eq_of_isHolChart` (r = n) and `volume_zeros_eq_zero`. n = 0: ℂ⁰ has volume 1, so "null" means "empty"; M is finite, X = M, D is a constant ≠ 0.
**Step 2.** Shortest form: if D∘π∘G_a = 0 on the cube of radius r ≤ ρ, the same lemma gives 0 on the polydisc of radius r, which has positive measure: against step 1. No limit argument is needed.
**3.1.** The Riemann extension theorem is used with U = univ and the family with one member `polyEval D`; its hypotheses (`DifferentiableOn` off the zeros, local bounds) are exactly what is available. The bound passes to the extension because {D ≠ 0} is dense (its complement is a null set). Liouville: `exists_mvPolynomial_approx` with N = c, R = k+1 gives polynomials p_k of degree ≤ c with p_k → f at every point; the space of these functions is finite dimensional, so closed. The sign of C plays no role.
**3.2.** Two systems of sheets at x differ by a permutation (`injective`, `surjective`, `mem`, `proj`). Growth: |h(σ_i x)| ≤ |C|(1+|C'|)^c(1+|x|)^c, so the coefficients are ≤ A^d(1+|x|)^{cd}.
**3.3.** Correct as written. G is dense, the ultrafilter exists; η_i need not be on X or in X°; if I = ∅, p = 1. "Holomorphic in the sheets" is a local statement, so connectedness of the ball is not needed: if σ_i(x) ∈ Y use that Y is open in X°, if not, that σ_i(x) ∉ closure(Y). R(y_1) for D(πy_1) = 0 is right: q_j is continuous on ℂⁿ and p(y_1) = 1 is fixed during the limit. R(y_1) = 0 because R = 0 on S₀ and y_1 is in the Zariski closure of S₀.
**4.1.** All the constants are right (3ρ, 2ρ, κ, 1-κc; c ≤ 1 and s ≥ 0 are used where different c are replaced by the minimum c_*). Omissions: (a) y' ∈ Y near y must be on the *same* sheet; true, because σ(ball) is open in X (`IsSheets.isHolChart`, `exists_isOpen`). (b) sup_E v is a maximum (E compact, not empty as d ≥ 1); with v(e_0) = max: if v(e_0) ≤ 0 nothing is to prove, otherwise s = v(e_0) gives c_*s ≤ C_*. The last step is right: {v ≤ C_*/c_* + L∘π}, L = 2log max(1,|·-a|/r), is closed and contains X°, so X.
**4.2.** `exists_norm_chart_le`, `exists_bernsteinWalsh_chart`, `exists_complexChart`, `IsLelong.le_of_bernsteinWalsh` have the hypotheses compact, `IsSmoothSubmanifold`, `HasAlgebraicDimLE` only (`IsNonsingularVariety` first appears in `proposition7`), so they hold if X is singular along M. They bound u only on the image of G_a. For a ∈ X° this image is a neighbourhood of a in X (dG_a(0) = dσ_i∘d(π∘G_a)(0), so d(π∘G_a)(0) is invertible). For a ∈ M∖X° it is not, and there 4.1 is really needed.
**4.3.** For u ∈ `lelongBelow univ 0`: a smoothing w ≥ u-1, w < 0 on M; v ∈ 𝒞 with v ≥ w; u ≤ v+1 ≤ B+1.

## 3. Problems, by gravity

**Blockers: none. Errors in mathematics: none.**

**P1 (major, organization). `Immersion.lean` cannot be filled where it is.** `exists_isCover_of_isImmersedIn` needs the private lemmas of `Algebra.lean`, which it imports, and `ChartNull` needs `IsImmersedIn` before. Repair (tested in `scratch/ref3_immersion.lean`, about 30 changed lines, no public statement changes): move `IsImmersedIn` and `IsHolChart.isImmersedIn` to `ChartNull.lean` (or `Defs.lean`); state its private lemma and the two theorems for `IsImmersedIn` and derive `IsHolChart.exists_independent`, `IsHolChart.volume_eq_zero` in one line each; the same for `eq_of_isHolChart` and `volume_zeros_eq_zero` in `Algebra.lean`; prove `exists_isCover_of_isImmersedIn` there with the present proof of `exists_isCover`, which becomes
`let ⟨π, D, d, hX, _⟩ := exists_isCover_of_isImmersedIn hS hdim hF.isImmersedIn hW; ⟨π, D, d, hX⟩`. Then `Immersion.lean` is not needed (remove it from `Pluripotential.lean`).

**P2 (major, organization). Two theorems that are needed are private:** `exists_bernsteinWalsh_chart` (`RealSampling/Extremal/Proposition7.lean`; `CompactSmooth.lean` also has to import that file) and `exists_smooth_of_mem_lelongBelow` (`RealSampling/Variety/Convergence.lean`). Delete the word `private`; the statements stay. In 4.3 the text should cite the second one, not `extremal_eq_envelope`, whose hypothesis is the bound that is being proved.

**P3 (minor, layers). `exists_mvPolynomial_approx` (Taylor polynomials) is in `RealSampling/Extremal/SiciakAux.lean`,** and no file of `Pluripotential/` imports `RealSampling/`. The library is said to be independent of the paper. Either move `taylorPart`, its two lemmas and this theorem to a file of `Pluripotential/` and keep the old name as a one-line consequence, or repeat about 30 lines in `Trace.lean`. (My test imports `SiciakAux`; there is no cycle, but do not leave it so.)

**P4 (minor). Imports.** `Trace` needs `TauCeti.Analysis.Complex.RiemannExtension` and the file of P3; `Density` needs `Pluripotential.Gram` (`continuous_polyEval`), `Variety.BernsteinWalsh` (`IsCover.exists_mem_goodPart`) and `Variety.CoverDim` (`exists_polyEval_comp`); `CompactSmooth` needs `RealSampling.Extremal.Proposition7`.

**P5 (minor, optional). Hypotheses that are not needed.**
- `IsCover.zariskiHull_subset_closure`: `hY` follows from `hYo`; delete `(hY : Y ⊆ goodPart (zariskiHull S) π D)`.
- `exists_forall_lelongBelow_le`: `hMne` can be deleted (for M = ∅ also X = ∅): tested, `ref3_II'`.
- `hMne` **is necessary** in `exists_isRegularChart`, `existsUnique_isEquilibriumMeasure`, `theorem2_exists`, `theorem5_exists`: for M = ∅ all the other hypotheses hold and there is no ν, because the only measure is 0 (Lean: `ref3_empty_hyp`, `ref3_empty`).

**P6 (optional, a better statement).** In `theorem2_exists` and `theorem5_exists` ν is chosen after μ and K, although it does not depend on them. By uniqueness this is equivalent, but the reader sees it better with ν first. Tested (`ref3_t2'` in `scratch/ref3_opt.lean`):
```lean
theorem theorem2_exists {M : Set (Rn m)} (hM : IsCompact M) (hMne : M.Nonempty)
    (hs : IsSmoothSubmanifold n M) (ha : HasAlgebraicDimLE n M) :
    ∃ ν : Measure M, (IsEquilibriumMeasure n M univ (fun _ ↦ 0) ν ∧
        ∀ ν' : Measure M, IsEquilibriumMeasure n M univ (fun _ ↦ 0) ν' → ν' = ν) ∧
      (∃ D : ℝ≥0, 0 < D ∧ (ν univ)⁻¹ • ν ≤ D • vol n M ∧ vol n M ≤ D • ((ν univ)⁻¹ • ν)) ∧
      ∀ (μ : Measure M) (K : ℕ → M → M → ℝ), IsVolumeForm n M μ →
        IsPolyKernel M μ (fun _ ↦ 0) K → ∀ Λ : ℕ → Finset M, IsSampling M μ (fun _ ↦ 0) K Λ →
          LiminfGE (fun k ↦ countingMeasure (dimPoly M k) (Λ k)) ((ν univ)⁻¹ • ν) ∧
            ∀ Ω : Set M, vol n M (frontier Ω) = 0 → ν Ω / ν univ ≤
              liminf (fun k ↦ (((Λ k : Set M) ∩ Ω).ncard : ℝ≥0∞) / dimPoly M k) atTop
```
and `theorem5_exists` in the same way (`ref3_t5'`, tested).

**P7 (texts to update at the end).** README lines 33 and 57 (they say that for compact smooth M this is not proved); the docstring of `IsEquilibriumMeasure`, and its copy in `RealSamplingChallenge.lean`; `formalization.yaml`, the Challenge/Solution files and `comparator/*.json`: add `existsUnique_isEquilibriumMeasure`, `theorem2_exists`, `theorem5_exists`.

## 4. Attempts to refute the main claim (by hand)

- **y³ = x⁴**: the real curve y = x^{4/3} is C¹ and not C², so `IsSmoothSubmanifold` excludes it.
- **X singular at a point of M**: M = {(x²+y²)² = 2x(3x²+y²)} ⊂ ℝ², the image of the circle by (c,s) ↦ (c-2)(c-1, s). The map is injective on the circle, with derivative ≠ 0 (the quotient of the coordinates is -tan(θ/2)), so M is a compact smooth curve. The points (1,0), (2,±i√3) of the complex circle all go to 0: X has a triple point at 0 ∈ M, with one real smooth branch and two conjugate ones (tangent cone 2x(3x²+y²)). The image of G_0 is only the real branch; the values of the extremal function on the other two branches near 0 are positive and bounded. So the bound near 0 does not come from 4.2 and does come from 4.1. The claim holds. This would be a good example for the text.
- **Reducible X**: two disjoint circles; X° is not connected and X is not irreducible. 4.1 does not use connectedness; each open and closed part of X° that contains M ∩ X° is all of X° by 3.3. The claim holds.
- **Points far from M, isolated real points**: M = the oval of y² = -x²(x-1)(x-2); X has the node (0,0), an isolated real point. Bounded there by the last step of 4.1.
- **A component that meets M only in few points**: it can meet *one connected component* of M in few points (a circle through the isolated point above, added to M), but not M. Each connected component M_j of M is an analytic connected manifold, so its Zariski closure is irreducible, of dimension n; there are finitely many, and X is the union of these closures. So all the components of X have dimension n and contain some M_j. This is a direct proof of the remark in the heading of M19.
- **Where the proof would stop**: M with parts of different dimensions (a circle and a point): the point is not in closure(M ∩ X°), so 3.3 does not apply. `IsSmoothSubmanifold n` excludes it.

## 5. Size and simplifications

Realistic: about **750-850 new lines**, not 1000-1600. In my tests, not polished: `Trace` 165, `Density` 155, `LocallyBounded` 185, `CompactSmooth` 235, `Main` 10, changes in `ChartNull`/`Algebra` 30, plus 0-80 for P3. The files `scratch/ref3_{immersion,trace,density,bounded,compact,end}.lean` can be used as they are for the first version; they need the linter pass (long lines, names, unused variables).
1. **Circles instead of balls in 4.1.** Instead of the mean on B(z,2ρ), use `IsSmoothPshOn.le_circle_integral` on the circle z+e^{iθ}(x'-z), which passes through x': for 0 ≤ θ ≤ δ the points are in the good ball, so v(σ(z)) ≤ (1-cδ/2π)s + C + C_1. No volumes of balls and no integration on ℂⁿ; n = 0 is not a special case.
2. **3.3 is needed only once in 4.1**: with Y = the good points, X ⊂ closure(Y) gives Y = X° *and* the density of X°. The second application (Y = X°) can go.
3. Step 2 and "G_a maps into X" are both `eqOn_zero_polydisc_of_real`.

## 6. Verified, and only believed
- Verified in Lean: section 1, column "Lean"; the axioms of `exists_isEquilibriumMeasure`, `IsEquilibriumMeasure.unique`, `exists_equilibrium_bounds`, `theorem2_density`, `theorem5` (only the three standard ones).
- Verified by hand: sections 2 and 4; the equation of the example also numerically.
- Taken as given: the definitions `IsEquilibriumMeasure`, `IsLelong`, `IsRegularChart` say what the paper means (accepted in the previous reviews; I read them and saw no problem); the theorems on varieties of BBWN-B, whose proofs I did not read again. The line counts for the final version are an estimate from the scratch files.
