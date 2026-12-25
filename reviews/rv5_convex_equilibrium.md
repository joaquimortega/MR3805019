# rv5. Referee report: M17 `Convex/Equilibrium` (before the proofs)

Text reviewed: `blueprint/M17_ConvexEquilibrium.md`; `RealSampling/Convex/Equilibrium.lean` of 25 Dec 2026, 18:16 (with `toCnVal`; all the proofs are `sorry`).

## Verdict

**ACCEPTED. The proof on paper is correct and complete, the 11 statements and the definition `toCnVal` are true and well typed, and the final theorem is the hypothesis `hBBW` of the two theorems of `Main.lean`. No statement must change.** There is no circularity. After `hBBW` is removed, no theorem of the literature is a hypothesis of `theorem4_density` or `exists_equilibrium_bounds_convex`; they still speak of a given `ν` with `IsEquilibriumMeasure`, whose existence is not proved in this repository (section C).

Optional remarks: `hL` in `bermanBoucksomWittNystrom_univ` is superfluous (harmless); some small details are not written in E6–E8 (section A).

**What Lean checked, and what I only read.** E1, E3, E4, E5, and E9 from the general theorem, have complete proofs in `scratch/ref/A.lean` (they compile; the proof of E9 uses the `sorry` statements for E2 and E8). E2, E6, E7 and E8 were checked by reading only.

## A. The proof on paper

| Step | Verdict | Check |
|---|---|---|
| E1 | true | Lean: `ref_E1`. Also for `n = 0`. |
| E2 | true | Read. `support_domainMeasure_subset` exists, for every `Ω`. The other inclusion needs only that `Ω` is open (`IsSmoothConvexDomain.isOpen`). For `n = 0`, `Ω` is the point and the statement holds. |
| E3 | true | Lean: `ref_E3a`, `ref_E3`. Details below. |
| E4 | true | Lean: `ref_E4`. `𝓝 z` is not the trivial filter; `Tendsto.limsup_eq`. |
| E5 | true | Lean: `ref_E5`. The chart `id` on `univ` gives exactly `IsMongeAmpereLimit`, with `c = (ν ℝⁿ)⁻¹ n!/πⁿ`. |
| E6 | true | Read. See the details not written. |
| E7 | true | Read. `IsKernel.sq_le`, `IsKernel.diag_eq`, `IsKernel.diag_nonneg`, `IsPolyONB.bergmanFun_le` (needs `0 ≤ M`), `IsPolyONB.sq_norm_le` have the statements used. True for each `k`, also `0`, and each `x`, also outside the support. |
| E8 | true | Read. All the hypotheses of `tendsto_bergman` are obtained: table below. |
| E9 | true | Lean: `ref_E9` (from the general theorem and E2). |

**E3.** `V` is in `lelongBelow`: upper semicontinuity, the circle means (literally the same formula as in `IsSubmean`), `0 ≤ V`, growth `log(1+‖z‖²)+C` with coefficient 1, `V ≤ 0` on `L`. For the upper bound, `D = e^{V(z)/2} ≥ 1` and `|p|² ≤ B² e^{kV}` give `|p(z)| ≤ D^k B`; the conclusion of `IsLelong.le_of_bernsteinWalsh` is `u z ≤ 2 log D = V z`. The factor 2 is right. `B ≥ 0` because `L ≠ ∅`, so `B < 0` cannot occur. The supremum is a maximum, so `sSup` has no junk value. In `polyEnvelope` the points with `p(z) = 0` are excluded and `m ≥ 1`, so `Real.log 0` and division by 0 do not occur; the set is not empty (constant 1) and is bounded (`HasGrowthBound`). `L` empty is excluded by `hi`. The case `n = 0` is treated in `le_of_bernsteinWalsh` and gives `V = 0`.

**E5.** `mongeAmpereDensity = (n!/πⁿ) det.re`; `RealSampling.toCn`, `complexHessian`, `mongeAmpereDensity` and `Pluripotential.toCn`, `complexHessian`, `maDensity` are equal by `rfl` (Lean, in a `module`). `ν ≠ 0` finite gives `(ν univ)⁻¹ ≠ ⊤` and a probability; `integral_smul_measure` gives exactly the factor `(ν univ)⁻¹.toReal`.

**E8, hypotheses of `tendsto_bergman`.**

| Hypothesis | Source |
|---|---|
| `IsFiniteMeasure (μ.map toCnVal)` | `IsWeightedMeasure.isFiniteMeasure` |
| `hK`, `hKr` | image of `L` by a continuous map; `S ⊆ range toCn` |
| `hμ : _ Sᶜ = 0` | `Measure.measure_compl_support` (found by Lean on the subtype `univ`), `hs` |
| `hφ`, `hgr`, `hV` | constant; `hasGrowthBound_of_interior hi`; hypothesis |
| `hBM`, `he` | E6; `IsAdmissible.exists_isPolyONB` for every `k` |
| `IsProbabilityMeasure`, `hμr` | `ν` finite and not 0; the image is in `range toCn`, closed |
| `hμeq` | E5; nothing is asked of `c` |
| `hf`, `hfc` | `F(z) = f(Re z) max(0, 1-‖Im z‖)`; support in `{Re z ∈ supp f, ‖Im z‖ ≤ 1}`, bounded |

**Details not written in the document (no gap, but the Lean proof needs them).**
1. `weightedMeasure μ (fun _ ↦ 0) k = μ` (`weightedMeasure_zero`) and `exp(-(k·0)) = 1`, in E6, E7, E8.
2. E6, E7: elements of `polySpace` are functions; for `K_k(x,·)` take a real polynomial of degree `≤ k` that represents it, and map it to `ℂ`.
3. E8: `dimPoly_univ` is `(k+n).choose n`, `card_idx` is `(n+k).choose n`: `add_comm`. The equality of the two sequences holds for all `k`, also `k = 0`.
4. E8: `reCn`, `imCn` are not `@[expose]`: use `reCn_toCn`, `imCn_toCn`, `toCn_reCn_add_I_smul` (public). `norm_toCn` is private in `Pluripotential/Equilibrium.lean`, public in `RealSampling/Geometry/Charts.lean`.
5. E8, E6: `integral_map` needs `toCnVal` measurable (continuous) and the integrand continuous on `ℂⁿ`.

## B. The statements

| Statement | Verdict |
|---|---|
| `toCnVal` | right: `toCn` of the point; `@[expose]`, so it unfolds in other modules |
| `complexification_univ` | true (Lean) |
| `IsSmoothConvexDomain.support_domainMeasure` | true; convexity is not used |
| `isLelong_polyEnvelope` | true (Lean); compactness of `L` is rightly absent |
| `extremal_eq_polyEnvelope` | true (Lean); `hL` is necessary for the proof |
| `extremalReg_eq_polyEnvelope` | true (Lean) |
| `IsEquilibriumMeasure.isMongeAmpereLimit` | true (Lean); the constant is `(↑n! : ℝ) / π ^ n`, no division in `ℕ` |
| `IsWeightedMeasure.isAdmissible_map` | true, for all `k` |
| `BernsteinMarkov.hasBernsteinMarkov_map` | true; `L` is found from `hs` |
| `IsPolyKernel.diag_eq_bergmanFun` | true |
| `bermanBoucksomWittNystrom_univ` | true; `hL` superfluous, see below |
| `IsSmoothConvexDomain.bermanBoucksomWittNystrom` | true, also for `n = 0`; `1 ≤ n` is rightly absent, because Bernstein–Markov is a premise inside the definition |

* **Types and binders.** The file elaborates with only the `sorry` warnings. With `pp.numericTypes` all the weights are `(0 : ℝ)`. The implicit `L`, `K`, `μ`, `n` are inferred in the uses (`ref_E9`, the two examples with `Main`).
* **Literal agreement.** With `RealSampling.Main` imported, Lean accepts `theorem4_density hn hΩ hK hΩ.bermanBoucksomWittNystrom hν hΛ` and `exists_equilibrium_bounds_convex hn hΩ hK hΩ.bermanBoucksomWittNystrom hν`.
* **`hL`.** `IsWeightedMeasure`, a premise inside `BermanBoucksomWittNystrom`, gives a compact set that carries `μ`; the support is closed and inside it, so `L` is compact (Lean: `ref_hL`). `hL` may stay, it costs nothing to the user.
* **Not vacuous.** The outer hypotheses hold for `μ = domainMeasure Ω`, `L = closure Ω`; the unit ball is an `IsSmoothConvexDomain` for every `n` (Lean). The inner premises hold too: `hasAlgebraicDimLE_univ`, `isWeightedMeasure`, `exists_isPolyKernel`, and `bernsteinMarkov` for `n ≥ 1`. The conclusion is for every `ν` with `IsEquilibriumMeasure`: see C for its existence.

## C. Circularity and remaining assumptions

* The transitive imports of `Convex/Equilibrium.lean` (61 modules of this repository) do not contain `Main`. In them `BermanBoucksomWittNystrom` occurs only in its definition (`RealSampling/Equilibrium.lean`) and in the new file. No `axiom`, `native_decide`, `implemented_by`. So `Main.lean` can import the new file.
* Only `propext`, `Classical.choice`, `Quot.sound`: `tendsto_bergman`, `continuous_polyEnvelope_convex`, `hasGrowthBound_of_interior`, `IsLelong.le_of_bernsteinWalsh`, `IsSmoothConvexDomain.bernsteinMarkov`, `IsSmoothConvexDomain.exists_limit_bounds`, `dimPoly_univ`, `eval_coeffPart`, and the two theorems of `Main.lean`.
* `Pluripotential/*.lean` and `Pluripotential.lean` are identical to commit `8deeb91d` of MR4348905 (diff), as `SOURCE.md` says.
* After `hBBW` is removed the hypotheses are `hn`, `hΩ`, `hK`, `hν` (and `hΛ`): data and definitions, no result of the literature.
* **`hν`.** The existence of `ν` for the definition with all the charts follows from Bedford–Taylor and the invariance under biholomorphic maps, and is not proved here. The documentation must continue to say it. The last paragraph of the blueprint is right. The new theorem `exists_mongeAmpereMeasure` of the MR4348905 worktree (I read only its statement; its proof was not reviewed here) allows sequences on open subsets, so, if it is correct, what is missing is the change of variables for a chart `F` (with a smooth inverse); this is outside the present task.

## To update when `hBBW` is removed
`Main.lean`: docstring of the file. `README.md`, section "The hypothesis from the literature", and the status paragraph (line 60): five statements, not seven (`theorem1`, `exists_equilibrium_bounds`, `theorem2_density`, `theorem5`, `theorem5_general`). `formalization.yaml`: `literature_dependencies` of the two theorems. `RealSamplingChallenge.lean` (two occurrences of `hBBW`) and the comparator run. `RealSampling.lean`: import of the new module.

## How it was checked
Reading of `Defs.lean`, `Equilibrium.lean`, `Main.lean`, `Siciak.lean` (the final part and the theorem used), the statements used of `Hilbert/Kernel.lean`, `Hilbert/OffDiagonal.lean`, `Convex/*`, `Proposition7.lean`, and of `Pluripotential/{Defs,Envelope,Comparison,ConvexBody,Gram,Equilibrium}.lean`. The proof of `tendsto_bergman` was taken as correct. Two runs of `scripts/lbuild --file`: `scratch/ref/A.lean` (copy of the statements, same `module` header, plus `Main` and the proofs `ref_*`) and `scratch/ref/B.lean` (axioms, `ref_hL`, unit ball). Both without errors. The proofs `ref_E1`, `ref_E3a`, `ref_E3`, `ref_E4`, `ref_E5`, `ref_E9` can be used in the final file.
