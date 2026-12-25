# rv6. Final referee report: Theorem 4 without the hypothesis `BermanBoucksomWittNystrom`

Text reviewed: commit `b582358` of `impl/bbwn`, compared with `d47219d`.

## Verdict

**ACCEPTED. The claim is true.** `theorem4_density` and `exists_equilibrium_bounds_convex` are proved without `hBBW` and without another assumption from the literature. Their statements differ from the old ones only by the removed hypothesis. No definition changed, and the other five theorems keep their statements with `hBBW`. No blocker, no major finding, nothing to change in a Lean statement or proof. The findings are about texts: six minor, two nits.

What remains assumed, as the documents say: `ν` is a given measure with `IsEquilibriumMeasure`; its existence is not proved in this repository.

## Findings

**1. (minor) `blueprint/M17_ConvexEquilibrium.md`, last paragraph.** "In MR4348905 it is proved" is true only on its branch `impl/bbwn` (commit `2f0724b`, `PolyInterp/Equilibrium/Existence.lean`). Its main checkout is at `8deeb91`, the commit cited in `SOURCE.md`, and the README there says that existence is *not* proved. Corrected text (or merge that branch first and cite the merged commit):

> **Existence.** That `ν` exists is not proved here. In MR4348905 it is proved after the commit copied here (`2f0724b`, `PolyInterp/Equilibrium/Existence.lean`), for a definition with the chart `id` only; here the definition is for all holomorphic charts, and one would need in addition the change of variables of `det H` under a biholomorphic map.

**2. (minor) `Pluripotential/SOURCE.md`.** "The paper uses `tendsto_bergman`, `hasGrowthBound_of_interior` and `continuous_polyEnvelope_convex`" is incomplete: `Convex/Equilibrium.lean` also uses lemmas on the envelope, on orthonormal bases and on `toCn`, `reCn`, `imCn`. The copied `BLUEPRINT.md` cites files that are not in this repository. Corrected text for the last two sentences:

> The main results used, in `RealSampling/Convex/Equilibrium.lean`, are `Pluripotential.tendsto_bergman`, `Pluripotential.hasGrowthBound_of_interior` and `Pluripotential.continuous_polyEnvelope_convex`, with elementary lemmas on the envelope (`Envelope`), the Bergman function (`Gram`) and the inclusion of `ℝⁿ` in `ℂⁿ`. The files `PolyInterp/…`, `reviews/…` and `workers/…` named in `BLUEPRINT.md`, and the reviews of these files (`reviews/bbwn_plan_check.md`, `optionA_check.md`, `statements_A.md`, `statements_B.md`, `final_bbwn.md`), are not in this repository; the reviews are in that one.

**3. (minor) `README.md`, table "Repository", row `reviews/`.** "before the implementation" is false for this report. Corrected text:

> | `reviews/` | independent reviews: statements and proof documents before the implementation (rv1–rv5), and the final text of Theorem 4 without the hypothesis (rv6) |

**4. (minor) `formalization.yaml`.** `review.notes` and `automation` describe only the first version (23 December), but `reviewers` lists rv5 and rv6.
* `review.notes`, after the first sentence, add: "The final Lean text of the convergence theorem on convex domains was reviewed after the implementation (rv6)."
* `automation`, first `tool_setup`: "Four independent referee agents reviewed the statements and the proof documents" → "Independent referee agents reviewed the statements and the proof documents (four for the first version, one before and one after the proofs for the theorem on convex domains)".
* `wall_time`: "one day (23 December 2026)" → "one day (23 December 2026) for the first version; the theorem on convex domains was added on 25 December 2026".
* To be checked by the coordinator: `README.md` (last line) and the second `tool_setup` say that the implementation is by Claude Sonnet 5.6. I cannot see whether this is true for `Convex/Equilibrium.lean`.

**5. (minor) `blueprint/QUALITY_PASS.md`, item `check_statements.py`.** (Not a count, so perhaps not in the current update.) "with one exception: `lemma8`" is no longer true for the present tree. Add after that sentence:

> After this pass (25 December 2026) `theorem4_density` and `exists_equilibrium_bounds_convex` lost the hypothesis `BermanBoucksomWittNystrom`.

**6. (minor) `RealSampling/Equilibrium.lean`, docstring of `BermanBoucksomWittNystrom`, and `README.md`.** "This is the only result of the literature that is not proved here in general" is literally false: the docstring of `IsEquilibriumMeasure` in the same file says that the existence of `ν` (Bedford and Taylor) is not proved here. (The old text had the same defect; the module docstring has the right words.) Corrected text of the third and fourth sentences:

```
the normalized Bergman measures `N_k⁻¹ B_k μ` converge to the normalized equilibrium measure. This
is the only result of the literature that is used as a hypothesis here, in the main theorems on
varieties. For Lebesgue measure on a smoothly bounded convex domain it is proved
(`IsSmoothConvexDomain.bermanBoucksomWittNystrom`). In the reference the ambient space is a compact
```

The generated challenge file copies this docstring, so it must be generated again. In the README, after "its existence (Bedford and Taylor) is not proved.": "All the other results that the paper quotes are proved" → "Apart from this, all the other results that the paper quotes are proved".

**7. (nit) `RealSampling/Convex/Equilibrium.lean`, docstring of `extremal_eq_polyEnvelope`.** The condition is missing. Corrected text:

```
/-- **Siciak**: the extremal function of the Lelong class is the envelope of the polynomials, if
this is continuous. -/
```

Second paragraph of the module docstring:

```
The convergence of the Bergman measures is `Pluripotential.tendsto_bergman`, which is stated with
the envelope of the polynomials on `ℂⁿ`. If the envelope is continuous, it belongs to the Lelong
class, and by Siciak's theorem it is the largest function of the class that is nonpositive on the
set, so it is the extremal function of the paper (`extremalReg_eq_polyEnvelope`). The equilibrium
measure is read in the chart `id` of the complexification `ℂⁿ` of `ℝⁿ`, and the kernel on the
diagonal is the Bergman function of the image of the measure in `ℂⁿ`. See
`blueprint/M17_ConvexEquilibrium.md`.
```

**8. (nit) Old proof documents.** They do not say where the convergence comes from now.
* `blueprint/M12_Convex.md`, "Theorem 4, density": "Theorem 1 and `LiminfGE.measure_le_of_frontier`" → "`IsSampling.liminfGE` with the convergence of M17, and `LiminfGE.measure_le_of_frontier`". (`theorem1` has `hBBW` and is not used.)
* `blueprint/M15_Examples.md`, M16: "`exists_equilibrium_bounds_convex` in the same way" → "`exists_equilibrium_bounds_convex` in the same way, with `IsSmoothConvexDomain.bermanBoucksomWittNystrom` (M17) instead of `hBBW`".

Remark: the untracked folder `scripts/__pycache__/` appeared during the review (18:22:46, before my Lean run) and is not in `.gitignore`; it must not be committed.

## What was checked

**1. The diff.** In `RealSampling/` four files differ, and `RealSampling.lean` has one new import.
* `Defs.lean`: identical. `Equilibrium.lean`: identical after the docstrings are removed (script).
* `Main.lean`: of its 13 theorems, 11 have the same statement as before and two differ; the two old statements with the binder `hBBW` deleted are the new ones (script). In the proofs `hBBW` is replaced by `hΩ.bermanBoucksomWittNystrom`, with the same arguments. The proofs of the other five theorems with `hBBW` did not change.
* `Extremal/Proposition7.lean`: `coeffPart` and three lemmas are public, with docstrings; statements and proofs are the same.
* `Convex/Equilibrium.lean`: new. No hypothesis is hidden: no `instance`, `axiom` or `opaque`, and the `variable` lines contain only data (`n`, `L`, `μ`, `K`). The elaborated types printed by Lean show only `1 ≤ n`, `IsSmoothConvexDomain`, `IsPolyKernel`, `IsEquilibriumMeasure` (and `IsSampling`).

**2. The mathematics of `Convex/Equilibrium.lean`** (all statements and proofs read).
* *Envelope = extremal function.* `V` is in the class: upper semicontinuous, circle means (same formula in both definitions), `V ≥ 0`, growth `log(1+‖z‖²)+C` with coefficient 1, `V ≤ 0` on `L`. Every `u` of the class is at most `V`: `D = e^{V(z)/2}`, `|p|² ≤ B²e^{kV}`, so `u(z) ≤ 2 log D = V(z)`; the factor 2 agrees with the normalization `|p|²`. The supremum is a maximum, so `sSup` has no junk value. `B ≥ 0` because `L ≠ ∅`.
* *Regularization.* The complexification of `ℝⁿ` is `ℂⁿ`, so the filter is `𝓝 z`, and the limsup of a continuous function is its value.
* *Chart.* `id` on `univ` is a regular chart; `isMongeAmpere` is used with `Ω' = univ`. The set of integration is `univ`.
* *Mass.* `(ν univ)⁻¹ • ν` is a probability because `ν` is finite and not 0; the constant `(ν univ)⁻¹ n!/πⁿ` multiplies `∫ f det H(u_j)`, which is exactly the form of `IsMongeAmpereLimit`. `tendsto_bergman` asks nothing of the constant.
* *Test functions.* `F(z) = f(Re z) max(0, 1 - ‖Im z‖)` is continuous, has compact support (contained in the image of `supp f × closedBall 0 1`) and is `f` on `ℝⁿ`.
* *Kernel.* `K_k(x,x) = B_k(x)` by the extremal property in both directions: `p = p₁ + i p₂` for `≥`, the polynomial `K_k(x,·)` for `≤`, with the case `K_k(x,x) = 0` treated. True for every `k` and every `x`.
* *Remaining hypotheses of `tendsto_bergman`.* Bernstein–Markov is taken from the premise with the same constant. The complement of the support is null. The dimensions agree: `(k+n).choose n = (n+k).choose n`.
* *Convex domains.* The support is `closure Ω`, and `V` is continuous by `continuous_polyEnvelope_convex`, which needs only convexity and an interior point.

**`bermanBoucksomWittNystrom_univ`** is true without the compactness of `L`: `IsWeightedMeasure`, a premise inside the conclusion, gives a compact set that carries `μ`; the support is closed and contained in it. If the support is not compact, that premise is false and the statement holds trivially; the docstring describes the case with content. It is not vacuous: the outer hypotheses hold for `domainMeasure Ω`, `L = closure Ω`, and Lean accepts that the premises on weighted measure and Bernstein–Markov hold there (`scratch/refH/Ax.lean`). The conclusion is for every `ν` with `IsEquilibriumMeasure`; it has content if such a `ν` exists, which is the theorem of Bedford and Taylor.

**3. The copy.** `Pluripotential.lean`, `BLUEPRINT.md` and the 11 Lean files are byte for byte those of `8deeb91` (`cmp`, the working tree and `HEAD`). `SOURCE.md` is the only additional file. `BLUEPRINT_C.md` of the source is not copied, and `SOURCE.md` does not say that it is. The list of dependencies in `SOURCE.md` agrees with the imports.

**4. Forbidden words and axioms.** No `sorry`, `axiom`, `native_decide`, `set_option`, `unsafe`, `implemented_by`, `extern`, `nolint` in `RealSampling/`, `Pluripotential/`, `RealSampling.lean`, `Pluripotential.lean`, `RealSamplingSolution.lean`. One run, `scripts/lbuild --file scratch/refH/Ax.lean`, without errors: `theorem4_density`, `exists_equilibrium_bounds_convex`, `IsSmoothConvexDomain.bermanBoucksomWittNystrom` and `bermanBoucksomWittNystrom_univ` depend on `propext`, `Classical.choice`, `Quot.sound` only.

**5. The texts.** Read: the files of the task. Except for the findings they are true. README, `formalization.yaml`, `blueprint/README.md` and the docstrings say that the hypothesis remains for the five theorems on varieties. README, `formalization.yaml`, M17 and the docstring of `IsEquilibriumMeasure` say that existence is not proved. The numbers are right: 65 files and 25363 lines, 11 files and 5360 lines, 41 names in `challenge.json` and in `main_results`. A search for the theorem, `hBBW`, "seven", "40 theorems", "not proved" and similar in all the texts found nothing else that is wrong.

**Not checked.** The proofs inside `Pluripotential/` were not read again (only the statements used; Lean and the axioms cover the proofs). The comparator run, `RealSamplingChallenge.lean` and `#lint` are being updated by somebody else. I did not do a full build, so "builds without warnings" is not confirmed here.
