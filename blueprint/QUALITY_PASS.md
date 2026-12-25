# Quality pass (Tau Ceti filters)

Final pass (23 December 2026) on the finished formalization (tag `proved`), with the guide `GUIDE_quality.md`: five agents on disjoint groups of modules, a last pass of the coordinator on what is common to several groups, and the checks below on the merged tree.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `RealSampling/`.
* The 40 theorems of `comparator/challenge.json` depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The library builds without warnings with the Mathlib standard linter set.
* `#lint in RealSampling` (14 linters): 0 errors in 1050 declarations, plus 754 automatically generated ones.
* No line is longer than 100 characters.
* `scripts/check_binders.py RealSampling`: one binder to review, in `Extremal/Hormander/BasicEstimate.lean` (a sum inside an integral, as intended). `NatBinders` on the 40 theorems: all the variables in `ℕ` are dimensions, degrees, indices or numbers of points.
* `scripts/check_statements.py scaffold-reviewed .`: the main theorems and the definitions are those of the reviewed scaffold, with one exception: `lemma8` lost the hypothesis `deg p ≤ k`, which is not used. (After this pass, on 25 December 2026, `theorem4_density` and `exists_equilibrium_bounds_convex` lost the hypothesis `BermanBoucksomWittNystrom`.) The other changes that the script lists are auxiliary lemmas: unused hypotheses or instances removed, and unused lemmas of the files copied from MR3459956 deleted.
* `lake comparator` accepts the 40 theorems in one run (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by library lemmas: Jensen's inequality, the degree of a substitution, `finrank` of the polynomials of bounded degree (Tau Ceti); the degree of Taylor polynomials, the support of a measure, Urysohn's lemma, the parallelogram law, the intersection of radical ideals, linear equivalences that send a vector to another (Mathlib). `exact?` was tried on about 35 general statements, with 12 timeouts, and not on all of them, so other duplicates cannot be excluded. Two lemmas of Tau Ceti that are not compiled in the shared store could replace short private ones (`RingTheory.MvPolynomial.LineRestriction`, `Combinatorics.SimpleGraph.Coloring.Degeneracy`).
- **Q2, project duplicates.** One version each of: the continuity of polynomials on `M`, the integral and the measure of a set for the counting measures, the measure with weight zero, the positivity of the volume on open sets, the integrability of continuous functions for measures of compact support, the Taylor polynomial of a holomorphic function on a smaller disc, the tail estimate of the kernel in Theorems 1 and 5. A few short overlaps remain: integrability on a compact space in `Estimates/Kernel` and `OneVariable/OrthogonalPolynomials`, and two forms of the comparison of measures on continuous functions (`Estimates/Kernel`, `Convex/Domain`).
- **Q3, hypotheses and imports.** Unused hypotheses and instances were removed (`#lint`, and by hand for hypotheses inside `∃` and `∀`). Imports were checked by hand, not one by one.
- **Q4, proofs.** Long proofs were divided into lemmas that state a step of the blueprint; about twenty declarations of 85 to 120 lines remain. The only `maxHeartbeats` disappeared.
- **Q5, names and docstrings.** Every public declaration has a docstring; the module docstrings say what is proved, how, and where it is in the paper. `Convex/Ball`, `Convex/Domain`, `Extremal/Siciak`, `Tube/Majorant` and `Tube/Complexification` were divided by content.
- **Q6, blueprint.** Section "Implementation notes" in the documents, with the differences between the final proofs and the plan.

## Addition of 25 December 2026: `Convex/Equilibrium` and `Pluripotential/`

* Theorem 4 lost the hypothesis on the convergence of the Bergman measures (M17). New main theorem: `IsSmoothConvexDomain.bermanBoucksomWittNystrom`; the list has 41 theorems, with the same three axioms, and `lake comparator` accepts them in one run. The numbers above are those of 23 December.
* `#lint`: 0 errors in 1077 declarations of `RealSampling` and 279 of `Pluripotential`. The build has no warnings.
* Of the statements of the paper only `theorem4_density` and `exists_equilibrium_bounds_convex` changed: the hypothesis `BermanBoucksomWittNystrom` was removed. No definition changed.
* `Pluripotential/` is copied and was not edited here; its quality pass is in MR4348905. `toCn` and `complexHessian` are defined in both libraries (equal by `rfl`), because `Pluripotential/` does not import the paper.

## Second addition of 25 December 2026: the theorem on varieties (M18)

* Theorems 1, 2 and 5 lost the hypothesis `BermanBoucksomWittNystrom` (`theorem1`, `theorem2_density`, `theorem5`, `theorem5_general`, `exists_equilibrium_bounds`); nothing else changed in them, and no definition changed. New main theorems: `bermanBoucksomWittNystrom`, `exists_isEquilibriumMeasure`, `IsEquilibriumMeasure.unique`, `IsSmoothConvexDomain.exists_isEquilibriumMeasure`. The list has 45 theorems, with the same three axioms.
* Reviews: `reviews/bbwnB_plan_check.md` (proof document, before any Lean), `reviews/bbwnB_statements.md` (statements, before the proofs), `reviews/bbwnB_final.md` (final text, in two parts; the second part has the existence of the equilibrium measure, and the proof of its uniqueness comes from it).
* About 11700 lines are new. No `sorry`, `axiom`, `set_option`, `nolint` or `native_decide`; `#lint`: 0 errors in 1118 declarations of `RealSampling` and 850 of `Pluripotential`; the build has no warnings; no proof of the new files is longer than 60 lines. `check_constants.sh`: 220 constants, 0 different.
* After the final review: duplicated lemmas merged (`Variety/RealParts` has those on real and imaginary parts), unused lemmas, imports and hypotheses removed, long proofs divided, docstrings added. The convex case (M17) does not depend on the files on varieties.

## Third addition of 25 December 2026: the equilibrium measure of a compact smooth variety (M19)

* New main theorems: `existsUnique_isEquilibriumMeasure`, `theorem2_exists`, `theorem5_exists`; the list has 48 theorems. No statement of the paper and no definition changed. Two auxiliary theorems on charts are now for immersed pieces (`IsImmersedIn.exists_independent`, `IsImmersedIn.volume_eq_zero`, before `IsHolChart.…`); three private lemmas are public (`isVolumeForm_vol`, `exists_bernsteinWalsh_chart`, `exists_smooth_of_mem_lelongBelow`); the Taylor polynomials moved from `Extremal/SiciakAux` to `Pluripotential/TaylorPolynomial`.
* Review of the proof document and of the statements before the implementation: `reviews/bbwnD_plan_statements.md`. The referee proved the statements too; the files are made from that proof. Review of the final statements and texts: `reviews/bbwnD_final.md`.
* No `sorry`, `axiom`, `set_option`, `nolint` or `native_decide`; `#lint`: 0 errors in 1127 declarations of `RealSampling` and 887 of `Pluripotential`; the build has no warnings. `check_constants.sh`: 223 constants, 0 different.
