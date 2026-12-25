VERDICT: ACCEPTED AFTER CORRECTIONS (texts only; no Lean statement and no proof has to change). F1 and F2 must be corrected before the text is published.

# Final review of BBWN-D: statements and texts

Independent referee. Object: `git diff e9709e3 HEAD`, HEAD = 7d24f41 of the worktree `bbwn-b`. Nothing was built for this review; "Lean" below means that I read the Lean text.

## 1. Findings, by gravity

### Must be corrected

**F1. `NOTEBOOK.md`, item 2.9, line 41: a false statement about the paper.** "the functions of the envelope are locally bounded on all of `X` …; the paper does not discuss it." It does, twice: p. 799, proof of Proposition 7: "We know that `v_M ∈ L^∞_loc(X)` because `M` is algebraic, see [25]"; and p. 805: "It is a well-known theorem of Sadullaev, see [25] that if `X` is algebraic then `φ_K ∈ L^∞_loc(X)` for any non-pluripolar compact set `K` relative to `X`. Certainly `M` is non-pluripolar relative to `X` since it is totally real." Proposition 7 also states that `M` is non-pluripolar. The sentence after it is not exact either: the part of `X°` contains the points of `M` *that are in `X°`*. Proposed text for the second paragraph:

> For compact smooth `M` one must know that the functions of the envelope are locally bounded on all of `X`, also at its singular points and far from `M`. The paper takes it from Sadullaev's theorem ([25], quoted on pp. 799 and 805), because `M` is totally real and so not pluripolar. We prove it directly, without pluripolar sets: the bound holds near the points of `M` in the unramified part `X°` of `X` (item 2.2), and it propagates along the sheets by the sub-mean value property, so it holds on a part of `X°` that is open and closed in `X°` and contains `M ∩ X°`; such a part is dense in `X`, because `X` is the Zariski closure of `M` and `M ∩ X°` is dense in `M` (`blueprint/M19_CompactSmooth.md`). `X` may be reducible.

In the first paragraph, "The paper takes `(dd^c v^*)^n` and its existence from Bedford and Taylor" should be "The paper defines it as the Monge–Ampère measure of `v^*`; that this measure exists is the theorem of Bedford and Taylor" (Section 2.2 gives no reference; [1] is cited on p. 800 only for the comparison principle).

**F2. `README.md` lines 58 and 76, `formalization.yaml` lines 402-408: it is not said clearly that Theorem 1 still takes the measure as given.** `theorem1` and `theorem5_general` have the hypothesis `hν : IsEquilibriumMeasure …`, and in their generality the existence is not proved. The old caveat in "Status" was removed completely; it should be restricted to these two. Also "is proved in the cases that the paper needs" (line 58) is too strong: Theorem 1 of the paper speaks of `μ_eq` for every weighted measure. Proposed:

- README line 58: "Its existence, the theorem of Bedford and Taylor, is proved for every compact smooth `M`, not empty, of Theorems 2 and 5 (`existsUnique_isEquilibriumMeasure`, [`blueprint/M19_CompactSmooth.md`](blueprint/M19_CompactSmooth.md); `X` can be singular, also at points of `M`), and for the convex domains of Theorem 4. In the general setting of Theorem 1 it is proved only if the functions of the envelope are locally bounded on `X` and `X` has a regular chart of dimension `n` (`exists_isEquilibriumMeasure`); both conditions are necessary. So `theorem1` and `theorem5_general` are about any measure with the defining property."
- README line 76, after "**No `sorry`, and no hypothesis from the literature.**": "(`theorem1` and `theorem5_general` speak of a given equilibrium measure; in that generality its existence is not proved, see above.)"
- `formalization.yaml`, after "… and this has a regular chart of dimension n.": "Theorem 1 and theorem5_general are therefore about any measure with the defining property."

**F3. `README.md` line 33 (table).** "for other weighted measures: `exists_isEquilibriumMeasure`" reads as if the existence were proved for all of them. Proposed: "for other weighted measures with the Bernstein–Markov property, if the extremal functions are locally bounded on `X` and `X` has a regular chart of dimension `n`: `exists_isEquilibriumMeasure`".

**F4. `blueprint/QUALITY_PASS.md` line 41: "No existing statement and no definition changed" is not exact.** I compared all the declarations of the two commits: two public theorems of `Pluripotential/Variety/ChartNull.lean` are gone, `IsHolChart.exists_independent` and `IsHolChart.volume_eq_zero`; they are now the more general `IsImmersedIn.exists_independent` and `IsImmersedIn.volume_eq_zero`. Nothing else public changed or is missing. Proposed: "No statement of the paper and no definition changed. Two auxiliary theorems on charts are now for immersed pieces (`IsImmersedIn.exists_independent`, `IsImmersedIn.volume_eq_zero`, before `IsHolChart.…`); three private lemmas are public (`isVolumeForm_vol`, `exists_bernsteinWalsh_chart`, `exists_smooth_of_mem_lelongBelow`); the Taylor polynomials moved from `Extremal/SiciakAux` to `Pluripotential/TaylorPolynomial`." (Alternative: put the two `IsHolChart` theorems back as one-line consequences; not needed, nothing uses them.) Add a line for this review: "Review of the final statements and texts: `reviews/bbwnD_final.md`."

**F5. "48 theorems are accepted by comparator" (`README.md` line 76) is not yet supported by the repository.** The log in HEAD is that of the 45 theorems; the run for 48 was going on while I wrote (both builds and exports done, kernel check of the solution running). The sentence is right only if that run ends with exit 0 and its log is committed.

### Out of date

**F6. `NOTEBOOK.md`, item 1.14.** It says that "`M` is non-pluripolar and regular" is used only near `M` and that the boundedness is proved in a neighbourhood of `M`. Now it is used, and proved, on all of `X`. Proposed: "**Proposition 7.** We prove (2.3) (`proposition7`), and (2.4) from (1.4) and (1.8) (`exists_equilibrium_bounds`). "`M` is non-pluripolar" is proved in the form in which it is used: the functions of the envelope are locally uniformly bounded on all of `X` (`exists_forall_lelongBelow_le`, item 2.9). "Regular" is used only near `M`; the regularity on all of `X` (`v^* = v`) is not formalized."

**F7. `blueprint/M17_ConvexEquilibrium.md`, last paragraph (older than this job).** "That `ν` exists is not proved here … one would need in addition the change of variables". It is proved since BBWN-B. Proposed: "**Existence.** That `ν` exists is proved in M18, section 11 (`IsSmoothConvexDomain.exists_isEquilibriumMeasure`)."

**F8. `formalization.yaml`, `review`.** Add `bbwnD_final` to the reviewers, and in the notes, after "(bbwnB_final)": "and the statements and texts on compact smooth M (bbwnD_final)".

**F9. `blueprint/README.md`, row M19.** M09 is missing in "Depends on" (`IsVolumeForm.bernsteinMarkov`, `isVolumeForm_vol` are in `Estimates/Kernel`), and most of the new files are not named. Proposed: "| M19 | `Variety/CompactSmooth`, `Pluripotential/TaylorPolynomial`, `Pluripotential/Variety/{Trace,Density,LocallyBounded}` | the equilibrium measure of a compact smooth `M` | M07, M08, M09, M13, M18 |".

### `blueprint/M19_CompactSmooth.md` (the mathematics is right; four places are not the Lean proof or not clear)

**F10. Lemma 3.1, Liouville.** "the Taylor polynomials of degree ≤ c at 0 approximate e on the ball of radius k+1" is not right: there is one such polynomial, and near the boundary of that ball there is no approximation. Proposed: "Liouville: `exists_mvPolynomial_approx` with R = k+1 gives for each k a polynomial p_k of degree ≤ c with |e(x) - p_k(x)| ≤ 2((|x|+1)/(k+1))^{c+1} sup_{|y|=k+1}|e(y)| for k ≥ 2(|x|+1). The right side is O(1/k) for fixed x, so p_k → e pointwise, and the polynomials of degree ≤ c are a finite dimensional and so closed space."

**F11. Proposition 3.3, "Two uses".** Lean uses it once. Proposed: "It is used once, with Y the set of good points of step 4: X ⊂ closure(Y) gives X° ⊂ closure(Y) ∩ X° = Y, and also that **X° is dense in X**, because Y ⊂ X°." In 4.1, last item: "By 3.3, X ⊂ closure(Y), so Y = X°."

**F12. 4.1, last line.** "By (BW) v ≤ C + ℓ on X°": C has another meaning in the same proof, and ℓ is only in M18. Proposed, as in Lean: "By (BW) v ≤ C_*/c_* + 2log max(1,|πy-a|/r) on X°, and by continuity of v and the density of X° (3.3), on X."

**F13. 4.2: the letter D** is the constant of Bernstein-Walsh and also the discriminant. Write A: "|p| ≤ A^kB … u ≤ 2log A". In section 1, Lean uses `IsComplexChart.proj_complex`; `IsComplexChart.complexifyCLM_sub` exists and says the same, so this one is optional.

**F14. Goal, (II).** Add for the reader: "(II) is a case of Sadullaev's theorem, which the paper quotes; the proof here is direct." And in section 7: "Sections 2, 3.1 and 4.1 were rewritten after this review and checked in `reviews/bbwnD_final.md`."

### Lean text (quality; all optional, no statement changes)

A change in a Lean file, also in a docstring, needs a new build, and for the challenge file a new generation and comparator run. Q1 is worth it; the others can wait.

**Q1. Docstrings that say nothing without the blueprint.** `Density.lean` line 161 "**Proposition 3.3.**", `LocallyBounded.lean` line 198 "**Proposition 4.1.**". Proposed: "**Proposition 3.3.** A part `Y` of the good part that is open and closed in it and contains the good points of `S` is dense in the Zariski closure of `S`, if the good points of `S` are dense in `S`." and "**Proposition 4.1.** If the functions of the smooth class are uniformly bounded near each good point of `S`, and these points are dense in `S`, then the functions are locally uniformly bounded on the Zariski closure of `S`."

**Q2. Duplicated lemmas.** (a) `CompactSmooth.lean` lines 35-43: `openPoly`, `isOpen_openPoly` repeat the public `openPolydisc 0 ρ`, `isOpen_openPolydisc` of `Tube/Polydisc.lean`. (b) `Trace.lean` line 33: `analyticAt_polyEval` is the same private lemma as in `Variety/Mass.lean` line 43; its consequence `Differentiable ℂ (polyEval p)` is proved again in `Density.lean` (`hpd`), and before in `Bergman.lean` and `Local.lean`. One public lemma in `Gram.lean` is enough. (c) `LocallyBounded.lean` line 179: `hDo` is `isOpen_ne.preimage (continuous_polyEval D)`.

**Q3. `LocallyBounded.lean`, docstring of `mem_goodSet_of_mem_closure`:** "The set of the good points near which there is a good bound" uses "good" in two senses; "The points of the good part near which there is a good bound are a closed subset of the good part."

**Q4. `existsUnique_isEquilibriumMeasure`:** the docstring does not say which measure. "Let `M` be compact, not empty, smooth of dimension `n` and contained in an algebraic set of dimension `n`. There is exactly one equilibrium measure of `M`, with `K = M` and the weight `0`."

**Q5. `RealSampling/Variety/Existence.lean`, module docstring:** after "in particular for the convex domains of Theorem 4" add "and for compact smooth varieties (`Variety/CompactSmooth.lean`)". `SiciakAux.lean`, lines 14-16: the paragraph is badly broken into lines.

**Q6. `Pluripotential/SOURCE.md`:** `TaylorPolynomial` is not new for the theorem on varieties: it comes from `RealSampling/Extremal/SiciakAux.lean` (M13). "… and `TaylorPolynomial` (before in `RealSampling/Extremal/SiciakAux`)".

## 2. Verified

**Statements.**
- `theorem2_exists`: the conclusion for each μ, K, Λ is letter by letter that of `theorem2_density`, and the comparison with `vol n M` is that of `exists_equilibrium_bounds`; ν comes before μ and K, and D depends only on ν. `theorem5_exists`: the same with `theorem5`. The hypotheses are those of the old theorems and `M.Nonempty`, which is necessary (for M = ∅ the only measure is 0, against `ne_zero`). The proofs apply the old theorems directly. The kernel estimates of Theorem 2 are not repeated (`theorem2_kernel`, without ν), and the docstring does not claim them.
- `existsUnique_isEquilibriumMeasure`: `∃!` for `IsEquilibriumMeasure n M univ 0`, the same predicate as in Theorems 2 and 5. The docstrings of the three are right (Q4 is a wish).
- Old declarations: all 1747 of e9709e3 compared with HEAD by a script (text of the statements; for definitions and structures also the values). Only the changes in F4. No definition changed; `IsEquilibriumMeasure` only in its docstring, which is right.
- The three statements in `RealSamplingChallenge.lean` are equal to the source; 48 names in `challenge.json`, `config.json` and `formalization.yaml`, the same set, each in the file that the yaml names.

**Mathematics of M19** against Lean, line by line: step 1 (`IsImmersedIn`, null sets, count of dimensions), section 2 (polydisc of the same radius, not a null set), 3.1, 3.2, 3.3, 4.1 (circle through x', |x'-z| < R/2, δ = min(1, ε/R), κ = δ/2π, minimum c_* and maximum C_* over a finite cover, maximum of v on E), 4.2 (inverse function theorem for π∘G_a), 4.3. All right, with F10-F13. The names in the table and in the text exist and are in the files given.
- The example of section 7: with x = (c-2)(c-1), y = (c-2)s both sides are 4(c-2)⁴(1-c)²; the slope y/x = -cot(θ/2) takes each real value once, so this is the whole curve; near 0 it is x ≈ y²/2, smooth; the tangent cone is 2x(3x²+y²), a triple point with one real branch.

**Texts.** Numbers of files and lines (69/26424, 36/17141, 5361 in 11 files) counted: right. "The last two conditions are necessary" (README): right, one is the field `locallyBounded`, the other follows from `singular` and `ne_zero`. No sentence is left that says that the existence is not proved for compact smooth M, except F6 (in part). `comparator/README.md`: right.

**Lean text by reading.** No `sorry`, `axiom`, `set_option`, `nolint`, `native_decide`, no `ref3` or draft comments, no line over 100 characters, no declaration over 60 lines in the new files; every public declaration has a docstring. Four private helpers have none (`totalDegree_taylorPart_le`, `eval_taylorPart`, `isOpen_goodSet`, `isOpen_openPoly`).

## 3. Not verified
- The build, "no warnings", the numbers of `#lint` (1127, 888) and of `check_constants.sh` (223), the axioms: I ran nothing. The unfinished comparator log shows that the challenge and the solution build.
- The end of the comparator run (F5).
- The proofs of the older theorems that are used (BBWN-B, Proposition 7, Siciak); I read only their statements.
- Whether Sadullaev's theorem in [25] is stated for reducible sets: I did not see that paper, and the texts proposed above do not depend on it.
