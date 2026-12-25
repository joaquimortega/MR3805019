VERDICT: ACCEPTED AFTER CORRECTIONS. The claim is true and proved: `bermanBoucksomWittNystrom` holds without hypothesis, and the five theorems lost only `hBBW`. No Lean statement or proof must change. The corrections are to texts; one of them (F1) is a real gap in section 11 of the blueprint, which is not part of the claim but is being implemented now.

# Final referee report, BBWN-B (Lean files at commit 30ee2d6; line numbers are those of that commit)

`B` = blueprint/M18_Varieties.md, `P/` = Pluripotential/, `V/` = Pluripotential/Variety/.

## 1. Findings, by gravity

### Mathematics of the text

**F1. B, section 11(b): the step "So β ≥ d⁻¹MA_∞ on X°" does not follow. GAP (repairable).**
In section 9 the function h satisfies h ≥ g only on ℝᵐ (`exists_isSmoothPsh_extension`: `∀ x : Rn n, g x ≤ h (toCn x)`). There this is enough, because ν is a measure on M; in Lean it is the hypothesis `hνr : ν (range toCn)ᶜ = 0` of `tendsto_bergmanOn`. In section 11 it is not known that MA_∞, a measure on X° ⊂ ℂᵐ, is carried by ℝᵐ, so ∫χ(h+R)dMA_∞ ≥ ∫χ(g+R)dMA_∞ is not justified. (Also f is introduced in that sentence and never used.) The first referee had seen the point (bbwnB_plan_check.md, section 6: "the limit measure is carried by K").
*Correction.* Use test functions on ℂᵐ and another h. Let f ∈ C_c^∞(ℂᵐ), 0 ≤ f, supp f ⊂ {D∘π ≠ 0}. Put w = f + Λ|Im z|². As H(|Im z|²) = ½·I, w is smooth psh for Λ ≥ 2 sup‖H(f)‖, w ≥ f on ℂᵐ, w = f on ℝᵐ. Glue it to Bℓ - A outside a large ball, as in `exists_isSmoothPsh_extension` (`exists_glue`: h = w on a ball that contains K, h ≥ max in the ball of radius R, h = Bℓ - A ≥ sup f outside). Then h is smooth psh, h ≤ Bℓ + C, **h ≥ f on ℂᵐ, h = f on K**. Section 9 with this h and R = 0 (in Lean `eventually_le_integral_of_fixed` with R = 0; it asks exactly `∀ y, f y ≤ h y + R`) gives ∫f dβ ≥ d⁻¹lim_j∫f MA(v_j), that is β ≥ d⁻¹MA_∞ on X°. No g, no χ, no Tietze. It follows also that MA_∞ is carried by K. The rest of (b) is right: mass ≥ d and mass of β = 1 give equality.
*Remark.* The Riesz measure MA_∞ can be avoided: for 0 ≤ f ≤ 1 and a cut-off χ of X° that is 1 on supp f and on {s ≤ A}, apply the inequality to f and to χ - f; this gives |∫f dβ - d⁻¹lim_j∫f MA(v_j)| ≤ C'/√A.
Small additions in 11: in (c), f under the integral against ν is f∘F⁻¹; in "Uniqueness" the test functions must be those of C_c(ℂᵐ) (`tendsto_bergmanOn`), not those of C_c(M): M is an arbitrary subset of ℝᵐ, and C_c(M) can be too small to determine ν if M is not locally compact.
(a), (c), (d), the uniqueness and the convex domains are otherwise correct.

**F2. B, 1.2: "With distinct constants c_i the minimal polynomials of θ_i + c_i are pairwise coprime" is false.** L_1 = L_2 = L(√x), θ_1 = √x, θ_2 = 1 + √x, c = (1, 0): θ_1 + c_1 = θ_2 + c_2. (The first referee missed it.) The Lean proof is right and different (`exists_primitive_of_trace`, V/Elimination.lean:35).
*Correction:* "Adding constants of L, the normalized traces Tr(θ_i)/[L_i : L] are different numbers c_i; so the minimal polynomials are different, hence coprime."

**F3. V/Bergman.lean, module header (lines 14-20): wrong in general.** "The Bergman measures of a smooth plurisubharmonic weight ψ ... converge to the Monge-Ampère measure of ψ ..., divided by the number of sheets." This holds only if ψ has the growth of ℓ. On X = ℂ, ψ = 2ℓ: MA(ψ) has mass 2, the Bergman measures have mass 1.
*Correction:* "are asymptotically at most the Monge-Ampère measure of ψ divided by the number of sheets (`IsCover.eventually_integral_bergmanOn_le`), and at least this measure up to an error B(Lⁿ - 1) if ψ has the growth L log(1+‖z‖²) (`IsCover.eventually_le_integral_bergmanOn`)."

### Texts out of date

- **F4.** V/Tightness.lean:19: "(there the first step is done with Jensen's inequality)". B 5.1 has now the Lean proof: delete the parenthesis.
- **F5.** Pluripotential/SOURCE.md: line 2 says "copied without changes", line 4 lists changes; line 4 omits the new files `LocalBergman`, `LocalConvergence`, `Regularization`; there is a loose space before a comma after `MR4348905`.
- **F6.** B, table: `Pluripotential/LocalBergman` (6.1: `exists_sq_norm_mul_exp_le`, `eventually_sq_norm_mul_exp_le`) is missing. 1.1(ii) and r = n are in `Variety/Algebra` (`exists_norm_le_of_generated`, `eq_of_isHolChart`), not in `Noether`.
- **F7.** B 1.4: "in Lean n = 0 is separate or k ≥ k_0". No: in Lean the error is C·kⁿ/k for all k ≥ 1 and all n (`abs_polyDim_sub_le`, `polyDim_le_add`).
- **F8.** B 1.2: N = max(1, deg D); in Lean N is `D.totalDegree` (it can be 0; the arguments hold for it too). Say so, or write N = deg D.
- **F9.** B 8.2: "[v_j∘F → V∘F a.e. in b by 1.6.]" is superfluous since 4.3 gives convergence at every point of X. 1.6 is needed for 8.4 (change of variables). V/Envelope.lean:15-16 (header): "converge to it almost everywhere" → "at all the points of `X`".
- **F10.** B 10, last bullet ("zero set of a non-zero holomorphic function ... needed in 8.2") is obsolete: 1.6 uses polynomials. The bullets on PaperLib and "Our papers" are notes of the search phase: delete or mark them.
- **F11.** B, line 4 ("checked line by line ... repairs, which are in this text"): 1.1, 4.3-4.4, 5.1, 6.2, 8.1 changed afterwards. Add: "the rewritten passages and section 11 were checked in `reviews/bbwnB_final.md`".
- **F12.** B 6.2: "if a = b on X° outside a compact set" → "outside a compact subset **of X°**" (with a compact set of ℂᵐ it is false).
- **F13.** B 7 uses a_j = liminf_k(..); Lean (`tendsto_zero_of_eventually_le`) says that a bounded increasing chain has only finitely many large steps. Same content; one sentence is enough. B 4.1 smooths max(u, ℓ-C); Lean smooths u and then takes the maximum with an element of 𝒞.
- **F14.** blueprint/M17_ConvexEquilibrium.md:3: "The other five theorems with this hypothesis are about varieties and keep it." Out of date.
- **F15.** RealSamplingChallenge.lean:440, 1002, 1024, 1033, 1097, 1109: old docstring and `hBBW` in the five theorems. It must be generated again and the comparator run again (already in STATE.md). Until then the comparator says nothing about the new statements.

### Quality (none is blocking)

- **Q1. Proofs longer than 60 lines (declaration with statement):** P/LocalBergman.lean:35 (64), :149 (63), :285 (65); V/Bergman.lean:304 (66), :454 (62), :720 (72); V/Convergence.lean:406 (62), :572 (71).
- **Q2. Duplicated lemmas.** Make one public version of:
  - `hasLogGrowth_log_sq_norm_add` (V/BernsteinWalsh:397 = V/Comparison:270, same statement);
  - `ae_mem_refMeasure` (V/Bergman:69 = V/Comparison:59); `union_subset_X` (V/Bergman:75) = `goodPart_union_subset` (V/Comparison:70);
  - `exists_envelope_sub_le` (V/Comparison:76, V/Convergence:555: the second is the first plus `0 ≤`);
  - `IsHolChart.mem` (V/ChartNull:86 public = V/Cover:436 private = `mem_of_chart`, V/Convergence:51);
  - `integrable_mul_liftDensity` (V/Bergman:704, V/Convergence:158); `bergmanOn_nonneg` (V/Bergman:551) = `bergmanOn_nonneg'` (V/Convergence:525);
  - `measurableSet_image_chart` (V/Convergence:207 = RealSampling/Variety/Convergence:302);
  - growth of a polynomial at infinity: V/BernsteinWalsh:80, V/Cover:363, V/Algebra:255, V/Bergman:176 (four forms of one estimate);
  - `reCoeff`, `imCoeff`, `measurableSet_range_toCn` (identical) and `integral_sq_norm_map`, `hasBernsteinMarkov_map` (case M = ℝⁿ, φ = 0) in RealSampling/Convex/Equilibrium.lean and RealSampling/Variety/Convergence.lean;
  - `continuous_maDensity` (P/LocalConvergence:72, for smooth functions) and `IsSmoothPsh.continuous_maDensity` (P/Hessian:177).
- **Q3. Not used anywhere:** `IsLift.ae_of_ae_sheets` (V/Cover:246), `IsLocallyBoundedOn.lowerSemicontinuousOn_envelope` (V/Envelope:191).
- **Q4. Unused imports** (both files compile without them, without warnings): `TauCeti.Analysis.Matrix.Normed` in P/LocalConvergence.lean; `TauCeti.Analysis.Complex.QuadraticLeviForm` in V/BernsteinWalsh.lean.
- **Q5. Made public without need** (used only in their own file; restore `private` in the copied files): `sq_norm_mul_le_integral`, `exists_taylor_two`, `hermForm_add_smul_one`, `eventually_le_integral_mul` (P/Bergman), `tendsto_inv_mul_log_mul_pow` (P/Comparison), `posSemidef_adjugate` (P/Mass), `contDiff_integral_kernel_mul`, `isSubmean_integral_kernel_mul`, `integral_kernel_mul_le` (P/Smoothing).
- **Q6. Public lemmas without docstring:** P/Regularization:90, 116, 120; V/Cover:141, 311, 334, 389, 405; V/CoverDim:222 (instance); V/Envelope:33, 145, 160, 181, 248; V/Gram:417, 451, 471. (`coordMap_apply` is trivial.)
- **Q7. Names.** Everything is in the namespace `Pluripotential` or `RealSampling`; I found no clash with Mathlib. `Pluripotential.IsCircledKernel` has the same short name as a definition in RealSampling/Extremal/Hormander/Levi.lean:417 (another namespace; harmless).

## 2. What I verified, and how

**The statement (in Lean and by diff).**
- `scratch/ref2_ax.lean`: `∀ m n M μ φ K, BermanBoucksomWittNystrom n M μ φ K` is closed by `bermanBoucksomWittNystrom`. `#print axioms` of it, of the five theorems, of `tendsto_bergmanOn` and `exists_isCover`: propext, Classical.choice, Quot.sound. When I ran it, no .olean was older than its source.
- `git diff eac2dec 30ee2d6` is empty for RealSampling/Defs.lean and RealSampling/Equilibrium.lean. (The later edits of Equilibrium.lean in the working copy change only docstrings.) lakefile, toolchain and manifest did not change.
- Main.lean: in the five theorems only the binder `hBBW` is removed, and its uses are replaced by the theorem. Nothing else in RealSampling/ changed, except the import list and the new file.
- In the copied files of Pluripotential/ only `private` was removed (and `@[expose]` added to `hermForm`).
- No `sorry`, `axiom`, `native_decide`, `opaque`, `unsafe`, `set_option`, `nolint`, `implemented_by`, macro, local instance or `have _ :=` in the committed files. One new instance (finite dimension of `polySpaceOn`), a Prop. The two uncommitted files `Existence.lean` contain `sorry` (work in progress); no committed file imports them.
- The build logs stored in .lake/build (all modules) contain no warning or error for the committed files, except the `sorry` of RealSamplingChallenge.lean, which are intended; so the linters of the lakefile are clean.

**The definitions.** V/Defs.lean read line by line against the blueprint: they mean what the text says. `IsCover` by hand, all fields:
| X | π | D | d | polyDim k |
|---|---|---|---|---|
| ℂⁿ | id | 1 | 1 | C(n+k,n) |
| {xy = 0} | x+y | z | 2 | 2k+1 |
| {y² = x³} | y | z | 3 | 3k (k ≥ 1) |
| N points, n = 0 | 0 | 1 | N | N for k ≥ k_0 |
| {y = 0} ∪ {(0,1)} | x | z | 1 | k+2 (k ≥ 1) |

π = x is not allowed for the second and the third (|y| ≤ C(1+|x|) fails), as it must be. In each case the bad points in a chart are at most one point, or none. X = ℂⁿ also in Lean, from `exists_isCover` (`scratch/ref2_cover.lean`), and there d = 1 for π = id.

**Not vacuous (by hand).** φ = 0 in both examples.
- *Reducible:* M = {xy = 0}, K = the two segments [-1,1]. V = 2g on each line, g the Green function of [-1,1] (≥: k⁻¹log|T_k(x)|², which is constant on the other line; ≤: Bernstein-Walsh on the line). V is continuous on X, no chart of dimension 1 contains the origin, and ν = arcsine law on each line, mass 2 = d, satisfies every field of `IsEquilibriumMeasure`.
- *Irreducible and singular:* M = {y² = x³}, K = {(t²,t³) : |t| ≤ 1}. V(t²,t³) = 6g(t), ν = 3 × arcsine law in t, mass 3 = d. No chart contains the cusp: F = (τ²,τ³) with τ holomorphic would give F' = 0.
- Length in the parameter has the Bernstein-Markov property in both, so all the hypotheses hold together. Numerically (k = 64): cusp N_k = 192, ∫t²dβ_k = 0.5026 (limit 0.5), ∫t⁴dβ_k = 0.3769 (0.375); cross N_k = 129, ∫(x²+3y⁴)dβ_k = 0.8186 (0.8125); the errors decrease like 1/k.

**The rewritten passages, line by line against the Lean files.**
- *1.1 and 10 (Noether.lean, read in full):* right, and it is the Lean proof. The derivation of (ii) (|y| ≥ λ(1+|x|) is impossible) checked with constants.
- *4.3-4.4 (Regularization.lean and V/Envelope.lean, read in full):* right, and it is the Lean proof. The kernels in Lean are invariant under ζ ↦ e^{iθ}ζ, which is all that is used.
- *5.1 (Tightness.lean, read in full):* right. j = ⌊k/((N+1)√A)⌋ gives C_2k - jA ≤ A - k if √A ≥ (N+1)(C_2+1); C' and k_0 do not depend on ρ, ψ. In the text the pointwise bound holds where ψ ≥ ℓ - C_1, that is ρ-almost everywhere, which is enough.
- *6.2 (V/Mass.lean, read in full):* right (F12 is a wording). The signs of w - v and the order T → ∞, η → 0 checked.
- *8.1 (LocalConvergence.lean, read in full):* right and complete; every inequality re-derived: closedness of the form, E ≤ ∫(b-a)ma(a), the factor 1/(n+1), |tr(adj A·H(f))| ≤ tr(adj A·H(q)) ≤ det(A+H(q)), and the double limit.
- *11:* as mathematics, see F1.

**The rest of the blueprint:** the statement and the docstring of every declaration of the other new modules compared with the text (sections 0-3, 6.1, 6.3, 7, 8.2-8.4, 9). The main lemmas say what the text says; the differences are F2, F3, F6-F9, F13. RealSampling/Variety/Convergence.lean read almost in full.

## 3. What I only believed
- The proofs that I did not read (Elimination, CoverDim, Algebra, Cover, BernsteinWalsh, Gram, Bergman, Comparison, parts of V/Convergence, LocalBergman): Lean checks them, I compared only the statements with the text.
- That the exact Lean definitions `IsCover` and `IsEquilibriumMeasure` hold in the singular examples: by hand, not in Lean.
- The comparator (F15) and a full rebuild from zero were not run.

# Part 2 (commits b10028f and c771f57: existence, uniqueness, section 11, texts, quality pass)

VERDICT OF PART 2: ACCEPTED. The three new main statements and `exists_isEquilibriumOn` are what they say and are proved; section 11 is right and describes the Lean proof (F1 is repaired). No correction is necessary in Lean. One improvement is recommended (H1: the uniqueness needs no Bernstein-Markov measure; proof given); the rest is wording.

## Findings

**H1. `IsEquilibriumMeasure.eq_of_bernsteinMarkov`: four hypotheses are superfluous** (`ha`, `hK`, `hBM`, and of `hμ` all but the compact support and the continuity of φ). The definition alone determines ν, as its docstring says. By 4.4 there is around each point of a chart a sequence w_i as in `isMongeAmpere`; the same w_i for ν and ν' gives equal integrals of the test functions of a small ball; Lindelöf; `singular`. PROVED in `scratch/ref2_uniq.lean` (about 150 lines, no `sorry`, the three standard axioms, no linter warning):
`theorem IsEquilibriumMeasure.unique (hS : IsCompact S) (hφ : Continuous φ) (hν : IsEquilibriumMeasure n M S φ ν) (hν' : IsEquilibriumMeasure n M S φ ν') : ν = ν'`, from `Pluripotential.IsEquilibriumOn.unique` (X closed, K compact, φ continuous, `IsLocallyBoundedOn`).
The present theorem is true, only weaker than possible. *Proposal:* put this in the Existence files, and derive the present statement from it or replace it. Then the comparator list and the sentences "exists and is unique if there is a weighted measure with the Bernstein-Markov property" (README table and section, formalization.yaml fidelity, docstring of `IsEquilibriumMeasure`, blueprint 11) change: existence under these conditions, uniqueness always.

**H2. Conditions omitted in short versions of the existence statement.** The theorem has three: a Bernstein-Markov measure, local boundedness on X, a regular chart of dimension n.
- Docstring of `IsEquilibriumMeasure`: only the first is named. Add "`locallyBounded` holds and `X` has a regular chart of dimension `n`".
- README table and formalization.yaml (fidelity): the chart is missing. The section "The equilibrium measure" and the header of RealSampling/Variety/Existence.lean are complete.

**H3. README, "The equilibrium measure", compact smooth M.** The remark is true and not exaggerated: `proposition7` asks `IsCompact M` and `IsNonsingularVariety n M` and bounds the extremal function only on `complexTube M r`; I found nothing in the repository that gives a bound on all sheets of X. To be complete add that the existence of a regular chart is not proved in that setting either. One may add that both are true (Bernstein-Walsh on each irreducible component, each of which contains an open part of M): so Theorems 2 and 5 are not vacuous, but this is by hand.

**H4. "No hypothesis from the literature" (README, Status; yaml, scope).** True for the statements. A reader of these lines alone does not see that `theorem2_density`, `theorem5` and `exists_equilibrium_bounds` speak of a given ν whose existence is not proved for compact smooth M. Add half a sentence in Status, or a link to the section above.

**H5. Wording.**
- README, "in the generality in which the paper uses it": add that (μ, φ) is a weighted measure (finite, compact support, non-degenerate).
- NOTEBOOK 2.8: "Ours uses only smooth plurisubharmonic functions" → "uses Monge-Ampère measures only of smooth functions" (the extremal function is not smooth).
- Blueprint 11(d): "f∘F⁻¹ extends from F(W) to C_c(ℂᵐ)" → "f∘F⁻¹, extended by 0 to X∖F(W), extends to C_c(ℂᵐ)"; without the 0 the two integrals differ.
- Blueprint, line 4: "was not reviewed again" → "reviewed in part 2 of that report".

**H6. Quality.** `nonempty_of_isCover` (V/Existence.lean:393) = `IsCover.nonempty` (V/Comparison.lean:51), both private. Otherwise Q1-Q6 are done: no proof over 60 lines and no public lemma without docstring in the new files.

## What I checked

**1. Statements.**
- *`exists_isEquilibriumMeasure`.* `hb` is literally the field `locallyBounded` of the conclusion, and `hc` follows from the conclusion too (`ne_zero` with `singular`, `exists_isCover_complexification`): neither can be dropped. `hK` only names the kernel, which exists and is unique. `hBM` is the real hypothesis of the method. `M` is any subset of ℝᵐ. Nothing is hidden. (`hc` holds by hand whenever the dimension is exactly n.)
- *`IsSmoothConvexDomain.exists_isEquilibriumMeasure`.* Only `1 ≤ n`, as in Theorem 4. It shows in Lean that `IsEquilibriumMeasure` is satisfiable and that the hypothesis `hν` of `theorem4_density` can be met; with it the existence theorem is not vacuous.
- *`exists_isEquilibriumOn`.* Also gives ν(Kᶜ) = 0 and mass d. `hKr` (K real) is needed by the method (h = g on K). The singular examples of part 1 satisfy the hypotheses, by hand.
- Axioms of the three theorems, of `bermanBoucksomWittNystrom` and of the five theorems: the three standard ones.

**2. Section 11 against V/Existence.lean (read in full), `exists_isSmoothPsh_ge` and `IsCover.eventually_eventually_le_integral`.** Every step is right.
- (b): h ≥ g on all of ℂᵐ, h = g on K, h ≥ -R; with f = g + R ≤ h + R, 0 ≤ f ≤ 2R, and mass exactly d, the two terms R cancel; then g and -g.
- (c): cluster point on the compact K, total mass 1.
- (d): equality of the measures in the chart: ≤ from the change of variables of 8.4 (null set 1.6), ≥ sheet by sheet on X°.
- (e): ν(X°) ≥ d(1-C'/√A) for all A and total mass d.
- (a): small balls, partition of unity, then smooth approximation. In Lean (d) comes before the globalization in (a); no difference.
- The argument nowhere uses that the limit measure is real before (c) gives it.

**3. Texts.** 1.2, 1.4, 6.2, 8.2, 8.4, 10 and the table of the blueprint: F2, F4-F14 are applied and right (N = deg D checked again in 1.4, 1.5, 3, 6.2, also for deg D = 0). The figures of README and yaml are exact (26226 lines, 68 files; 16160 lines, 31 files; 5361 lines, 11 files; 45 theorems). NOTEBOOK 1.13 is right. The docstring of `BermanBoucksomWittNystrom` is right.

**4. Quality pass.** I compared by script all declarations of 30ee2d6 and b10028f: no public statement changed. Four public auxiliary lemmas disappeared (two unused, two replaced by a more general form). Defs.lean and Main.lean are identical, Equilibrium.lean differs only in docstrings. No `sorry` or option in the two folders.

**5. Comparator (F15).** The log of 21:53 ends with "Your solution is okay!" for the 45 theorems; the challenge has no `hBBW` and contains the new statements; no .lean file changed since b10028f.

**Only believed:** the claims of the texts about the proof in the Acta paper, and which model wrote which file.
