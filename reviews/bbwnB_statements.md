VERDICT: ACCEPTED AFTER CORRECTIONS (no false or empty statement found; one lemma is too weak and breaks the chain, P1; several links are missing, P2-P6)

# Review of the Lean statements of BBWN-B (blueprint/M18_Varieties.md)

Method. Every statement was read against the blueprint, and its proof was followed by hand using only the statements before it and the library of case A. The elaborated forms were printed with all coercions.
**Checked in Lean** (`scratch/ref_fix.lean`, `scratch/ref_new.lean`):
- the elaborated forms of the main statements: no natural subtraction except `k - j * (D.totalDegree + 1)`, which is guarded; all casts are at the leaves; every `∫ .. ∂μ` ends before `+ δ`, `- B * ..`, `≤`;
- P1 (the corrected lemma) is PROVED; `isHolChart` without closedness is PROVED; `IsLift.restrict_preimage_ball` is PROVED;
- `mongeAmpereDensity = maDensity` is `rfl`; `IsRegularChart → IsHolChart` and `IsMongeAmpere → IsMongeAmpereOn` are PROVED (one line each);
- the other new statements proposed below only elaborate (with `sorry`); their truth is by hand.
**By hand**: everything else marked "true".
**Only believed**: the algebra 1.2-1.4 (I checked degrees, constants and degenerate cases, not each step), the local estimates 6.1, the energy argument 8.1 (outline followed; the first referee did it in full), the regularization theorem behind 4.3-4.4.

## 1. Table

| Declaration | True? | Remark |
|---|---|---|
| **Defs** `IsSmoothPshOn` | ok | used only on open sets |
| `zariskiHull`, `evalOn`, `polySpaceOn`, `polyDim` | ok | finite dimensional, so `finrank` is not junk; S empty gives X empty, dim 0 |
| `multiples` | ok | |
| `IsHolChart` | ok | same fields as `IsRegularChart` |
| `goodPart` | ok | closed ∩ open |
| `IsSheets` | ok | each σ_i(ball) is open in X because d is finite |
| `IsCover` | ok, all fields provable | see section 2; `multiples_le` holds for all X, π, D (could be a lemma) |
| `exhaustion` | ok | log 0 = 0 outside goodPart: all statements ask y ∈ goodPart |
| `IsLift` | ok | determines lam if `IsCover` holds (countably many balls, complement null) |
| `localSection`, `liftDensity` | ok | the germ at π y is unique on goodPart, and `maDensity` sees only the germ; junk outside, where lam = 0 |
| `IsNondegenerateOn`, `IsONBOn`, `bergmanOn`, `refMeasure` | ok | μ = 0 only for X empty |
| `smoothClass`, `envelope`, `envelopeReg` | ok | envelope is controlled only on X (0 if unbounded); used only there |
| `IsLocallyBoundedOn`, `IsMongeAmpereOn`, `IsEquilibriumOn` | ok | |
| **Local** `isSmoothPshOn`, `comp`, `maDensity_comp`, `complexHessian_log_sq_norm`, `isSmoothPsh_log_sq_norm_add`, `maDensity_le_maDensity_add` | true | holomorphic ⇒ analytic in several variables: `DifferentiableOn.analyticAt_of_finiteDimensional` (Tau Ceti) |
| `exists_tendsto_integral_maDensity` | true | r ≤ 0 and n = 0 trivial |
| **Algebra** `exists_linear_normalization_degree` | true | enough for 1.1(i)-(iii) |
| `exists_isCover` | true | hypothesis on S, not on X: P5 |
| **Cover** `exists_isLift` | true | |
| `IsSheets.isHolChart`, `IsSheets.liftDensity_eq` | true | `hX : IsClosed X` not needed: P7 |
| `liftDensity_nonneg`, `continuousOn_liftDensity`, `measurableSet_goodPart`, `exists_le_exhaustion`, `isCompact_exhaustion_le` | true | |
| `IsLift.ae_comp_chart` | true | |
| `IsLift.setLIntegral_maDensity_comp_le` | true | π∘F is not injective, F is: correct as stated |
| **BernsteinWalsh** both | true | k = 0, M = 0, n = 0 included |
| **Gram** `IsAdmissibleOn`, `exists_basisOn`, `basisOn`, `logGramOn` | ok | bodies not exposed; only G1, G2 are needed outside |
| `exists_isONBOn`, `integral_bergmanOn`, `sq_norm_le`, `bergmanOn_le` | true | `bergmanOn_le` also for y outside X |
| `logGramOn_le_add`, `logGramOn_sub_le` | true | X nonempty is needed in the first |
| `setIntegral_bergmanOn_le` | true | `hE` not needed: P7 |
| **Envelope** `smoothClass_nonempty`, `smoothClass_combo` | true | |
| `exists_max_le_smoothClass` | true but **too weak** | P1 |
| `envelope_le_of_mem`, `le_envelope`, `lowerSemicontinuousOn_envelope`, `exists_envelope_le`, `exists_monotone_tendsto` | true | |
| `IsHolChart.ae_envelopeReg_eq`, `exists_antitone_tendsto` | true | no `IsCover` needed, correct |
| **Tightness** `exists_tightness` | true | C' before A, k₀ after A: right order |
| **Mass** `integral_liftDensity_le` | true | n = 0, L = 0: 0⁰ = 1, right |
| **Bergman** `exists_refMeasure_le`, `isAdmissibleOn_refMeasure`, `exists_tightness_refMeasure` | true | also for C₁ ≤ 0 |
| `exists_le_setIntegral_liftDensity` | true | `HasLogGrowth 1 ψ` not needed (harmless) |
| `eventually_integral_bergmanOn_le` | true | no sign of L needed: `HasLogGrowth.mono` to max L 0 |
| `eventually_le_integral_bergmanOn` | true | B ≥ 0 follows (goodPart nonempty) |
| **Convergence** `tendsto_integral_envelope_sub`, `exists_tendsto_chart`, `tendsto_integral_liftDensity`, `le_measureReal_goodPart`, `compl_goodPart_eq_zero` | true | |
| `tendsto_bergmanOn` | true | step (S3) needs P1 |
| **RealSampling** `complexification_eq_zariskiHull`, `polyDim_complexification` | true | also M empty |
| `extremal_eq_envelope` | true | needs P1; `hKn` not needed; not enough alone for the target: P2 |
| `bermanBoucksomWittNystrom` | true | assembly needs P2, P3, P5 |

## 2. The questions of the brief
- **Fields of `IsCover` for the X of `exists_isCover`.** n = 0: X is finite, D a constant ≠ 0, totalDegree 0, d = #X; |N_k - d| ≤ C/k holds because N_k = d for k ≥ k₀; `polyDim_le_add` holds because k - j < k₀ forces j + 1 ≥ ck; `volume_eq_zero` is about the empty set. Lower dimensional components: they lie over {D = 0}, add O(k^{n-1}) to N_k, and no chart of dimension n is contained in X ∩ {D∘π = 0}. `exists_norm_le` holds on all of X (control of degrees). Enough for the rest: yes; X is never again used as an algebraic set.
- **`IsEquilibriumOn` for the image of ν:** yes, with K = image of `μ.support`, Φ a continuous extension of φ|_K (Tietze, composed with Re). M need not be measurable: F(W) = X ∩ U is Borel in ℂᵐ and the map M → ℂᵐ is continuous; the set of `singular` is the complement of a relatively open subset of X. A chart with W nonempty exists by `singular` and `ne_zero`.
- **`extremal_eq_envelope`:** enough for `extremalReg = envelopeReg` (`limsup_congr` on 𝓝[X] y). NOT enough for `IsLocallyBoundedOn`: this needs smoothClass ⊆ lelongBelow (P2).

## 3. Problems, by gravity

### P1 (must be corrected) `exists_max_le_smoothClass` cannot be applied where it is needed
(S3) of section 9 uses u = k⁻¹log((|p|²+τ)/(P+τc)), and `extremal_eq_envelope` uses u = smoothing - δ. Neither has the lower bound u ≥ ℓ - C (take p = 1), so they are not in `smoothClass`, and no other statement gives u ≤ `envelope`. The blueprint says "u ∈ lelongBelow", but in Lean V is the supremum of `smoothClass`. The same proof gives the stronger lemma (proved in `scratch/ref_fix.lean`, can be copied):
```lean
theorem exists_max_le_smoothClass (hK : IsCompact K) (hφ : Continuous φ) {u v : Cn m → ℝ}
    (hu : IsSmoothPsh u) (hug : HasLogGrowth 1 u) (huK : ∀ x ∈ K, u x < φ x)
    (hv : v ∈ smoothClass K φ) :
    ∃ w ∈ smoothClass K φ, ∀ y, max (u y) (v y) ≤ w y

theorem IsLocallyBoundedOn.le_envelope_of_lt (hb : IsLocallyBoundedOn X K φ) (hK : IsCompact K)
    (hφ : Continuous φ) {u : Cn m → ℝ} (hu : IsSmoothPsh u) (hug : HasLogGrowth 1 u)
    (huK : ∀ x ∈ K, u x < φ x) {y : Cn m} (hy : y ∈ X) : u y ≤ envelope K φ y
```
In (S3) take c > max_K e^{-kφ}, so that u < φ on K is strict.

### P2 (missing link) from the paper's objects to `IsLocallyBoundedOn` and `IsEquilibriumOn`
Add in `RealSampling/Variety/Convergence.lean`:
```lean
theorem mem_lelongBelow_of_mem_smoothClass {K : Set M} {φ : M → ℝ} {Φ : Cn m → ℝ}
    (hΦφ : ∀ x ∈ K, Φ (toCn x) = φ x) {v : Cn m → ℝ}
    (hv : v ∈ Pluripotential.smoothClass ((fun x : M ↦ toCn (x : Rn m)) '' K) Φ) :
    v ∈ lelongBelow K φ

theorem IsEquilibriumMeasure.isEquilibriumOn_map {K : Set M} (hK : IsCompact K) {φ : M → ℝ}
    {Φ : Cn m → ℝ} (hΦ : Continuous Φ) (hΦφ : ∀ x ∈ K, Φ (toCn x) = φ x) {ν : Measure M}
    (hν : IsEquilibriumMeasure n M K φ ν) :
    Pluripotential.IsLocallyBoundedOn (complexification M) ((fun x : M ↦ toCn (x : Rn m)) '' K) Φ ∧
      Pluripotential.IsEquilibriumOn n (complexification M)
        ((fun x : M ↦ toCn (x : Rn m)) '' K) Φ (ν.map fun x : M ↦ toCn (x : Rn m))
```
The first needs the sub-mean property of smooth psh functions: `Hormander.le_circle_integral` exists in RealSampling.

### P3 (missing) admissibility of (μ, φ)
(S1)-(S3) and the existence of the bases `e k` in the final theorem need it; only the version for `refMeasure` is stated. Add in `Variety/Bergman.lean`:
```lean
theorem IsNondegenerateOn.isAdmissibleOn {μ : Measure (Cn m)} (hμ : IsNondegenerateOn X K μ)
    {ψ : Cn m → ℝ} (hψ : Continuous ψ) (k : ℕ) : IsAdmissibleOn X μ ψ k
```

### P4 (missing) shared local tools; without them several helpers will prove the same thing
`Local.lean`. `Pluripotential` has only `IsSubmean → IsSmoothPsh`, not the converse, and 4.3-4.4 need it in charts; the extension is 4.5 of the first referee and lets 6.1 reuse the global Taylor lemmas:
```lean
theorem IsSmoothPshOn.le_circle_integral {u : Cn n → ℝ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hu : IsSmoothPshOn u Ω) {z w : Cn n} (h : ∀ t : ℂ, ‖t‖ ≤ 1 → z + t • w ∈ Ω) :
    u z ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, u (z + Complex.exp (θ * Complex.I) • w)

theorem IsSmoothPshOn.exists_isSmoothPsh_eqOn {u : Cn n → ℝ} {z₀ : Cn n} {r r' : ℝ} (hr : r' < r)
    (hu : IsSmoothPshOn u (ball z₀ r)) : ∃ v : Cn n → ℝ, IsSmoothPsh v ∧ EqOn v u (ball z₀ r')
```
`Cover.lean` (used by Mass, Envelope, Bergman, Convergence; the first one is proved in `scratch/ref_new.lean`):
```lean
theorem IsLift.restrict_preimage_ball {lam : Measure (Cn m)} (hl : IsLift X π D d lam) {z : Cn n}
    {r : ℝ} {σ : Fin d → Cn n → Cn m} (h : IsSheets X π D z r σ) :
    lam.restrict (π ⁻¹' ball z r) = ∑ i, (volume.restrict (ball z r)).map (σ i)

theorem IsLift.ae_of_ae_sheets {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) {P : Cn m → Prop}
    (h : ∀ (z : Cn n) (r : ℝ) (σ : Fin d → Cn n → Cn m), IsSheets X π D z r σ →
      ∀ i, ∀ᵐ w ∂volume.restrict (ball z r), P (σ i w)) : ∀ᵐ y ∂lam, P y

theorem IsLift.lintegral_comp_proj {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) {f : Cn n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f (π y) ∂lam = d * ∫⁻ w, f w

theorem IsCover.liftDensity_le_add (hX : IsCover X π D d) {u v : Cn m → ℝ} (hu : IsSmoothPsh u)
    (hv : IsSmoothPsh v) {y : Cn m} (hy : y ∈ goodPart X π D) :
    liftDensity X π u y ≤ liftDensity X π (fun x ↦ u x + v x) y
```
`Envelope.lean` (used in Convergence for G2 with the weight V, and for v_j ≤ w_i in 8.2):
```lean
theorem IsLocallyBoundedOn.aestronglyMeasurable_envelope (hb : IsLocallyBoundedOn X K φ)
    (hXc : IsClosed X) (hK : IsCompact K) (hφ : Continuous φ) {ρ : Measure (Cn m)}
    (hρ : ρ Xᶜ = 0) : AEStronglyMeasurable (envelope K φ) ρ

theorem IsLocallyBoundedOn.envelope_le_envelopeReg (hb : IsLocallyBoundedOn X K φ)
    (hK : IsCompact K) (hφ : Continuous φ) {y : Cn m} (hy : y ∈ X) :
    envelope K φ y ≤ envelopeReg X K φ y
```

### P5 (missing, small) `exists_isCover` speaks of `polyDim S`, `polyDim_complexification` of `polyDim X`
Add in `Algebra.lean`:
```lean
theorem polyDim_zariskiHull (S : Set (Cn m)) (k : ℕ) : polyDim (zariskiHull S) k = polyDim S k
```

### P6 (organization) what the proofs need from case A is private or not imported
- `Variety/Bergman.lean` does not import `Pluripotential.Bergman`, and the lemmas for 6.1 are private there: `exists_taylor_hermForm`, `setIntegral_exp_neg_pos`, `tendsto_pow_mul_setIntegral_exp_neg`, `sq_norm_mul_le_integral`, `exists_le_add_fderiv_add_sq`. 8.1 needs `posSemidef_adjugate`, `re_trace_adjugate_mul_nonneg` (private in `Mass.lean`); section 9 needs `tendsto_of_tendsto_comp_reCn` (private in `Equilibrium.lean`). Make them public before the helpers start (`import all` may also work; not tested).
- `tendsto_bergmanOn` contains all of section 9. Optional split, with the sum of (S1)-(S4) as in `Comparison.lean`:
```lean
theorem IsCover.eventually_integral_sub_le (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ)
    (hBM : HasBernsteinMarkov μ K φ) {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, 1 ≤ k → IsONBOn X μ φ k (e k)) {v h : Cn m → ℝ} (hv : v ∈ smoothClass K φ)
    (hh : IsSmoothPsh h) {B R : ℝ} (hhB : HasLogGrowth B h) (hR : ∀ y, -R ≤ h y) {t ε η : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop,
      ∀ e₁, IsONBOn X (refMeasure π lam μ (Real.exp (-(ε * k)))) v k e₁ →
      ∀ e₂, IsONBOn X (refMeasure π lam μ (Real.exp (-(ε * k)))) (fun y ↦ v y + t * h y) k e₂ →
        (polyDim X k : ℝ)⁻¹ * (∫ y, h y * bergmanOn (fun x ↦ v x + t * h x) k e₂ y
            ∂refMeasure π lam μ (Real.exp (-(ε * k)))) -
          t⁻¹ * ((polyDim X k : ℝ)⁻¹ * ∫ y, (envelope K φ y - v y) * bergmanOn v k e₁ y
            ∂refMeasure π lam μ (Real.exp (-(ε * k)))) - 2 * ε / t - η ≤
        (polyDim X k : ℝ)⁻¹ * ∫ y, h y * bergmanOn φ k (e k) y ∂μ
```
- `Pluripotential.lean` and `RealSampling.lean` do not import the new files yet, so the default target does not build them.

### P7 (cosmetic) hypotheses that the proofs do not use
The linter of unused variables will complain, and the helpers may not change statements. Remove:
- `(hX : IsClosed X)` in `IsSheets.isHolChart` (Lean proof without it in `scratch/ref_new.lean`) and in `IsSheets.liftDensity_eq` (by hand: σ'(x) is one of the finitely many σ_j(x), and continuity decides which);
- `(hE : MeasurableSet E)` in `IsONBOn.setIntegral_bergmanOn_le` (by hand);
- `(hKn : K.Nonempty)` in `extremal_eq_envelope` (for K empty `hz` is false, because all the constants are in `lelongBelow`).

### Remark on the blueprint, 8.4
With χ_A ∈ C_c^∞(ℂᵐ) supported in {D∘π ≠ 0}, the function (1-χ_A)∘F is smooth on W without any extension "by 1".
