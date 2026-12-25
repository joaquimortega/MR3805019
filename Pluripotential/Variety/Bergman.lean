/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Bergman
public import Pluripotential.LocalBergman
public import Pluripotential.Variety.Mass
public import Pluripotential.Variety.Tightness

/-!
# Bergman measures of smooth weights on a variety

The Bergman measures of a smooth plurisubharmonic weight `ψ` on `ℂᵐ`, for the measure
`refMeasure π lam μ (c k)` with `c k` exponentially small, are asymptotically at most the
Monge–Ampère measure of `ψ` on the good part divided by the number of sheets
(`IsCover.eventually_integral_bergmanOn_le`), and at least this measure up to an error `B (Lⁿ - 1)`
if `ψ` has the growth `L log (1 + ‖z‖²)` (`IsCover.eventually_le_integral_bergmanOn`). So they
converge to it if `L = 1`. See `blueprint/M18_Varieties.md`, section 6.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

variable {K : Set (Cn m)} {μ lam : Measure (Cn m)}

/-! ## The auxiliary measure -/

/-- The density of the part of `refMeasure` that comes from the lift. -/
private noncomputable def dens (π : Cn m →L[ℂ] Cn n) (y : Cn m) : ℝ :=
  ((1 + ‖π y‖ ^ 2) ^ (n + 1))⁻¹

private lemma dens_pos (π : Cn m →L[ℂ] Cn n) (y : Cn m) : 0 < dens π y := by
  unfold dens
  positivity

private lemma dens_le_one (π : Cn m →L[ℂ] Cn n) (y : Cn m) : dens π y ≤ 1 := by
  unfold dens
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg ‖π y‖]))

private lemma continuous_dens (π : Cn m →L[ℂ] Cn n) : Continuous (dens π) := by
  unfold dens
  exact Continuous.inv₀ (by fun_prop) fun y ↦ by positivity

private lemma refMeasure_eq (π : Cn m →L[ℂ] Cn n) (lam μ : Measure (Cn m)) (c : ℝ) :
    refMeasure π lam μ c =
      lam.withDensity (fun y ↦ ENNReal.ofReal (dens π y)) + ENNReal.ofReal c • μ := by
  simp only [refMeasure, dens]

private lemma measurable_ofReal_dens (π : Cn m →L[ℂ] Cn n) :
    Measurable fun y ↦ ENNReal.ofReal (dens π y) :=
  (continuous_dens π).measurable.ennreal_ofReal

/-- A property that holds almost everywhere for the two parts holds almost everywhere for the
auxiliary measure. -/
private lemma ae_refMeasure_of_ae {P : Cn m → Prop} (h : ∀ᵐ y ∂lam, P y) (h' : ∀ᵐ y ∂μ, P y)
    (c : ℝ) : ∀ᵐ y ∂refMeasure π lam μ c, P y := by
  rw [refMeasure_eq, ae_add_measure_iff]
  exact ⟨(withDensity_absolutelyContinuous _ _).ae_le h, Measure.ae_smul_measure h' _⟩

/-- The auxiliary measure is carried by the good part and `K`. -/
theorem ae_mem_refMeasure (hl : IsLift X π D d lam) (hμ : IsNondegenerateOn X K μ) (c : ℝ) :
    ∀ᵐ y ∂refMeasure π lam μ c, y ∈ goodPart X π D ∪ K := by
  have h : ∀ᵐ y ∂lam, y ∈ goodPart X π D := mem_ae_iff.2 hl.compl_eq_zero
  have h' : ∀ᵐ y ∂μ, y ∈ K := mem_ae_iff.2 hμ.compl_eq_zero
  exact ae_refMeasure_of_ae (h.mono fun _ ↦ Or.inl) (h'.mono fun _ ↦ Or.inr) c

/-- The set that carries the auxiliary measure is a part of `X`. -/
theorem goodPart_union_subset (hμ : IsNondegenerateOn X K μ) : goodPart X π D ∪ K ⊆ X :=
  union_subset (fun _ h ↦ h.1) hμ.subset

private lemma aestronglyMeasurable_refMeasure {f : Cn m → ℝ} (h : AEStronglyMeasurable f lam)
    (h' : AEStronglyMeasurable f μ) (c : ℝ) :
    AEStronglyMeasurable f (refMeasure π lam μ c) := by
  rw [refMeasure_eq, aestronglyMeasurable_add_measure_iff]
  exact ⟨h.mono_ac (withDensity_absolutelyContinuous _ _), h'.smul_measure _⟩

/-- The two parts of an integral for the auxiliary measure. -/
private lemma setIntegral_refMeasure {h : Cn m → ℝ} {T : Set (Cn m)} (hT : MeasurableSet T) {c : ℝ}
    (hc : 0 ≤ c) (hi : Integrable h (refMeasure π lam μ c)) :
    ∫ y in T, h y ∂refMeasure π lam μ c =
      ∫ y in T, h y * dens π y ∂lam + c * ∫ y in T, h y ∂μ := by
  rw [refMeasure_eq] at hi ⊢
  rw [Measure.restrict_add, integral_add_measure hi.left_of_add_measure.integrableOn
    hi.right_of_add_measure.integrableOn, Measure.restrict_smul, integral_smul_measure,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_ofReal_dens π)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ hT, ENNReal.toReal_ofReal hc, smul_eq_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [ENNReal.toReal_ofReal (dens_pos π y).le, smul_eq_mul, mul_comm]

/-- An integrable function for the auxiliary measure, multiplied by the density, is integrable for
the lift. -/
private lemma integrable_mul_dens {h : Cn m → ℝ} {c : ℝ}
    (hi : Integrable h (refMeasure π lam μ c)) : Integrable (fun y ↦ h y * dens π y) lam := by
  rw [refMeasure_eq] at hi
  have h1 := (integrable_withDensity_iff_integrable_smul' (measurable_ofReal_dens π)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).1 hi.left_of_add_measure
  refine h1.congr (.of_forall fun y ↦ ?_)
  simp only [ENNReal.toReal_ofReal (dens_pos π y).le, smul_eq_mul, mul_comm]

/-- The auxiliary measures are finite, with a bound that does not depend on `c`. -/
theorem IsCover.exists_refMeasure_le (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) :
    ∃ C : ℝ, ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      IsFiniteMeasure (refMeasure π lam μ c) ∧ (refMeasure π lam μ c).real univ ≤ C := by
  have := hμ.isFiniteMeasure
  set I : ℝ≥0∞ := d * ∫⁻ w : Cn n, ENNReal.ofReal (((1 + ‖w‖ ^ 2) ^ (n + 1))⁻¹)
  have hIt : I < ⊤ := by
    refine ENNReal.mul_lt_top (ENNReal.natCast_lt_top d) ?_
    have h := (integrable_exp_sub_mul_logWeight (n := n) 0 (b := n + 1)
      (by linarith)).lintegral_lt_top
    refine (lintegral_congr fun w ↦ ?_).trans_lt h
    congr 1
    rw [zero_sub, Real.exp_neg, logWeight, ← Nat.cast_add_one, ← Real.log_pow,
      Real.exp_log (by positivity)]
  have hle : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → refMeasure π lam μ c univ ≤ I + μ univ := fun c _ h1 ↦ by
    rw [refMeasure, add_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hl.lintegral_comp_proj hX
        (f := fun w ↦ ENNReal.ofReal (((1 + ‖w‖ ^ 2) ^ (n + 1))⁻¹)) (by fun_prop),
      smul_apply, smul_eq_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 h1))
  have ht : I + μ univ < ⊤ := ENNReal.add_lt_top.2 ⟨hIt, measure_lt_top _ _⟩
  refine ⟨(I + μ univ).toReal, fun c h0 h1 ↦ ⟨⟨(hle c h0 h1).trans_lt ht⟩, ?_⟩⟩
  exact ENNReal.toReal_mono ht.ne (hle c h0 h1)

/-- The lift is finite on the compact sets. -/
private lemma measure_lt_top_of_isCompact (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {T : Set (Cn m)} (hT : IsCompact T) : lam T < ⊤ := by
  have hT' := hT.image π.continuous
  have h := hl.lintegral_comp_proj hX (f := (π '' T).indicator 1)
    (measurable_one.indicator hT'.measurableSet)
  rw [lintegral_indicator_one hT'.measurableSet] at h
  refine lt_of_le_of_lt ?_ (h.trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top d) hT'.measure_lt_top))
  rw [← lintegral_indicator_one hT.measurableSet]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy, indicator_of_mem (mem_image_of_mem π hy), Pi.one_apply, Pi.one_apply]
  · rw [indicator_of_notMem hy]
    exact zero_le

/-! ## Admissibility -/

/-- If the integral of `|p|² e^{-kψ}` is zero then `p` vanishes almost everywhere. -/
private lemma ae_polyEval_eq_zero {ρ : Measure (Cn m)} {ψ : Cn m → ℝ} {k : ℕ}
    {p : MvPolynomial (Fin m) ℂ}
    (hi : Integrable (fun y ↦ ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) ρ)
    (h : ¬ 0 < ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ) :
    ∀ᵐ y ∂ρ, polyEval p y = 0 := by
  have h0 : ∀ y, 0 ≤ ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) := fun y ↦ by positivity
  have h1 := (integral_eq_zero_iff_of_nonneg h0 hi).1
    (le_antisymm (not_lt.1 h) (integral_nonneg h0))
  filter_upwards [h1] with y hy
  simpa [Real.exp_ne_zero] using hy

/-- Admissibility for a nondegenerate measure on a compact set. -/
theorem IsNondegenerateOn.isAdmissibleOn (hμ : IsNondegenerateOn X K μ)
    {ψ : Cn m → ℝ} (hψ : Continuous ψ) (k : ℕ) : IsAdmissibleOn X μ ψ k := by
  have := hμ.isFiniteMeasure
  have hint : ∀ p : MvPolynomial (Fin m) ℂ,
      Integrable (fun y ↦ ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) μ := fun p ↦
    integrable_of_compl_null hμ.isCompact hμ.compl_eq_zero (continuous_weighted p hψ k)
  refine ⟨measure_mono_null (compl_subset_compl.2 hμ.subset) hμ.compl_eq_zero,
    fun p _ ↦ hint p, fun p _ ⟨y, hy, hpy⟩ ↦ ?_⟩
  by_contra h
  exact hpy (hμ.eq_zero p (ae_polyEval_eq_zero (hint p) h) y hy)

/-- The growth of a polynomial of degree at most `k`. -/
private lemma exists_sq_norm_polyEval_le_mul_exp {p : MvPolynomial (Fin m) ℂ} {k : ℕ}
    (hp : p.totalDegree ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖polyEval p y‖ ^ 2 ≤ C * Real.exp (k * logWeight y) := by
  obtain ⟨C, hC1, hC⟩ := exists_sq_norm_polyEval_le p
  refine ⟨C, by positivity, fun y ↦ (hC y).trans ?_⟩
  rw [Real.exp_natCast_mul, logWeight, Real.exp_log (by positivity)]
  gcongr
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Admissibility for the auxiliary measure. The weight need not be continuous. -/
theorem IsCover.isAdmissibleOn_refMeasure (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) {ψ : Cn m → ℝ} {C : ℝ}
    (hm : AEStronglyMeasurable ψ lam) (hm' : AEStronglyMeasurable ψ μ)
    (hψ : ∀ y ∈ X, logWeight y - C ≤ ψ y) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IsAdmissibleOn X (refMeasure π lam μ c) ψ k := by
  have := hμ.isFiniteMeasure
  have hXae : ∀ᵐ y ∂refMeasure π lam μ c, y ∈ X :=
    (ae_mem_refMeasure hl hμ c).mono fun y hy ↦ goodPart_union_subset hμ hy
  have hfin : IsFiniteMeasure (refMeasure π lam μ c) := by
    obtain ⟨_, h⟩ := hX.exists_refMeasure_le hl hμ
    have h0 := (h 0 le_rfl zero_le_one).1
    rw [refMeasure, ENNReal.ofReal_zero, zero_smul, add_zero] at h0
    rw [refMeasure]
    have : IsFiniteMeasure (ENNReal.ofReal c • μ) := Measure.smul_finite μ ENNReal.ofReal_ne_top
    infer_instance
  have hint : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → Integrable
      (fun y ↦ ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) (refMeasure π lam μ c) := by
    intro p hp
    obtain ⟨M, hM0, hM⟩ := exists_sq_norm_polyEval_le_mul_exp hp
    refine Integrable.of_bound (C := M * Real.exp (k * C)) ?_ ?_
    · exact ((continuous_polyEval p).norm.pow 2).aestronglyMeasurable.mul
        (Real.continuous_exp.comp_aestronglyMeasurable
          ((aestronglyMeasurable_refMeasure hm hm' c).const_mul _).neg)
    · filter_upwards [hXae] with y hy
      rw [Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_right (hM y) (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM0
      have h2 := mul_le_mul_of_nonneg_left (hψ y hy) (Nat.cast_nonneg (α := ℝ) k)
      linarith
  refine ⟨mem_ae_iff.1 hXae, hint, fun p hp ⟨y, hy, hpy⟩ ↦ ?_⟩
  by_contra h
  have h1 := ae_polyEval_eq_zero (hint p hp) h
  rw [refMeasure, ae_add_measure_iff] at h1
  refine hpy (hμ.eq_zero p ?_ y hy)
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 hc).ne').1 h1.2

/-! ## Local estimates -/

/-- The integral in a part of a sheet is bounded by the integral for the auxiliary measure. -/
private lemma mul_setIntegral_sheet_le (hl : IsLift X π D d lam) {z : Cn n} {r : ℝ}
    {σ : Fin d → Cn n → Cn m} (h : IsSheets X π D z r σ) (i : Fin d) {x : Cn n} {s : ℝ}
    (hs : closedBall x s ⊆ ball z r) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ w ∈ ball x s, κ ≤ ((1 + ‖w‖ ^ 2) ^ (n + 1))⁻¹) {g : Cn m → ℝ} (hg : Continuous g)
    (hg0 : ∀ y, 0 ≤ g y) {c : ℝ} (hi : Integrable g (refMeasure π lam μ c)) :
    κ * ∫ w in ball x s, g (σ i w) ≤ ∫ y, g y ∂refMeasure π lam μ c := by
  have hs' : ball x s ⊆ ball z r := ball_subset_closedBall.trans hs
  have hσ : ContinuousOn (fun w ↦ g (σ i w)) (closedBall x s) :=
    hg.comp_continuousOn ((h.differentiableOn i).continuousOn.mono hs)
  have hint : IntegrableOn (fun w ↦ g (σ i w)) (ball x s) :=
    (hσ.integrableOn_compact (isCompact_closedBall x s)).mono_set ball_subset_closedBall
  set G : Cn m → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (dens π y) * ENNReal.ofReal (g y)
  have hGm : Measurable G := (measurable_ofReal_dens π).mul hg.measurable.ennreal_ofReal
  have hTm : MeasurableSet (π ⁻¹' ball x s) := π.continuous.measurable measurableSet_ball
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg0),
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall hg0), ENNReal.ofReal_mul hκ0,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun w ↦ hg0 _)]
  calc ENNReal.ofReal κ * ∫⁻ w in ball x s, ENNReal.ofReal (g (σ i w))
      = ∫⁻ w in ball x s, ENNReal.ofReal κ * ENNReal.ofReal (g (σ i w)) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ w in ball x s, (π ⁻¹' ball x s).indicator G (σ i w) := by
        refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
        have hp := h.proj i w (hs' hw)
        rw [indicator_of_mem (show σ i w ∈ π ⁻¹' ball x s by rwa [mem_preimage, hp])]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [dens, hp]
        exact hκ w hw
    _ ≤ ∫⁻ w in ball z r, (π ⁻¹' ball x s).indicator G (σ i w) := lintegral_mono_set hs'
    _ ≤ ∫⁻ w in ball z r, ∑ j, (π ⁻¹' ball x s).indicator G (σ j w) :=
        lintegral_mono fun w ↦ Finset.single_le_sum
          (f := fun j ↦ (π ⁻¹' ball x s).indicator G (σ j w)) (fun _ _ ↦ zero_le)
          (Finset.mem_univ i)
    _ = ∫⁻ y in π ⁻¹' ball z r, (π ⁻¹' ball x s).indicator G y ∂lam :=
        (hl.setLIntegral_eq z r σ h _ (hGm.indicator hTm)).symm
    _ ≤ ∫⁻ y, G y ∂lam :=
        (setLIntegral_le_lintegral _ _).trans (lintegral_mono (indicator_le_self _ _))
    _ = ∫⁻ y, ENNReal.ofReal (g y) ∂lam.withDensity (fun y ↦ ENNReal.ofReal (dens π y)) :=
        (lintegral_withDensity_eq_lintegral_mul lam (measurable_ofReal_dens π)
          hg.measurable.ennreal_ofReal).symm
    _ ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂refMeasure π lam μ c := by
        rw [refMeasure_eq]
        exact lintegral_mono' (Measure.le_add_right le_rfl) le_rfl

/-- A polynomial in a sheet is holomorphic. -/
private lemma differentiableOn_polyEval_sheet {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (i : Fin d) (p : MvPolynomial (Fin m) ℂ) :
    DifferentiableOn ℂ (fun w ↦ polyEval p (σ i w)) (ball z r) := by
  have hp : Differentiable ℂ (polyEval p) := fun y ↦
    (AnalyticAt.aeval_mvPolynomial (f := fun (y : Cn m) i ↦ y i) (z := y)
      (fun i ↦ (EuclideanSpace.proj (𝕜 := ℂ) i).analyticAt y) p).differentiableAt
  exact hp.comp_differentiableOn (h.differentiableOn i)

/-- A lower bound for the density on a ball. -/
private lemma inv_le_inv_of_mem_ball {x : Cn n} {s : ℝ} {w : Cn n} (hw : w ∈ ball x s) :
    ((1 + (‖x‖ + s) ^ 2) ^ (n + 1))⁻¹ ≤ ((1 + ‖w‖ ^ 2) ^ (n + 1))⁻¹ := by
  have h1 : ‖w‖ ≤ ‖x‖ + s := by
    have h2 := norm_le_norm_add_norm_sub' w x
    have h3 := mem_ball_iff_norm.1 hw
    linarith
  gcongr

/-- **The local upper bound on `X`** near a point where `D` does not vanish. -/
private lemma exists_sq_norm_polyEval_le_ball (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {ψ : Cn m → ℝ} (hψ : IsSmoothPsh ψ) {x : Cn n} (hD : polyEval D x ≠ 0) (μ : Measure (Cn m)) :
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ (c : ℝ) (p : MvPolynomial (Fin m) ℂ),
      Integrable (fun y ↦ ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) (refMeasure π lam μ c) →
        ∀ y ∈ X, π y ∈ closedBall x r → ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ≤
          C * (k : ℝ) ^ n *
            ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂refMeasure π lam μ c := by
  obtain ⟨r, σ, h⟩ := hX.exists_isSheets x hD
  have hr := h.pos
  choose χ hχ hχe using fun i ↦ (h.isSmoothPshOn i hψ).exists_isSmoothPsh_eqOn (half_lt_self hr)
  choose C hC0 hC using fun i ↦ exists_sq_norm_mul_exp_le (hχ i).contDiff
    (isCompact_closedBall x (r / 8)) (ρ := r / 4) (r := r / 2) (by linarith) (by linarith)
  set κ : ℝ := ((1 + (‖x‖ + r) ^ 2) ^ (n + 1))⁻¹
  have hκ : 0 < κ := by positivity
  refine ⟨r / 8, by linarith, (∑ i, C i) * κ⁻¹,
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ (hC0 i).le) (inv_nonneg.2 hκ.le),
    fun k hk c p hi y hy hyx ↦ ?_⟩
  have hI0 : 0 ≤ ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂refMeasure π lam μ c :=
    integral_nonneg fun y ↦ by positivity
  have hyr : π y ∈ ball x r := closedBall_subset_ball (by linarith) hyx
  obtain ⟨i, hiy⟩ := h.surjective y hy hyr
  have hsub : closedBall (π y) (r / 4) ⊆ ball x (r / 2) := fun w hw ↦ by
    rw [mem_closedBall] at hw hyx
    rw [mem_ball]
    linarith [dist_triangle w (π y) x]
  have hsub' : ball (π y) (r / 2) ⊆ ball x r := fun w hw ↦ by
    rw [mem_closedBall] at hyx
    rw [mem_ball] at hw ⊢
    linarith [dist_triangle w (π y) x]
  have hsub'' := hsub.trans (ball_subset_ball (half_le_self hr.le))
  have h1 := hC i k hk (π y) hyx _ ((differentiableOn_polyEval_sheet h i p).mono hsub')
  have h2 := mul_setIntegral_sheet_le (μ := μ) (c := c) hl h i hsub'' hκ.le
    (fun w hw ↦ inv_le_inv_of_mem_ball (hsub'' (ball_subset_closedBall hw)))
    (continuous_weighted p hψ.contDiff.continuous k) (fun y ↦ by positivity) hi
  have h0 : χ i (π y) = ψ y :=
    (hχe i (hsub (mem_closedBall_self (by linarith)))).trans (congrArg ψ hiy)
  rw [h0, hiy,
    setIntegral_congr_fun measurableSet_ball fun w hw ↦ by
      rw [hχe i (hsub (ball_subset_closedBall hw))]] at h1
  rw [← le_inv_mul_iff₀ hκ] at h2
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 ?_).trans ?_)
  · have := (hC0 i).le
    positivity
  · have h3 : C i ≤ ∑ i, C i :=
      Finset.single_le_sum (fun i _ ↦ (hC0 i).le) (Finset.mem_univ i)
    have h4 := mul_le_mul_of_nonneg_right h3
      (mul_nonneg (mul_nonneg (inv_nonneg.2 hκ.le) (pow_nonneg (Nat.cast_nonneg k) n))
        hI0)
    linarith

/-- **The local upper bound on `X`**, uniform over the compact sets where `D` does not vanish. -/
private lemma exists_sq_norm_polyEval_le_of_isCompact (hX : IsCover X π D d)
    (hl : IsLift X π D d lam) {ψ : Cn m → ℝ} (hψ : IsSmoothPsh ψ) {T : Set (Cn n)}
    (hT : IsCompact T) (hD : ∀ w ∈ T, polyEval D w ≠ 0) (μ : Measure (Cn m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ (c : ℝ) (p : MvPolynomial (Fin m) ℂ),
      Integrable (fun y ↦ ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) (refMeasure π lam μ c) →
        ∀ y ∈ X, π y ∈ T → ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ≤ C * (k : ℝ) ^ n *
          ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂refMeasure π lam μ c := by
  have hI0 (k : ℕ) (c : ℝ) (p : MvPolynomial (Fin m) ℂ) :
      0 ≤ ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂refMeasure π lam μ c :=
    integral_nonneg fun y ↦ by positivity
  refine hT.induction_on (p := fun T ↦ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
    ∀ (c : ℝ) (p : MvPolynomial (Fin m) ℂ),
      Integrable (fun y ↦ ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) (refMeasure π lam μ c) →
        ∀ y ∈ X, π y ∈ T → ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ≤ C * (k : ℝ) ^ n *
          ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂refMeasure π lam μ c)
    ⟨0, le_rfl, fun _ _ _ _ _ _ _ h ↦ h.elim⟩
    (fun S S' hS ⟨C, h0, h⟩ ↦ ⟨C, h0, fun k hk c p hi y hy hT ↦ h k hk c p hi y hy (hS hT)⟩)
    (fun S S' ⟨C, h0, h⟩ ⟨C', _, h'⟩ ↦ ⟨max C C', h0.trans (le_max_left _ _),
      fun k hk c p hi y hy hT ↦ ?_⟩) fun x hx ↦ ?_
  · rcases hT with hT | hT
    · refine (h k hk c p hi y hy hT).trans (mul_le_mul_of_nonneg_right ?_ (hI0 k c p))
      gcongr
      exact le_max_left _ _
    · refine (h' k hk c p hi y hy hT).trans (mul_le_mul_of_nonneg_right ?_ (hI0 k c p))
      gcongr
      exact le_max_right _ _
  · obtain ⟨r, hr, C, hC0, hC⟩ := exists_sq_norm_polyEval_le_ball hX hl hψ (hD x hx) μ
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr), C, hC0, hC⟩

/-- **The local upper bound with the sharp constant** at a point of the good part. -/
private lemma eventually_sq_norm_polyEval_le (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {ψ : Cn m → ℝ} (hψ : IsSmoothPsh ψ) {y : Cn m} (hy : y ∈ goodPart X π D) (μ : Measure (Cn m))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ (c : ℝ) (p : MvPolynomial (Fin m) ℂ),
      Integrable (fun y ↦ ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) (refMeasure π lam μ c) →
        ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ≤
          (liftDensity X π ψ y / n.factorial + δ) * (dens π y)⁻¹ * (k : ℝ) ^ n *
            ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂refMeasure π lam μ c := by
  obtain ⟨r, σ, i, h, hb, hiy⟩ := hX.exists_sheet hy
  have hr := h.pos
  obtain ⟨χ, hχ, hχe⟩ := (h.isSmoothPshOn i hψ).exists_isSmoothPsh_eqOn (half_lt_self hr)
  have hma : maDensity χ (π y) = liftDensity X π ψ y := by
    conv_rhs => rw [← hiy]
    rw [h.liftDensity_eq ψ i hb]
    exact maDensity_congr (hχe.eventuallyEq_of_mem (ball_mem_nhds _ (half_pos hr)))
  set a : ℝ := liftDensity X π ψ y / n.factorial
  have ha : 0 ≤ a := div_nonneg (hX.liftDensity_nonneg hψ hy) (Nat.cast_nonneg _)
  -- the density varies little on a small ball
  set κ : ℝ := dens π y * ((a + δ / 2) / (a + δ))
  have hκ0 : 0 < κ := mul_pos (dens_pos π y) (by positivity)
  have hκ1 : κ < dens π y := mul_lt_of_lt_one_right (dens_pos π y)
    ((div_lt_one (by positivity)).2 (by linarith))
  obtain ⟨s', hs'0, hs'⟩ : ∃ s > 0, ∀ w ∈ ball (π y) s, κ ≤ ((1 + ‖w‖ ^ 2) ^ (n + 1))⁻¹ := by
    have hc : Continuous fun w : Cn n ↦ ((1 + ‖w‖ ^ 2) ^ (n + 1))⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun y ↦ by positivity
    obtain ⟨s, hs, hs'⟩ := Metric.eventually_nhds_iff_ball.1
      ((hc.tendsto (π y)).eventually_const_lt hκ1)
    exact ⟨s, hs, fun w hw ↦ (hs' w hw).le⟩
  set s := min s' (r / 4)
  have hs0 : 0 < s := lt_min hs'0 (by linarith)
  have hsr : s < r / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hsub : closedBall (π y) s ⊆ ball (π y) (r / 2) := closedBall_subset_ball hsr
  have hsub' : ball (π y) (r / 2) ⊆ ball (π y) r := ball_subset_ball (half_le_self hr.le)
  filter_upwards [eventually_sq_norm_mul_exp_le hχ (π y) hs0 hsr (half_pos hδ)] with k hk c p hi
  have h1 := hk _ ((differentiableOn_polyEval_sheet h i p).mono hsub')
  have h2 := mul_setIntegral_sheet_le (μ := μ) (c := c) hl h i (hsub.trans hsub') hκ0.le
    (fun w hw ↦ hs' w (ball_subset_ball (min_le_left _ _) hw))
    (continuous_weighted p hψ.contDiff.continuous k) (fun y ↦ by positivity) hi
  have h0 : χ (π y) = ψ y := (hχe (mem_ball_self (half_pos hr))).trans (congrArg ψ hiy)
  rw [h0, hiy, hma,
    setIntegral_congr_fun measurableSet_ball fun w hw ↦ by
      rw [hχe (hsub (ball_subset_closedBall hw))]] at h1
  rw [← le_inv_mul_iff₀ hκ0] at h2
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
  have h3 : κ⁻¹ = (dens π y)⁻¹ * ((a + δ) / (a + δ / 2)) := by rw [mul_inv, inv_div]
  have h4 : a + δ / 2 ≠ 0 := by positivity
  change (a + δ / 2) * (k : ℝ) ^ n * (κ⁻¹ * _) = _
  rw [h3]
  clear_value a
  field_simp

/-! ## Tightness -/

private lemma IsCover.exists_polyEval_ne_zero (hX : IsCover X π D d) : ∃ w, polyEval D w ≠ 0 := by
  by_contra! h
  exact hX.ne_zero (MvPolynomial.funext fun x ↦ by
    rw [map_zero]
    exact h (WithLp.toLp 2 x))

private lemma IsCover.goodPart_nonempty (hX : IsCover X π D d) : (goodPart X π D).Nonempty := by
  obtain ⟨w, hw⟩ := hX.exists_polyEval_ne_zero
  obtain ⟨r, σ, h⟩ := hX.exists_isSheets w hw
  exact ⟨_, h.mem_goodPart ⟨0, hX.one_le⟩ (mem_ball_self h.pos)⟩

/-- A bound for the weights in the sheets that depends only on the constant in their growth. -/
private lemma exists_weight_sheet_le {z : Cn n} {r s : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (hs : closedBall z s ⊆ ball z r) (C₁ : ℝ) :
    ∃ B : ℝ, ∀ ψ : Cn m → ℝ, (∀ y ∈ goodPart X π D, ψ y ≤ C₁ * logWeight y + C₁) →
      ∀ i, ∀ w ∈ closedBall z s, ψ (σ i w) ≤ B := by
  choose Λ hΛ using fun i ↦ (isCompact_closedBall z s).exists_bound_of_continuousOn
    (contDiff_logWeight.continuous.comp_continuousOn
      ((h.differentiableOn i).continuousOn.mono hs))
  refine ⟨|C₁| * ∑ i, |Λ i| + |C₁|, fun ψ hψ i w hw ↦ ?_⟩
  have h1 : logWeight (σ i w) ≤ ∑ i, |Λ i| := ((Real.le_norm_self _).trans (hΛ i w hw)).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |Λ i|)
      (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i)))
  refine (hψ _ (h.mem_goodPart i (hs hw))).trans (add_le_add ?_ (le_abs_self _))
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (logWeight_nonneg _)).trans
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))

/-- On a ball where the weight `χ` is at most `B`, the integral of `‖F‖²` is at most `e^{kB}` times
that of `‖F‖² e^{-kχ}`. -/
private lemma setIntegral_sq_norm_le_exp_mul {F : Cn n → ℂ} {χ : Cn n → ℝ} {a : Cn n} {r B : ℝ}
    (k : ℕ) (hF : ContinuousOn F (closedBall a r)) (hχ : ContinuousOn χ (closedBall a r))
    (hB : ∀ w ∈ ball a r, χ w ≤ B) :
    ∫ w in ball a r, ‖F w‖ ^ 2 ≤
      Real.exp (k * B) * ∫ w in ball a r, ‖F w‖ ^ 2 * Real.exp (-(k * χ w)) := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on
    (((hF.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall)
    ((((hF.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn
      (hχ.const_mul (k : ℝ)).neg)).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall |>.const_mul _)
    measurableSet_ball fun w hw ↦ ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp ?_)
  have h := mul_le_mul_of_nonneg_left (hB w hw) (Nat.cast_nonneg (α := ℝ) k)
  linarith

/-- The values of a polynomial over a small ball are controlled by the norm, with a constant that
depends only on an upper bound of the weight. -/
private lemma exists_sq_norm_polyEval_le_exp_mul (hl : IsLift X π D d lam) {z : Cn n} {r : ℝ}
    {σ : Fin d → Cn n → Cn m} (h : IsSheets X π D z r σ) (C₁ : ℝ) (μ : Measure (Cn m)) :
    ∃ C₂ : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ ψ : Cn m → ℝ, Continuous ψ →
      (∀ y ∈ goodPart X π D, ψ y ≤ C₁ * logWeight y + C₁) →
        ∀ (c : ℝ) (p : MvPolynomial (Fin m) ℂ),
          Integrable (fun y ↦ ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) (refMeasure π lam μ c) →
            ∀ y ∈ goodPart X π D, π y ∈ closedBall z (r / 8) → ‖polyEval p y‖ ^ 2 ≤
              Real.exp (C₂ * k) *
                ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂refMeasure π lam μ c := by
  have hr := h.pos
  obtain ⟨C, hC0, hC⟩ := exists_sq_norm_mul_exp_le (χ := fun _ : Cn n ↦ (0 : ℝ)) contDiff_const
    (isCompact_closedBall z (r / 8)) (ρ := r / 4) (r := r / 2) (by linarith) (by linarith)
  have hsb : closedBall z (r / 2) ⊆ ball z r := closedBall_subset_ball (half_lt_self hr)
  obtain ⟨B, hB⟩ := exists_weight_sheet_le h hsb C₁
  set κ : ℝ := ((1 + (‖z‖ + r) ^ 2) ^ (n + 1))⁻¹
  have hκ : 0 < κ := by positivity
  refine ⟨B + max (Real.log (C * κ⁻¹)) 0, fun k hk ψ hψc hψ c p hi y hy hyz ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨i, hiy⟩ := h.surjective y hy.1 (closedBall_subset_ball (by linarith) hyz)
  have hsub : closedBall (π y) (r / 4) ⊆ closedBall z (r / 2) := fun w hw ↦ by
    rw [mem_closedBall] at hw hyz ⊢
    linarith [dist_triangle w (π y) z]
  have hsub' : ball (π y) (r / 2) ⊆ ball z r := fun w hw ↦ by
    rw [mem_closedBall] at hyz
    rw [mem_ball] at hw ⊢
    linarith [dist_triangle w (π y) z]
  have hF := differentiableOn_polyEval_sheet h i p
  have h1 := hC 1 le_rfl (π y) hyz _ (hF.mono hsub')
  have h2 := mul_setIntegral_sheet_le (μ := μ) (c := c) hl h i (hsub.trans hsb) hκ.le
    (fun w hw ↦ inv_le_inv_of_mem_ball (hsb (hsub (ball_subset_closedBall hw))))
    (continuous_weighted p hψc k) (fun y ↦ by positivity) hi
  simp only [hiy, mul_zero, neg_zero, Real.exp_zero, mul_one, Nat.cast_one, one_pow] at h1
  rw [← le_inv_mul_iff₀ hκ] at h2
  have hFc : ContinuousOn (fun w ↦ polyEval p (σ i w)) (closedBall (π y) (r / 4)) :=
    hF.continuousOn.mono (hsub.trans hsb)
  have hψσ : ContinuousOn (fun w ↦ ψ (σ i w)) (closedBall (π y) (r / 4)) :=
    hψc.comp_continuousOn ((h.differentiableOn i).continuousOn.mono (hsub.trans hsb))
  have h3 := setIntegral_sq_norm_le_exp_mul k hFc hψσ fun w hw ↦
    hB ψ hψ i w (hsub (ball_subset_closedBall hw))
  set I := ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂refMeasure π lam μ c
  have h5 : C * κ⁻¹ ≤ Real.exp (max (Real.log (C * κ⁻¹)) 0 * k) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hk1)
  calc ‖polyEval p y‖ ^ 2 ≤ C * (Real.exp (k * B) * (κ⁻¹ * I)) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (h3.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)) hC0.le)
    _ = Real.exp (B * k) * (C * κ⁻¹) * I := by rw [mul_comm (k : ℝ) B]; ring
    _ ≤ Real.exp (B * k) * Real.exp (max (Real.log (C * κ⁻¹)) 0 * k) * I := by gcongr
    _ = _ := by rw [← Real.exp_add, ← add_mul]

/-- Uniform tightness of the Bergman measures. -/
theorem IsCover.exists_tightness_refMeasure (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) (C₁ : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ A : ℝ, 1 ≤ A → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∀ ψ : Cn m → ℝ, IsSmoothPsh ψ → (∀ y, logWeight y - C₁ ≤ ψ y) →
        (∀ y ∈ goodPart X π D, ψ y ≤ C₁ * logWeight y + C₁) →
        ∀ e, IsONBOn X (refMeasure π lam μ c) ψ k e →
          (polyDim X k : ℝ)⁻¹ * ∫ y in {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A}ᶜ,
            bergmanOn ψ k e y ∂refMeasure π lam μ c ≤ C' / √A := by
  obtain ⟨z, hz⟩ := hX.exists_polyEval_ne_zero
  obtain ⟨r, σ, h⟩ := hX.exists_isSheets z hz
  have hr := h.pos
  obtain ⟨CR, hCR⟩ := hX.exists_refMeasure_le hl hμ
  obtain ⟨C₂, hC₂⟩ := exists_sq_norm_polyEval_le_exp_mul hl h C₁ μ
  set C₃ : ℝ := max C₁ (max CR C₂)
  obtain ⟨C', h0, hC'⟩ := hX.exists_tightness (a := z) (r := r / 8) (by linarith)
    (fun w hw ↦ h.ne_zero w (closedBall_subset_ball (by linarith) hw)) C₃
  refine ⟨C', h0, fun A hA ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hC' A hA
  refine ⟨max k₀ 1, fun k hk c hc hc1 ψ hψ hlow hup e he ↦ ?_⟩
  have hψc := hψ.contDiff.continuous
  have had := hX.isAdmissibleOn_refMeasure hl hμ hψc.aestronglyMeasurable
    hψc.aestronglyMeasurable (fun y _ ↦ hlow y) hc k
  refine hk₀ k ((le_max_left _ _).trans hk) _ ψ hψc.measurable (hCR c hc.le hc1).1
    ((hCR c hc.le hc1).2.trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun y ↦ (sub_le_sub_left (le_max_left _ _) _).trans (hlow y)) had
    (fun p hp y hy hyz ↦ ?_) e he
  refine (hC₂ k ((le_max_right _ _).trans hk) ψ hψc hup c p (had.integrable p hp) y hy hyz).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (integral_nonneg fun y ↦ by positivity))
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (Nat.cast_nonneg k)

/-! ## The Bergman functions -/

private lemma continuous_bergmanOn {ψ : Cn m → ℝ} (hψ : Continuous ψ) (k : ℕ) {ι : Type*}
    [Fintype ι] (e : ι → MvPolynomial (Fin m) ℂ) : Continuous (bergmanOn ψ k e) := by
  unfold bergmanOn
  exact (continuous_finsetSum _ fun i _ ↦ (continuous_polyEval (e i)).norm.pow 2).mul
    (by fun_prop)

/-- On `X` the Bergman function does not depend on the orthonormal basis. -/
private lemma bergmanOn_eq {ρ : Measure (Cn m)} {ψ : Cn m → ℝ} {k : ℕ}
    (h : IsAdmissibleOn X ρ ψ k) {e e' : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : IsONBOn X ρ ψ k e) (he' : IsONBOn X ρ ψ k e') {y : Cn m} (hy : y ∈ X) :
    bergmanOn ψ k e y = bergmanOn ψ k e' y :=
  le_antisymm
    (he.bergmanOn_le h (bergmanOn_nonneg _ _ _ _) fun _ hp ↦ he'.sq_norm_le h hp hy)
    (he'.bergmanOn_le h (bergmanOn_nonneg _ _ _ _) fun _ hp ↦ he.sq_norm_le h hp hy)

/-- The dimensions grow like `d kⁿ / n!`. -/
private lemma tendsto_polyDim_div_pow (hX : IsCover X π D d) :
    Tendsto (fun k : ℕ ↦ (polyDim X k : ℝ) / (k : ℝ) ^ n) atTop (𝓝 (d / n.factorial)) := by
  obtain ⟨C, hC⟩ := hX.abs_polyDim_sub_le
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ ↦ C / (k : ℝ))
      atTop (𝓝 0)))
  filter_upwards [eventually_ge_atTop 1] with k hk
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (polyDim X k : ℝ) / (k : ℝ) ^ n - d / n.factorial =
      (polyDim X k - d * (k : ℝ) ^ n / n.factorial) / (k : ℝ) ^ n := by
    field_simp
  rw [h1, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  exact (hC k hk).trans_eq (by ring)

private lemma tendsto_pow_div_polyDim (hX : IsCover X π D d) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ n / polyDim X k) atTop (𝓝 (n.factorial / d)) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast hX.one_le
  have h := (tendsto_polyDim_div_pow hX).inv₀ (by positivity)
  simpa only [inv_div] using h

private lemma eventually_polyDim_pos (hX : IsCover X π D d) :
    ∀ᶠ k : ℕ in atTop, (0 : ℝ) < polyDim X k := by
  have hd : (0 : ℝ) < d := by exact_mod_cast hX.one_le
  filter_upwards [(tendsto_polyDim_div_pow hX).eventually_const_lt
    (show (0 : ℝ) < d / n.factorial by positivity)] with k hk
  refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h ↦ ?_
  rw [← h, zero_div] at hk
  exact hk.false

/-- The Bergman functions are `O(kⁿ)` on the compact sets of the good part. -/
private lemma exists_bergmanOn_le (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {ψ : Cn m → ℝ} (hψ : IsSmoothPsh ψ) {T : Set (Cn m)} (hT : IsCompact T)
    (hTX : T ⊆ goodPart X π D) (μ : Measure (Cn m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ c : ℝ, IsAdmissibleOn X (refMeasure π lam μ c) ψ k →
      ∀ e, IsONBOn X (refMeasure π lam μ c) ψ k e → ∀ y ∈ T,
        bergmanOn ψ k e y ≤ C * (k : ℝ) ^ n := by
  obtain ⟨C, h0, hC⟩ := exists_sq_norm_polyEval_le_of_isCompact hX hl hψ (hT.image π.continuous)
    (by rintro _ ⟨y, hy, rfl⟩; exact (hTX hy).2) μ
  exact ⟨C, h0, fun k hk c had e he y hy ↦ he.bergmanOn_le had (by positivity) fun p hp ↦
    hC k hk c p (had.integrable p hp) y (hTX hy).1 (mem_image_of_mem π hy)⟩

/-- **The upper bound for the Bergman functions** at a point of the good part. -/
private lemma eventually_bergmanOn_le (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {ψ : Cn m → ℝ} (hψ : IsSmoothPsh ψ) {y : Cn m} (hy : y ∈ goodPart X π D) (μ : Measure (Cn m))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ c : ℝ, IsAdmissibleOn X (refMeasure π lam μ c) ψ k →
      ∀ e, IsONBOn X (refMeasure π lam μ c) ψ k e →
        (polyDim X k : ℝ)⁻¹ * bergmanOn ψ k e y * dens π y ≤
          (d : ℝ)⁻¹ * liftDensity X π ψ y + δ := by
  have hd : (0 : ℝ) < d := by exact_mod_cast hX.one_le
  have hdens := dens_pos π y
  have ha : 0 ≤ liftDensity X π ψ y := hX.liftDensity_nonneg hψ hy
  set δ' : ℝ := δ * d / (2 * n.factorial)
  have hδ' : 0 < δ' := by positivity
  have hlim := (tendsto_pow_div_polyDim hX).const_mul (liftDensity X π ψ y / n.factorial + δ')
  have hlt : (liftDensity X π ψ y / n.factorial + δ') * (n.factorial / d) <
      (d : ℝ)⁻¹ * liftDensity X π ψ y + δ := by
    have h1 : (liftDensity X π ψ y / n.factorial + δ') * (n.factorial / d) =
        (d : ℝ)⁻¹ * liftDensity X π ψ y + δ / 2 := by
      simp only [δ']
      field_simp
    rw [h1]
    linarith
  filter_upwards [hlim.eventually_lt_const hlt, eventually_sq_norm_polyEval_le hX hl hψ hy μ hδ',
    eventually_polyDim_pos hX] with k h1 h2 hN c had e he
  have h3 := he.bergmanOn_le had (M := (liftDensity X π ψ y / n.factorial + δ') *
    (dens π y)⁻¹ * (k : ℝ) ^ n) (by positivity) fun p hp ↦ h2 c p (had.integrable p hp)
  refine le_trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hN.le)) hdens.le) ?_) h1.le
  field_simp

/-- The positive part of the difference between the densities of the Bergman measures and that of
the Monge–Ampère measure tends to zero in the mean on the compact sets. -/
private lemma tendsto_setIntegral_posPart (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {ψ : Cn m → ℝ} (hψ : IsSmoothPsh ψ) {T : Set (Cn m)} (hT : IsCompact T)
    (hTX : T ⊆ goodPart X π D) {c : ℕ → ℝ}
    (had : ∀ k, IsAdmissibleOn X (refMeasure π lam μ (c k)) ψ k)
    {e : ∀ k, Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, IsONBOn X (refMeasure π lam μ (c k)) ψ k (e k)) :
    Tendsto (fun k ↦ ∫ y in T, max ((polyDim X k : ℝ)⁻¹ * bergmanOn ψ k (e k) y * dens π y -
      (d : ℝ)⁻¹ * liftDensity X π ψ y) 0 ∂lam) atTop (𝓝 0) := by
  have hψc := hψ.contDiff.continuous
  have hTm := hT.measurableSet
  obtain ⟨C, hC0, hC⟩ := exists_bergmanOn_le hX hl hψ hT hTX μ
  have hTfin := measure_lt_top_of_isCompact hX hl hT
  have hLm : AEStronglyMeasurable (liftDensity X π ψ) (lam.restrict T) :=
    ((hX.continuousOn_liftDensity hψ.contDiff).mono hTX).aestronglyMeasurable hTm
  have key : Tendsto (fun k ↦ ∫ y in T, max ((polyDim X k : ℝ)⁻¹ * bergmanOn ψ k (e k) y *
      dens π y - (d : ℝ)⁻¹ * liftDensity X π ψ y) 0 ∂lam) atTop
      (𝓝 (∫ _ in T, (0 : ℝ) ∂lam)) := ?_
  · simpa using key
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C * (n.factorial / d + 1))
    (.of_forall fun k ↦ ?_) ?_ (integrableOn_const hTfin.ne) ?_
  · exact ((((continuous_bergmanOn hψc k (e k)).const_mul _).mul
      (continuous_dens π)).aestronglyMeasurable.sub (hLm.const_mul _)).sup
        aestronglyMeasurable_const
  · filter_upwards [(tendsto_pow_div_polyDim hX).eventually_le_const (lt_add_one _),
      eventually_ge_atTop 1, eventually_polyDim_pos hX] with k h1 hk hN
    filter_upwards [ae_restrict_mem hTm] with y hy
    have hL : 0 ≤ (d : ℝ)⁻¹ * liftDensity X π ψ y :=
      mul_nonneg (by positivity) (hX.liftDensity_nonneg hψ (hTX hy))
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ((sub_le_self _ hL).trans ?_) (by positivity)
    calc (polyDim X k : ℝ)⁻¹ * bergmanOn ψ k (e k) y * dens π y
        ≤ (polyDim X k : ℝ)⁻¹ * bergmanOn ψ k (e k) y :=
          mul_le_of_le_one_right (mul_nonneg (inv_nonneg.2 hN.le) (bergmanOn_nonneg _ _ _ _))
            (dens_le_one π y)
      _ ≤ (polyDim X k : ℝ)⁻¹ * (C * (k : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (hC k hk _ (had k) _ (he k) y hy) (inv_nonneg.2 hN.le)
      _ = C * ((k : ℝ) ^ n / polyDim X k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hC0
  · filter_upwards [ae_restrict_mem hTm] with y hy
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [eventually_bergmanOn_le hX hl hψ (hTX hy) μ (half_pos hε)] with k hk
    have := hk _ (had k) _ (he k)
    rw [Real.dist_0_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_lt (by linarith) hε

/-- A function that is bounded and measurable for both parts of the auxiliary measure, multiplied by
a continuous integrable function. -/
private lemma integrable_mul_refMeasure (hl : IsLift X π D d lam) (hμ : IsNondegenerateOn X K μ)
    {f g : Cn m → ℝ} {B : ℝ} (hm : AEStronglyMeasurable f lam) (hm' : AEStronglyMeasurable f μ)
    (h0 : ∀ y ∈ goodPart X π D ∪ K, 0 ≤ f y) (hB : ∀ y ∈ goodPart X π D ∪ K, f y ≤ B) {c : ℝ}
    (hg : Integrable g (refMeasure π lam μ c)) :
    Integrable (fun y ↦ f y * g y) (refMeasure π lam μ c) :=
  hg.bdd_mul (aestronglyMeasurable_refMeasure hm hm' c) (c := B) <|
    (ae_mem_refMeasure hl hμ c).mono fun y hy ↦ by
      rw [Real.norm_of_nonneg (h0 y hy)]
      exact hB y hy

/-! ## The Bergman measures -/

/-- On a compact part `T` of the good part, the integral of `f` for the lift with the density of the
Bergman function is at most the one for the Monge–Ampère measure, up to the integral on `T` of the
positive part of the difference of the densities. -/
private lemma integral_lift_mul_bergmanOn_le (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {ψ : Cn m → ℝ} (hψ : IsSmoothPsh ψ) {L : ℝ} (hg : HasLogGrowth L ψ) {f : Cn m → ℝ} {B c : ℝ}
    (h0 : ∀ y ∈ goodPart X π D ∪ K, 0 ≤ f y) (hB : ∀ y ∈ goodPart X π D ∪ K, f y ≤ B)
    {T : Set (Cn m)} (hTm : MeasurableSet T) (hTX : T ⊆ goodPart X π D) {k : ℕ}
    {e : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (hfL : Integrable (fun y ↦ f y * liftDensity X π ψ y) lam)
    (hb : Integrable (bergmanOn ψ k e) (refMeasure π lam μ c))
    (hfb : Integrable (fun y ↦ f y * bergmanOn ψ k e y) (refMeasure π lam μ c)) :
    (polyDim X k : ℝ)⁻¹ * ∫ y in T, f y * bergmanOn ψ k e y * dens π y ∂lam ≤
      (d : ℝ)⁻¹ * ∫ y, f y * liftDensity X π ψ y ∂lam +
        B * ∫ y in T, max ((polyDim X k : ℝ)⁻¹ * bergmanOn ψ k e y * dens π y -
          (d : ℝ)⁻¹ * liftDensity X π ψ y) 0 ∂lam := by
  have hL := (hX.integral_liftDensity_le hl hψ (le_max_right L 0) (hg.mono (le_max_left L 0))).1
  have hae : ∀ᵐ y ∂lam, y ∈ goodPart X π D := mem_ae_iff.2 hl.compl_eq_zero
  have hp : Integrable (fun y ↦ max ((polyDim X k : ℝ)⁻¹ * bergmanOn ψ k e y * dens π y -
      (d : ℝ)⁻¹ * liftDensity X π ψ y) 0) lam := by
    have h3 := (integrable_mul_dens hb).const_mul (polyDim X k : ℝ)⁻¹
    simp only [← mul_assoc] at h3
    exact (h3.sub (hL.const_mul _)).pos_part
  have h3 : ∫ y in T, f y * liftDensity X π ψ y ∂lam ≤ ∫ y, f y * liftDensity X π ψ y ∂lam :=
    setIntegral_le_integral hfL (hae.mono fun y hy ↦
      mul_nonneg (h0 y (Or.inl hy)) (hX.liftDensity_nonneg hψ hy))
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left h3
    (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)) _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hfL.integrableOn.const_mul _) (hp.integrableOn.const_mul B)]
  refine setIntegral_mono_on ((integrable_mul_dens hfb).integrableOn.const_mul _)
    ((hfL.integrableOn.const_mul _).add (hp.integrableOn.const_mul B)) hTm fun y hy ↦ ?_
  have h4 := le_max_left ((polyDim X k : ℝ)⁻¹ * bergmanOn ψ k e y * dens π y -
    (d : ℝ)⁻¹ * liftDensity X π ψ y) 0
  have h5 := le_max_right ((polyDim X k : ℝ)⁻¹ * bergmanOn ψ k e y * dens π y -
    (d : ℝ)⁻¹ * liftDensity X π ψ y) 0
  have h6 := mul_le_mul_of_nonneg_left h4 (h0 y (Or.inl (hTX hy)))
  have h7 := mul_le_mul_of_nonneg_right (hB y (Or.inl (hTX hy))) h5
  linarith

/-- The bound for `∫ f dβ_k` for one `k`: the good part is cut in the compact set `T`, where the two
parts of the auxiliary measure are estimated, and its complement. -/
private lemma integral_mul_bergmanOn_le (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) {ψ : Cn m → ℝ} (hψ : IsSmoothPsh ψ) {L : ℝ}
    (hg : HasLogGrowth L ψ) {f : Cn m → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hm : AEStronglyMeasurable f lam) (hm' : AEStronglyMeasurable f μ)
    (h0 : ∀ y ∈ goodPart X π D ∪ K, 0 ≤ f y) (hB : ∀ y ∈ goodPart X π D ∪ K, f y ≤ B)
    {T : Set (Cn m)} (hT : IsCompact T) (hTX : T ⊆ goodPart X π D) {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (had : IsAdmissibleOn X (refMeasure π lam μ c) ψ k)
    {e : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : IsONBOn X (refMeasure π lam μ c) ψ k e) {M t : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ T, bergmanOn ψ k e y ≤ M)
    (ht : (polyDim X k : ℝ)⁻¹ * ∫ y in Tᶜ, bergmanOn ψ k e y ∂refMeasure π lam μ c ≤ t) :
    (polyDim X k : ℝ)⁻¹ * ∫ y, f y * bergmanOn ψ k e y ∂refMeasure π lam μ c ≤
      (d : ℝ)⁻¹ * ∫ y, f y * liftDensity X π ψ y ∂lam +
        B * ∫ y in T, max ((polyDim X k : ℝ)⁻¹ * bergmanOn ψ k e y * dens π y -
          (d : ℝ)⁻¹ * liftDensity X π ψ y) 0 ∂lam +
        (polyDim X k : ℝ)⁻¹ * (c * (B * M * μ.real univ)) + B * t := by
  have := hμ.isFiniteMeasure
  have hTm := hT.measurableSet
  have hN : (0 : ℝ) ≤ (polyDim X k : ℝ)⁻¹ := by positivity
  have hb := (he.integral_bergmanOn had).1
  have hfb := integrable_mul_refMeasure hl hμ hm hm' h0 hB hb
  have hfL := hX.integrable_mul_liftDensity hl hψ hg hm (B := B) fun y hy ↦
    (abs_of_nonneg (h0 y (Or.inl hy))).trans_le (hB y (Or.inl hy))
  -- the complement of `T`
  have h1 : ∫ y in Tᶜ, f y * bergmanOn ψ k e y ∂refMeasure π lam μ c ≤
      B * ∫ y in Tᶜ, bergmanOn ψ k e y ∂refMeasure π lam μ c := by
    rw [← integral_const_mul]
    refine integral_mono_ae hfb.integrableOn (hb.integrableOn.const_mul B) ?_
    filter_upwards [ae_restrict_of_ae (ae_mem_refMeasure hl hμ c)] with y hy
    exact mul_le_mul_of_nonneg_right (hB y hy) (bergmanOn_nonneg _ _ _ _)
  -- the part of the lift
  have h2 := integral_lift_mul_bergmanOn_le hX hl hψ hg h0 hB hTm hTX hfL hb hfb
  -- the part of `μ`
  have h3 : ∫ y in T, f y * bergmanOn ψ k e y ∂μ ≤ B * M * μ.real univ := by
    refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const_ae
      (C := B * M) (measure_lt_top μ T) ?_).trans
        (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ T)) (mul_nonneg hB0 hM0)))
    filter_upwards [ae_restrict_mem hTm] with y hy
    have hy' : y ∈ goodPart X π D ∪ K := Or.inl (hTX hy)
    rw [Real.norm_of_nonneg (mul_nonneg (h0 y hy') (bergmanOn_nonneg _ _ _ _))]
    exact mul_le_mul (hB y hy') (hM y hy) (bergmanOn_nonneg _ _ _ _) hB0
  rw [← integral_add_compl hTm hfb, setIntegral_refMeasure hTm hc hfb, mul_add, mul_add]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hc) hN
  have h5 := (mul_le_mul_of_nonneg_left h1 hN).trans_eq (mul_left_comm _ _ _)
  have h6 := mul_le_mul_of_nonneg_left ht hB0
  linarith

/-- The hypotheses on the growth of the weight, with one constant. -/
private lemma exists_growth_const {ψ : Cn m → ℝ} (hlow : ∃ C : ℝ, ∀ y, logWeight y - C ≤ ψ y)
    {L : ℝ} (hg : HasLogGrowth L ψ) :
    ∃ C₁ : ℝ, (∀ y, logWeight y - C₁ ≤ ψ y) ∧ ∀ y, ψ y ≤ C₁ * logWeight y + C₁ := by
  obtain ⟨C, hC⟩ := hlow
  obtain ⟨C', hC'⟩ := hg
  refine ⟨max C (max C' L), fun y ↦ (sub_le_sub_left (le_max_left _ _) _).trans (hC y),
    fun y ↦ (hC' y).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (logWeight_nonneg y)) ?_)⟩
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)

/-- The part of `μ` in the Bergman measures is small on the compact sets of the good part. -/
private lemma tendsto_mul_pow_div_polyDim (hX : IsCover X π D d) {ε : ℝ} (hε : 0 < ε) {c : ℕ → ℝ}
    (hc : ∀ k, 0 < c k) (hc' : ∀ k, c k ≤ Real.exp (-(ε * k))) (a b : ℝ) :
    Tendsto (fun k : ℕ ↦ (polyDim X k : ℝ)⁻¹ * (c k * (a * (k : ℝ) ^ n * b))) atTop (𝓝 0) := by
  have h1 : Tendsto c atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hc k).le) hc' (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact tendsto_natCast_atTop_atTop.const_mul_atTop hε
  have h2 := ((h1.mul (tendsto_pow_div_polyDim hX)).mul_const (a * b))
  rw [zero_mul, zero_mul] at h2
  refine h2.congr fun k ↦ ?_
  ring

/-- **Upper bound for the Bergman measures** (6.3(b)). -/
theorem IsCover.eventually_integral_bergmanOn_le (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) {ψ : Cn m → ℝ} (hψ : IsSmoothPsh ψ)
    (hlow : ∃ C : ℝ, ∀ y, logWeight y - C ≤ ψ y) {L : ℝ} (hg : HasLogGrowth L ψ) {ε : ℝ}
    (hε : 0 < ε) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hc' : ∀ k, c k ≤ Real.exp (-(ε * k)))
    {f : Cn m → ℝ} {B : ℝ} (hm : AEStronglyMeasurable f lam) (hm' : AEStronglyMeasurable f μ)
    (h0 : ∀ y ∈ goodPart X π D ∪ K, 0 ≤ f y) (hB : ∀ y ∈ goodPart X π D ∪ K, f y ≤ B) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ e, IsONBOn X (refMeasure π lam μ (c k)) ψ k e →
      (polyDim X k : ℝ)⁻¹ * ∫ y, f y * bergmanOn ψ k e y ∂refMeasure π lam μ (c k) ≤
        (d : ℝ)⁻¹ * ∫ y, f y * liftDensity X π ψ y ∂lam + δ := by
  have hψc := hψ.contDiff.continuous
  obtain ⟨y₀, hy₀⟩ := hX.goodPart_nonempty
  have hB0 : 0 ≤ B := (h0 y₀ (Or.inl hy₀)).trans (hB y₀ (Or.inl hy₀))
  obtain ⟨C₁, hC₁, hC₁'⟩ := exists_growth_const hlow hg
  have had (k : ℕ) : IsAdmissibleOn X (refMeasure π lam μ (c k)) ψ k :=
    hX.isAdmissibleOn_refMeasure hl hμ hψc.aestronglyMeasurable hψc.aestronglyMeasurable
      (fun y _ ↦ hC₁ y) (hc k) k
  choose e₀ he₀ using fun k ↦ (had k).exists_isONBOn
  -- the level `A` of the exhaustion
  obtain ⟨C', -, hC'⟩ := hX.exists_tightness_refMeasure hl hμ C₁
  obtain ⟨A, hA, hA1⟩ : ∃ A : ℝ, B * (C' / √A) < δ / 3 ∧ 1 ≤ A := by
    have h1 : Tendsto (fun A : ℝ ↦ B * (C' / √A)) atTop (𝓝 (B * 0)) :=
      (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).const_mul B
    rw [mul_zero] at h1
    exact ((h1.eventually_lt_const (by linarith)).and (eventually_ge_atTop 1)).exists
  obtain ⟨k₀, hk₀⟩ := hC' A hA1
  set T := {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A}
  have hT : IsCompact T := hX.isCompact_exhaustion_le A
  have hTX : T ⊆ goodPart X π D := fun y hy ↦ hy.1
  obtain ⟨M, hM0, hM⟩ := exists_bergmanOn_le hX hl hψ hT hTX μ
  have hlim := (tendsto_setIntegral_posPart hX hl hψ hT hTX had he₀).const_mul B
  rw [mul_zero] at hlim
  have hlim' := tendsto_mul_pow_div_polyDim hX hε hc hc' (B * M) (μ.real univ)
  filter_upwards [hlim.eventually_lt_const (show 0 < δ / 3 by linarith),
    hlim'.eventually_lt_const (show 0 < δ / 3 by linarith), eventually_ge_atTop k₀,
    eventually_ge_atTop 1] with k h1 h2 hk hk1 e he
  have hc1 : c k ≤ 1 := (hc' k).trans (Real.exp_le_one_iff.2 (by
    have : 0 ≤ ε * k := by positivity
    linarith))
  have h3 : ∫ y, f y * bergmanOn ψ k e y ∂refMeasure π lam μ (c k) =
      ∫ y, f y * bergmanOn ψ k (e₀ k) y ∂refMeasure π lam μ (c k) := by
    refine integral_congr_ae ((ae_mem_refMeasure hl hμ (c k)).mono fun y hy ↦ ?_)
    simp only [bergmanOn_eq (had k) he (he₀ k) (goodPart_union_subset hμ hy)]
  have h4 := integral_mul_bergmanOn_le hX hl hμ hψ hg hB0 hm hm' h0 hB hT hTX (hc k).le (had k)
    (he₀ k) (by positivity) (hM k hk1 (c k) (had k) _ (he₀ k))
    (hk₀ k hk (c k) (hc k) hc1 ψ hψ hC₁ (fun y _ ↦ hC₁' y) _ (he₀ k))
  rw [← mul_assoc B M] at h4
  rw [h3]
  linarith

/-- **Lower bound for the Bergman measures** (6.3(c)). -/
theorem IsCover.eventually_le_integral_bergmanOn (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) {ψ : Cn m → ℝ} (hψ : IsSmoothPsh ψ)
    (hlow : ∃ C : ℝ, ∀ y, logWeight y - C ≤ ψ y) {L : ℝ} (hL : 0 ≤ L) (hg : HasLogGrowth L ψ)
    {ε : ℝ} (hε : 0 < ε) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc' : ∀ k, c k ≤ Real.exp (-(ε * k))) {f : Cn m → ℝ} {B : ℝ}
    (hm : AEStronglyMeasurable f lam) (hm' : AEStronglyMeasurable f μ)
    (h0 : ∀ y ∈ goodPart X π D ∪ K, 0 ≤ f y) (hB : ∀ y ∈ goodPart X π D ∪ K, f y ≤ B) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ e, IsONBOn X (refMeasure π lam μ (c k)) ψ k e →
      (d : ℝ)⁻¹ * ∫ y, f y * liftDensity X π ψ y ∂lam - B * (L ^ n - 1) - δ ≤
        (polyDim X k : ℝ)⁻¹ * ∫ y, f y * bergmanOn ψ k e y ∂refMeasure π lam μ (c k) := by
  have hψc := hψ.contDiff.continuous
  have hd : (0 : ℝ) < d := by exact_mod_cast hX.one_le
  obtain ⟨y₀, hy₀⟩ := hX.goodPart_nonempty
  have hB0 : 0 ≤ B := (h0 y₀ (Or.inl hy₀)).trans (hB y₀ (Or.inl hy₀))
  obtain ⟨C, hC⟩ := hlow
  obtain ⟨hLi, hLle⟩ := hX.integral_liftDensity_le hl hψ hL hg
  -- the upper bound for `B - f`
  filter_upwards [hX.eventually_integral_bergmanOn_le hl hμ hψ ⟨C, hC⟩ hg hε hc hc'
    (f := fun y ↦ B - f y) (B := B) (aestronglyMeasurable_const.sub hm)
    (aestronglyMeasurable_const.sub hm') (fun y hy ↦ sub_nonneg.2 (hB y hy))
    (fun y hy ↦ sub_le_self _ (h0 y hy)) hδ, eventually_polyDim_pos hX] with k h1 hN e he
  have had := hX.isAdmissibleOn_refMeasure hl hμ hψc.aestronglyMeasurable
    hψc.aestronglyMeasurable (fun y _ ↦ hC y) (hc k) k
  obtain ⟨hb, hb'⟩ := he.integral_bergmanOn had
  have hfb := integrable_mul_refMeasure hl hμ hm hm' h0 hB hb
  have hfL := hX.integrable_mul_liftDensity hl hψ hg hm (B := B) fun y hy ↦
    (abs_of_nonneg (h0 y (Or.inl hy))).trans_le (hB y (Or.inl hy))
  have h2 := h1 e he
  simp only [sub_mul] at h2
  rw [integral_sub (hb.const_mul B) hfb, integral_sub (hLi.const_mul B) hfL, integral_const_mul,
    integral_const_mul, hb', mul_sub, mul_sub, mul_left_comm, inv_mul_cancel₀ hN.ne',
    mul_one] at h2
  have h3 : (d : ℝ)⁻¹ * (B * ∫ y, liftDensity X π ψ y ∂lam) ≤ B * L ^ n := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    rwa [inv_mul_le_iff₀ hd]
  linarith

/-- The mass of the Monge–Ampère measures at the ends of the good part is uniformly small. -/
theorem IsCover.exists_le_setIntegral_liftDensity (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) (C₁ : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ A : ℝ, 1 ≤ A → ∀ ψ : Cn m → ℝ, IsSmoothPsh ψ →
      (∀ y, logWeight y - C₁ ≤ ψ y) → HasLogGrowth 1 ψ →
      (∀ y ∈ goodPart X π D, ψ y ≤ logWeight y + C₁) →
        d * (1 - C' / √A) ≤
          ∫ y in {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A}, liftDensity X π ψ y ∂lam := by
  have hd : (0 : ℝ) < d := by exact_mod_cast hX.one_le
  obtain ⟨C', h0, hC'⟩ := hX.exists_tightness_refMeasure hl hμ (max C₁ 1)
  refine ⟨C', h0, fun A hA ψ hψ hlow hg hup ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hC' A hA
  have hψc := hψ.contDiff.continuous
  set T := {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A}
  have hTm : MeasurableSet T := (hX.isCompact_exhaustion_le A).measurableSet
  have hind : StronglyMeasurable (T.indicator fun _ ↦ (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hTm
  have hmul (g : Cn m → ℝ) : (fun y ↦ T.indicator (fun _ ↦ (1 : ℝ)) y * g y) = T.indicator g := by
    funext y
    by_cases hy : y ∈ T <;> simp [hy]
  suffices h : ∀ δ > (0 : ℝ), 1 - C' / √A ≤ (d : ℝ)⁻¹ * ∫ y in T, liftDensity X π ψ y ∂lam + δ by
    rw [← le_inv_mul_iff₀ hd]
    exact le_of_forall_pos_le_add h
  intro δ hδ
  have h1 := hX.eventually_integral_bergmanOn_le hl hμ hψ ⟨C₁, hlow⟩ hg one_pos
    (c := fun k ↦ Real.exp (-(1 * k))) (fun k ↦ Real.exp_pos _) (fun k ↦ le_rfl)
    (f := T.indicator fun _ ↦ 1) (B := 1) hind.aestronglyMeasurable hind.aestronglyMeasurable
    (fun y _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y)
    (fun y _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) y) hδ
  obtain ⟨k, h2, hk, hN⟩ :=
    (h1.and ((eventually_ge_atTop k₀).and (eventually_polyDim_pos hX))).exists
  have had := hX.isAdmissibleOn_refMeasure hl hμ hψc.aestronglyMeasurable
    hψc.aestronglyMeasurable (fun y _ ↦ hlow y) (Real.exp_pos (-(1 * k))) k
  obtain ⟨e, he⟩ := had.exists_isONBOn
  obtain ⟨hb, hb'⟩ := he.integral_bergmanOn had
  have h3 := h2 e he
  rw [hmul, hmul, integral_indicator hTm, integral_indicator hTm] at h3
  have h4 := hk₀ k hk _ (Real.exp_pos (-(1 * k))) (Real.exp_le_one_iff.2 (by simp)) ψ hψ
    (fun y ↦ (sub_le_sub_left (le_max_left _ _) _).trans (hlow y)) (fun y hy ↦
      (hup y hy).trans (add_le_add (le_mul_of_one_le_left (logWeight_nonneg y) (le_max_right _ _))
        (le_max_left _ _))) e he
  rw [← integral_add_compl hTm hb] at hb'
  have h5 := congrArg (fun t ↦ (polyDim X k : ℝ)⁻¹ * t) hb'
  simp only [mul_add, inv_mul_cancel₀ hN.ne'] at h5
  linarith


end Pluripotential
