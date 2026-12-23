/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Geometry.Volume
public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Polydiscs, cubes and holomorphic functions on them

Auxiliary facts for the module M08: retractions, slices, identity theorem at the real points,
sub-mean-value inequality and Cauchy estimate on polydiscs. See `blueprint/M08_Tube.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The closed polydisc is compact. -/
theorem isCompact_polydisc (n : ℕ) (r : ℝ) : IsCompact (polydisc n r) := by
  have h : polydisc n r = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) r) := by
    ext z
    simp [polydisc]
  rw [h]
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)

/-- The closed cube is a product of intervals. -/
theorem cube_eq_preimage_pi (n : ℕ) (r : ℝ) :
    cube n r = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n ↦ Icc (-r) r) := by
  ext u
  simp [cube, abs_le, Pi.le_def, forall_and]

/-- The closed cube is compact. -/
theorem isCompact_cube (n : ℕ) (r : ℝ) : IsCompact (cube n r) := by
  rw [cube_eq_preimage_pi]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The closed cube is measurable. -/
theorem measurableSet_cube (n : ℕ) (r : ℝ) : MeasurableSet (cube n r) :=
  (isCompact_cube n r).measurableSet

/-- The inclusion of `ℝᵐ` in `ℂᵐ` is continuous. -/
theorem continuous_toCn : Continuous (toCn (m := m)) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)

/-- The retraction of `ℂ` onto the closed unit disc. -/
def clampC (w : ℂ) : ℂ := (max 1 ‖w‖)⁻¹ • w

/-- The retraction onto the closed unit disc is continuous. -/
theorem continuous_clampC : Continuous clampC :=
  ((continuous_const.max continuous_norm).inv₀ fun w ↦
    (zero_lt_one.trans_le (le_max_left 1 ‖w‖)).ne').smul continuous_id

/-- The retraction takes its values in the closed unit disc. -/
theorem norm_clampC_le (w : ℂ) : ‖clampC w‖ ≤ 1 := by
  have h : (0 : ℝ) < max 1 ‖w‖ := zero_lt_one.trans_le (le_max_left _ _)
  rw [clampC, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact le_max_right _ _

/-- The retraction fixes the closed unit disc. -/
theorem clampC_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ 1) : clampC w = w := by
  simp [clampC, max_eq_left hw]

/-- The coordinatewise retraction of `ℂⁿ` onto the closed unit polydisc. -/
def clampCn (z : Cn n) : Cn n := WithLp.toLp 2 fun i ↦ clampC (z i)

/-- The retraction onto the polydisc is continuous. -/
theorem continuous_clampCn : Continuous (clampCn (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    continuous_clampC.comp (PiLp.continuous_apply 2 _ i)

/-- The retraction takes its values in the unit polydisc. -/
theorem clampCn_mem (z : Cn n) : clampCn z ∈ polydisc n 1 :=
  fun i ↦ norm_clampC_le (z i)

/-- The retraction fixes the unit polydisc. -/
theorem clampCn_of_mem {z : Cn n} (hz : z ∈ polydisc n 1) : clampCn z = z := by
  ext i
  exact clampC_of_norm_le (hz i)

/-- The point obtained from `z` by replacing its `i`-th coordinate by `t`. -/
def slice (z : Cn n) (i : Fin n) (t : ℂ) : Cn n := WithLp.toLp 2 (Function.update z i t)

/-- The coordinates of a slice. -/
theorem slice_apply (z : Cn n) (i l : Fin n) (t : ℂ) :
    slice z i t l = Function.update (fun l ↦ z l) i t l := rfl

/-- The slice through `z` passes by `z`. -/
theorem slice_self (z : Cn n) (i : Fin n) : slice z i (z i) = z := by
  ext l
  simp [slice]

/-- A slice of a polydisc stays in the polydisc. -/
theorem slice_mem_polydisc {z : Cn n} {i : Fin n} {t : ℂ} {r : ℝ}
    (hz : ∀ l ≠ i, ‖z l‖ ≤ r) (ht : ‖t‖ ≤ r) : slice z i t ∈ polydisc n r := by
  intro l
  rcases eq_or_ne l i with rfl | hl
  · simpa [slice] using ht
  · simpa [slice, hl] using hz l hl

/-- The slice is holomorphic. -/
theorem analyticAt_coordSlice (z : Cn n) (i : Fin n) (t : ℂ) : AnalyticAt ℂ (slice z i) t := by
  have h : slice z i = fun s ↦ z + (s - z i) • EuclideanSpace.single i (1 : ℂ) := by
    funext s
    ext l
    rcases eq_or_ne l i with rfl | hl <;> simp [slice, *]
  rw [h]
  exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)

/-- The slice depends continuously on the point and the parameter. -/
theorem continuous_slice (i : Fin n) :
    Continuous fun x : Cn n × ℂ ↦ slice x.1 i x.2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    ((PiLp.continuous_ofLp 2 _).comp continuous_fst).update i continuous_snd

/-- A real polynomial takes real values at real points. -/
theorem cEval_toCn (p : MvPolynomial (Fin m) ℝ) (x : Rn m) :
    cEval p (toCn x) = (MvPolynomial.eval (fun i ↦ x i) p : ℂ) := by
  have h := MvPolynomial.aeval_algebraMap_apply ℂ (fun i ↦ x i) p
  rw [MvPolynomial.aeval_eq_eval] at h
  exact h

/-- The value of a real polynomial is holomorphic where its argument is. -/
theorem analyticAt_cEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : E → Cn m}
    {z : E} (hG : AnalyticAt ℂ G z) (p : MvPolynomial (Fin m) ℝ) :
    AnalyticAt ℂ (fun w ↦ cEval p (G w)) z := by
  have h : ∀ i, AnalyticAt ℂ (fun w ↦ G w i) z := fun i ↦
    ((PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin m ↦ ℂ) i).analyticAt _).comp hG
  induction p using MvPolynomial.induction_on with
  | C c => simpa [cEval] using analyticAt_const
  | add p q hp hq =>
    simp only [cEval, map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [cEval, map_mul, MvPolynomial.aeval_X]
    exact hp.mul (h i)

/-- A holomorphic function on a neighbourhood of a polydisc that vanishes at the real points
vanishes on the polydisc. -/
theorem eqOn_zero_polydisc_of_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {R : Cn n → E} {r : ℝ} (hr : 0 < r)
    (hRa : AnalyticOnNhd ℂ R (polydisc n r)) (hreal : ∀ u ∈ cube n r, R (toCn u) = 0) :
    ∀ w ∈ polydisc n r, R w = 0 := by
  have hconv : Convex ℝ (polydisc n r) := by
    have h1 : polydisc n r = ⋂ i, (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin n ↦ ℂ) i) ⁻¹'
        closedBall 0 r := by
      ext w
      simp [polydisc]
    rw [h1]
    exact convex_iInter fun i ↦ (convex_closedBall (0 : ℂ) r).linear_preimage
      ((PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin n ↦ ℂ) i).restrictScalars ℝ).toLinearMap
  have h0 : (0 : Cn n) ∈ polydisc n r := fun i ↦ by simpa using hr.le
  have hev : R =ᶠ[𝓝 0] 0 := by
    set e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm with he
    have he0 : e (fun i ↦ (((0 : Fin n → ℝ) i : ℝ) : ℂ)) = 0 := by
      ext i
      simp [he]
    have h1 : AnalyticAt ℂ (R ∘ e) (fun i ↦ (((0 : Fin n → ℝ) i : ℝ) : ℂ)) :=
      (hRa 0 h0).comp_of_eq (e.toContinuousLinearMap.analyticAt _) he0
    have h2 := h1.eventually_eq_zero_of_eventually_real (by
      have h3 : ∀ᶠ x : Fin n → ℝ in 𝓝 0, ∀ i, |x i| ≤ r := by
        refine eventually_all.2 fun i ↦ ?_
        have : Tendsto (fun x : Fin n → ℝ ↦ |x i|) (𝓝 0) (𝓝 0) := by
          simpa using ((continuous_apply i).abs.tendsto (0 : Fin n → ℝ))
        exact this.eventually_le_const hr
      refine h3.mono fun x hx ↦ ?_
      have h4 : e (fun i ↦ (x i : ℂ)) = toCn (WithLp.toLp 2 x) := by
        ext i
        simp [he, toCn]
      simp only [Function.comp_apply, h4]
      exact hreal _ hx)
    have h5 : Tendsto e.symm (𝓝 0) (𝓝 (fun i ↦ (((0 : Fin n → ℝ) i : ℝ) : ℂ))) := by
      have h6 : e.symm 0 = fun i ↦ (((0 : Fin n → ℝ) i : ℝ) : ℂ) := by
        rw [← he0, e.symm_apply_apply]
      rw [← h6]
      exact e.symm.continuous.tendsto _
    filter_upwards [h5.eventually h2] with w hw
    simpa using hw
  exact fun w hw ↦ hRa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconv.isPreconnected
    h0 hev hw

/-- The open polydisc of `ℂⁿ` with centre `c` and radius `δ`. -/
def openPolydisc (c : Cn n) (δ : ℝ) : Set (Cn n) := {w | ∀ j, ‖w j - c j‖ < δ}

/-- The open polydisc is open. -/
theorem isOpen_openPolydisc (c : Cn n) (δ : ℝ) : IsOpen (openPolydisc c δ) := by
  simp only [openPolydisc, ofPred_forall]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℂ) j).sub continuous_const).norm
      continuous_const

/-- The Lebesgue integral on `ℂⁿ` as an integral with respect to the product measure. -/
theorem setLIntegral_eq_pi (s : Set (Fin n → ℂ)) (H : Cn n → ℝ≥0∞) :
    ∫⁻ w in WithLp.ofLp ⁻¹' s, H w = ∫⁻ x in s, H (WithLp.toLp 2 x) := by
  have h := PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin n ↦ ℂ)
  rw [← h.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun x ↦ H (WithLp.toLp 2 x)) s]
  rfl

/-- **Sub-mean-value inequality on polydiscs** for `‖F‖ ^ q`. -/
theorem norm_rpow_le_lintegral_openPolydisc {F : Cn n → ℂ} {c : Cn n} {δ q : ℝ} (hδ : 0 < δ)
    (hq : 0 ≤ q) (hF : AnalyticOnNhd ℂ F {w | ∀ j, ‖w j - c j‖ ≤ δ}) :
    ENNReal.ofReal ((Real.pi * δ ^ 2) ^ n * ‖F c‖ ^ q) ≤
      ∫⁻ w in openPolydisc c δ, ENNReal.ofReal (‖F w‖ ^ q) := by
  set V : ℝ := Real.pi * δ ^ 2 with hV
  have hV0 : 0 < V := by positivity
  -- the retraction onto the closed polydisc
  set cl : (Fin n → ℂ) → Cn n := fun x ↦
    WithLp.toLp 2 fun j ↦ c j + δ • clampC (δ⁻¹ • (x j - c j)) with hcl
  have hclc : Continuous cl :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦
      continuous_const.add ((continuous_clampC.comp
        (((continuous_apply j).sub continuous_const).const_smul δ⁻¹)).const_smul δ)
  have hclm : ∀ x, cl x ∈ {w : Cn n | ∀ j, ‖w j - c j‖ ≤ δ} := fun x j ↦ by
    simp only [hcl, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_le_of_le_one_right hδ.le (norm_clampC_le _)
  have hclid : ∀ x : Fin n → ℂ, (∀ j, ‖x j - c j‖ ≤ δ) → cl x = WithLp.toLp 2 x := by
    intro x hx
    ext j
    have h1 : ‖δ⁻¹ • (x j - c j)‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_one₀ hδ]
      exact hx j
    simp only [hcl, clampC_of_norm_le h1, smul_inv_smul₀ hδ.ne', add_sub_cancel]
  set H : (Fin n → ℂ) → ℝ := fun x ↦ ‖F (cl x)‖ ^ q with hH
  have hHc : Continuous H :=
    (hF.continuousOn.comp_continuous hclc hclm).norm.rpow_const fun _ ↦ Or.inr hq
  set G : (Fin n → ℂ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (H x) with hG
  have hGm : Measurable G := hHc.measurable.ennreal_ofReal
  set μ : Fin n → Measure ℂ := fun j ↦ volume.restrict (ball (c j) δ) with hμ
  have : ∀ j, IsFiniteMeasure (μ j) := fun j ↦
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  -- one variable
  have hone : ∀ (i : Fin n) (x : Fin n → ℂ), x i = c i →
      G x ≤ (ENNReal.ofReal V)⁻¹ * ∫⁻ z, G (Function.update x i z) ∂μ i := by
    intro i x hx
    set x' : Fin n → ℂ := fun j ↦ cl x j with hx'
    have hx'i : ∀ j, ‖x' j - c j‖ ≤ δ := hclm x
    have hupd : ∀ z ∈ closedBall (c i) δ,
        cl (Function.update x i z) = slice (WithLp.toLp 2 x') i z := by
      intro z hz
      ext j
      rcases eq_or_ne j i with rfl | hj
      · have h1 : ‖δ⁻¹ • (z - c j)‖ ≤ 1 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_one₀ hδ,
            ← dist_eq_norm]
          exact hz
        simp only [hcl, slice_apply, Function.update_self, clampC_of_norm_le h1,
          smul_inv_smul₀ hδ.ne', add_sub_cancel]
      · simp only [hx', hcl, slice_apply, Function.update_of_ne hj]
    set f : ℂ → ℂ := fun z ↦ F (slice (WithLp.toLp 2 x') i z) with hf
    have hfa : AnalyticOnNhd ℂ f (closedBall (c i) δ) := by
      intro z hz
      have hmem : slice (WithLp.toLp 2 x') i z ∈ {w : Cn n | ∀ j, ‖w j - c j‖ ≤ δ} := by
        intro j
        rcases eq_or_ne j i with rfl | hj
        · simpa [slice_apply, ← dist_eq_norm] using hz
        · simpa [slice_apply, hj] using hx'i j
      exact (hF _ hmem).comp (analyticAt_coordSlice _ i z)
    have hxc : cl x i = c i := by
      have h1 : clampC (δ⁻¹ • (x i - c i)) = 0 := by
        rw [hx, sub_self, smul_zero, clampC_of_norm_le (by simp)]
      change c i + δ • clampC (δ⁻¹ • (x i - c i)) = c i
      rw [h1, smul_zero, add_zero]
    have h2 := hfa.norm_rpow_le_setAverage_ball hδ hq
    have h3 : G x = ENNReal.ofReal (‖f (c i)‖ ^ q) := by
      have h4 : slice (WithLp.toLp 2 x') i (c i) = cl x := by
        rw [← hxc]
        exact slice_self (WithLp.toLp 2 x') i
      simp only [hG, hH, hf, h4]
    have h5 : ∫⁻ z, G (Function.update x i z) ∂μ i =
        ENNReal.ofReal (∫ z in ball (c i) δ, ‖f z‖ ^ q) := by
      have hint : IntegrableOn (fun z ↦ ‖f z‖ ^ q) (ball (c i) δ) :=
        ((hfa.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hq).integrableOn_compact
          (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
      refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
      simp only [hG, hH, hf, hupd z (ball_subset_closedBall hz)]
    have hvol : volume.real (ball (c i) δ) = V := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hδ.le, ENNReal.coe_toReal, NNReal.coe_real_pi, hV, mul_comm]
    rw [setAverage_eq, hvol, smul_eq_mul] at h2
    rw [h3, h5, ← ENNReal.ofReal_inv_of_pos hV0, ← ENNReal.ofReal_mul (inv_nonneg.2 hV0.le)]
    exact ENNReal.ofReal_le_ofReal h2
  have hiter : ∀ (s : Finset (Fin n)) (x : Fin n → ℂ), (∀ l ∈ s, x l = c l) →
      G x ≤ (ENNReal.ofReal V)⁻¹ ^ s.card * (∫⋯∫⁻_s, G ∂μ) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x _; simp
    | insert i s hi ih =>
      intro x hx
      refine (ih x fun l hl ↦ hx l (Finset.mem_insert_of_mem hl)).trans ?_
      rw [Finset.card_insert_of_notMem hi, pow_succ, mul_assoc,
        MeasureTheory.lmarginal_insert' _ hGm hi]
      gcongr
      have hle : (∫⋯∫⁻_s, G ∂μ) x ≤ (∫⋯∫⁻_s, (fun y ↦ (ENNReal.ofReal V)⁻¹ *
          ∫⁻ z, G (Function.update y i z) ∂μ i) ∂μ) x := by
        refine lintegral_mono fun y ↦ hone i _ ?_
        rw [Function.updateFinset_def]
        simp only [hi, dite_false]
        exact hx i (Finset.mem_insert_self _ _)
      refine hle.trans (le_of_eq ?_)
      exact lintegral_const_mul' _ _
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hV0).ne')
  have h1 := hiter Finset.univ (fun j ↦ c j) fun _ _ ↦ rfl
  rw [MeasureTheory.lmarginal_univ, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow,
    ← ENNReal.ofReal_pow hV0.le] at h1
  have h2 : ∫⁻ x, G x ∂Measure.pi μ = ∫⁻ w in openPolydisc c δ, ENNReal.ofReal (‖F w‖ ^ q) := by
    have h3 : openPolydisc c δ = WithLp.ofLp ⁻¹' (univ.pi fun j ↦ ball (c j) δ) := by
      ext w
      simp [openPolydisc, dist_eq_norm]
    rw [h3, setLIntegral_eq_pi, hμ, ← Measure.restrict_pi_pi, ← volume_pi]
    refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_ball)
      fun x hx ↦ ?_
    have h4 := hclid x fun j ↦ by
      rw [← dist_eq_norm]
      exact (mem_ball.1 (hx j (mem_univ j))).le
    simp only [hG, hH, h4]
  have h5 : G (fun j ↦ c j) = ENNReal.ofReal (‖F c‖ ^ q) := by
    have h6 := hclid (fun j ↦ c j) fun j ↦ by simp [hδ.le]
    simp only [hG, hH, h6]
  rw [h2, h5] at h1
  rw [ENNReal.ofReal_mul (pow_nonneg hV0.le n)]
  have h7 : ENNReal.ofReal (V ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hV0 n)).ne'
  refine (mul_le_mul_right h1 _).trans_eq ?_
  rw [← mul_assoc, ENNReal.mul_inv_cancel h7 ENNReal.ofReal_ne_top, one_mul]

/-- The pairs of a real centre and a point of the polydisc about it form an open set. -/
theorem isOpen_setOf_mem_openPolydisc (n : ℕ) (δ : ℝ) :
    IsOpen {x : Rn n × Cn n | x.2 ∈ openPolydisc (toCn x.1) δ} := by
  have h : {x : Rn n × Cn n | x.2 ∈ openPolydisc (toCn x.1) δ} =
      ⋂ j, {x : Rn n × Cn n | ‖x.2 j - toCn x.1 j‖ < δ} := by
    ext x
    simp [openPolydisc]
  rw [h]
  refine isOpen_iInter_of_finite fun j ↦ isOpen_lt (Continuous.norm ?_) continuous_const
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℂ) j).comp continuous_snd).sub
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℂ) j).comp (continuous_toCn.comp continuous_fst))

/-- The integral on a polydisc depends measurably on its real centre. -/
theorem measurable_lintegral_openPolydisc (δ : ℝ) {H : Cn n → ℝ≥0∞} (hH : Measurable H) :
    Measurable fun v : Rn n ↦ ∫⁻ w in openPolydisc (toCn v) δ, H w := by
  set Ω : Set (Rn n × Cn n) := {x | x.2 ∈ openPolydisc (toCn x.1) δ}
  have h1 : Measurable (Ω.indicator fun x : Rn n × Cn n ↦ H x.2) :=
    (hH.comp measurable_snd).indicator (isOpen_setOf_mem_openPolydisc n δ).measurableSet
  have h2 : (fun v : Rn n ↦ ∫⁻ w in openPolydisc (toCn v) δ, H w) =
      fun v ↦ ∫⁻ w, Ω.indicator (fun x : Rn n × Cn n ↦ H x.2) (v, w) := by
    funext v
    rw [← lintegral_indicator (isOpen_openPolydisc _ _).measurableSet]
    rfl
  rw [h2]
  exact h1.lintegral_prod_right'

/-- The weight `‖F‖ ^ q` on the polydisc of radius `R`, and `0` outside. -/
def polyWeight (R q : ℝ) (F : Cn n → ℂ) : Cn n → ℝ≥0∞ :=
  (polydisc n R).indicator fun w ↦ ENNReal.ofReal (‖F w‖ ^ q)

/-- The weight of a holomorphic function is measurable. -/
theorem measurable_polyWeight {R q : ℝ} (hq : 0 ≤ q) {F : Cn n → ℂ}
    (hF : AnalyticOnNhd ℂ F (polydisc n R)) : Measurable (polyWeight R q F) := by
  classical
  have h1 : polyWeight R q F =
      (polydisc n R).piecewise (fun w ↦ ENNReal.ofReal (‖F w‖ ^ q)) 0 :=
    piecewise_eq_indicator.symm
  rw [h1]
  exact (ENNReal.continuous_ofReal.comp_continuousOn
    (hF.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hq)).measurable_piecewise
    continuousOn_const (isCompact_polydisc n R).measurableSet

/-- The integrals of the weight on the polydiscs of a given radius are finite. -/
theorem lintegral_openPolydisc_polyWeight_ne_top {R q : ℝ} (hq : 0 ≤ q) {F : Cn n → ℂ}
    (hF : AnalyticOnNhd ℂ F (polydisc n R)) (c : Cn n) (δ : ℝ) :
    ∫⁻ w in openPolydisc c δ, polyWeight R q F w ≠ ⊤ := by
  obtain ⟨B, hB⟩ := (isCompact_polydisc n R).exists_bound_of_continuousOn
    (hF.continuousOn.norm.rpow_const (p := q) fun _ _ ↦ Or.inr hq)
  have h1 : ∀ w, polyWeight R q F w ≤ ENNReal.ofReal B := fun w ↦
    indicator_le (fun w hw ↦ ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB w hw))) w
  have h2 : volume (openPolydisc c δ) < ⊤ := by
    have h3 : openPolydisc c δ ⊆ (fun w ↦ -c + w) ⁻¹' polydisc n δ := fun w hw j ↦ by
      simpa [sub_eq_neg_add] using (hw j).le
    refine (measure_mono h3).trans_lt ?_
    rw [measure_preimage_add]
    exact (isCompact_polydisc n δ).measure_lt_top
  refine ((lintegral_mono h1).trans_lt ?_).ne
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2

/-- The values near the centre of a polydisc are bounded by the integral of `‖F‖ ^ q`, at the
scale `1 / k`. -/
theorem analyticAt_and_norm_rpow_le_of_near {F : Cn n → ℂ} {c w : Cn n} {R q k : ℝ} (hq : 0 ≤ q)
    (hF : AnalyticOnNhd ℂ F (polydisc n R)) (hk : 0 < k) (hkR : 1 / k ≤ R / 32)
    (hc : ∀ j, ‖c j‖ ≤ R / 16) (hw : ∀ j, ‖w j - c j‖ ≤ 2 * (1 / k)) :
    AnalyticAt ℂ F w ∧ ‖F w‖ ^ q ≤
      k ^ (2 * n) * (∫⁻ z in openPolydisc c (4 / k), polyWeight R q F z).toReal := by
  have hδ : 0 < 1 / k := by positivity
  have h4k : 4 / k = 4 * (1 / k) := by ring
  have hwj : ∀ z : Cn n, (∀ j, ‖z j - w j‖ ≤ 1 / k) →
      (∀ j, ‖z j - c j‖ < 4 / k) ∧ z ∈ polydisc n R := by
    intro z hz
    have h1 : ∀ j, ‖z j - c j‖ ≤ 3 * (1 / k) := fun j ↦ by
      linarith [norm_sub_le_norm_sub_add_norm_sub (z j) (w j) (c j), hz j, hw j]
    refine ⟨fun j ↦ (h1 j).trans_lt (by rw [h4k]; linarith), fun j ↦ ?_⟩
    linarith [norm_le_norm_add_norm_sub' (z j) (c j), h1 j, hc j]
  have hwR : w ∈ polydisc n R := (hwj w fun j ↦ by rw [sub_self, norm_zero]; exact hδ.le).2
  refine ⟨hF w hwR, ?_⟩
  have h1 := norm_rpow_le_lintegral_openPolydisc (F := F) (c := w) hδ hq
    fun z hz ↦ hF z (hwj z hz).2
  have h2 : ∫⁻ z in openPolydisc w (1 / k), ENNReal.ofReal (‖F z‖ ^ q) ≤
      ∫⁻ z in openPolydisc c (4 / k), polyWeight R q F z := by
    have h3 : ∫⁻ z in openPolydisc w (1 / k), ENNReal.ofReal (‖F z‖ ^ q) =
        ∫⁻ z in openPolydisc w (1 / k), polyWeight R q F z := by
      refine setLIntegral_congr_fun (isOpen_openPolydisc _ _).measurableSet fun z hz ↦ ?_
      simp only [polyWeight, indicator_of_mem (hwj z fun j ↦ (hz j).le).2]
    rw [h3]
    exact lintegral_mono_set fun z hz ↦ (hwj z fun j ↦ (hz j).le).1
  have h4 := ENNReal.toReal_mono (lintegral_openPolydisc_polyWeight_ne_top hq hF c _) (h1.trans h2)
  rw [ENNReal.toReal_ofReal (by positivity)] at h4
  have h5 : (k ^ (2 * n))⁻¹ ≤ (Real.pi * (1 / k) ^ 2) ^ n := by
    rw [pow_mul, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    rw [one_div, inv_pow]
    exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
  have h7 := (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (norm_nonneg (F w)) q)).trans h4
  rwa [inv_mul_le_iff₀ (pow_pos hk _)] at h7

/-- The integral over the cube of the integrals on the polydiscs of radius `δ` centred at its
points is at most `(2 δ) ^ n` times the integral on a neighbourhood of the cube. -/
theorem lintegral_cube_le (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {H : Cn n → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ u in cube n r, ∫⁻ w in openPolydisc (toCn u) δ, H w ≤
      ENNReal.ofReal ((2 * δ) ^ n) *
        ∫⁻ w in {w : Cn n | ∀ j, |(w j).re| < r + δ ∧ |(w j).im| < δ}, H w := by
  set E : Set (Cn n) := {w | ∀ j, |(w j).re| < r + δ ∧ |(w j).im| < δ} with hE
  set Ω : Set (Rn n × Cn n) := {x | x.2 ∈ openPolydisc (toCn x.1) δ}
  have hΩo : IsOpen Ω := isOpen_setOf_mem_openPolydisc n δ
  have hm : Measurable (Ω.indicator fun x : Rn n × Cn n ↦ H x.2) :=
    (hH.comp measurable_snd).indicator hΩo.measurableSet
  have h1 : ∀ u : Rn n, ∫⁻ w in openPolydisc (toCn u) δ, H w =
      ∫⁻ w, Ω.indicator (fun x : Rn n × Cn n ↦ H x.2) (u, w) := fun u ↦ by
    rw [← lintegral_indicator (isOpen_openPolydisc _ _).measurableSet]
    rfl
  simp only [h1]
  rw [lintegral_lintegral_swap (f := fun u w ↦ Ω.indicator (fun x : Rn n × Cn n ↦ H x.2) (u, w))
    hm.aemeasurable]
  have hEm : MeasurableSet E := by
    have h : E = ⋂ j, {w : Cn n | |(w j).re| < r + δ} ∩ {w : Cn n | |(w j).im| < δ} := by
      ext w
      simp [hE]
    rw [h]
    refine .iInter fun j ↦ .inter ?_ ?_
    · exact (isOpen_lt (Complex.continuous_re.comp (PiLp.continuous_apply 2 _ j)).abs
        continuous_const).measurableSet
    · exact (isOpen_lt (Complex.continuous_im.comp (PiLp.continuous_apply 2 _ j)).abs
        continuous_const).measurableSet
  rw [← lintegral_indicator hEm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w ↦ ?_
  -- the set of the centres in the cube whose polydisc contains `w`
  set A : Set (Rn n) := {u | u ∈ cube n r ∧ w ∈ openPolydisc (toCn u) δ}
  have hAm : MeasurableSet {u : Rn n | w ∈ openPolydisc (toCn u) δ} :=
    (hΩo.preimage (continuous_id.prodMk continuous_const)).measurableSet
  have h2 : ∫⁻ u in cube n r, Ω.indicator (fun x : Rn n × Cn n ↦ H x.2) (u, w) =
      H w * volume.restrict (cube n r) {u : Rn n | w ∈ openPolydisc (toCn u) δ} := by
    rw [← lintegral_indicator_const hAm]
    rfl
  rw [h2, Measure.restrict_apply hAm]
  rcases eq_empty_or_nonempty ({u : Rn n | w ∈ openPolydisc (toCn u) δ} ∩ cube n r) with h | h
  · simp [h]
  obtain ⟨u₀, hu₀, hu₀c⟩ := h
  have hre : ∀ (u : Rn n), w ∈ openPolydisc (toCn u) δ → ∀ j, |u j - (w j).re| < δ := by
    intro u hu j
    have h3 := (Complex.abs_re_le_norm (w j - toCn u j)).trans_lt (hu j)
    rwa [Complex.sub_re, show (toCn u j).re = u j from Complex.ofReal_re _, abs_sub_comm] at h3
  have hwE : w ∈ E := by
    intro j
    refine ⟨?_, ?_⟩
    · have h3 := hre u₀ hu₀ j
      have h4 := hu₀c j
      rw [abs_sub_comm] at h3
      linarith [abs_sub_abs_le_abs_sub (w j).re (u₀ j)]
    · have h3 := (Complex.abs_im_le_norm (w j - toCn u₀ j)).trans_lt (hu₀ j)
      rwa [Complex.sub_im, show (toCn u₀ j).im = 0 from Complex.ofReal_im _, sub_zero] at h3
  rw [indicator_of_mem hwE, mul_comm]
  refine mul_le_mul_left ?_ _
  have h5 : {u : Rn n | w ∈ openPolydisc (toCn u) δ} ∩ cube n r ⊆
      WithLp.ofLp ⁻¹' (univ.pi fun j ↦ Icc ((w j).re - δ) ((w j).re + δ)) := by
    intro u hu j _
    have h6 := abs_lt.1 (hre u hu.1 j)
    exact ⟨by linarith, by linarith⟩
  refine (measure_mono h5).trans_eq ?_
  rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, add_sub_sub_cancel, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- A Cauchy estimate on the segment from `u` to `u'`: a bound of `F` near the segment bounds the
difference of its values. -/
theorem norm_sub_le_of_forall_polydisc {F : Cn n → ℂ} {u u' : Cn n} {d δ B : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (huu : ∀ j, ‖u' j - u j‖ ≤ d)
    (H : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ w : Cn n, (∀ j, ‖w j - (u j + σ * (u' j - u j))‖ ≤ δ) →
      AnalyticAt ℂ F w ∧ ‖F w‖ ≤ B) : ‖F u' - F u‖ ≤ B * d / δ := by
  set φ : ℂ → ℂ := fun t ↦ F (u + t • (u' - u)) with hφ
  have hline : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ closedBall (σ : ℂ) (δ / d),
      AnalyticAt ℂ φ t ∧ ‖φ t‖ ≤ B := by
    intro σ hσ t ht
    have h1 := H σ hσ (u + t • (u' - u)) fun j ↦ by
      have h2 : (u + t • (u' - u)) j - (u j + σ * (u' j - u j)) = (t - σ) * (u' j - u j) := by
        simp
        ring
      rw [h2, norm_mul]
      refine (mul_le_mul (mem_closedBall_iff_norm.1 ht) (huu j) (norm_nonneg _)
        (by positivity)).trans_eq (div_mul_cancel₀ _ hd.ne')
    refine ⟨h1.1.comp_of_eq ?_ rfl, h1.2⟩
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hderiv : ∀ σ ∈ Icc (0 : ℝ) 1, ‖deriv φ σ‖ ≤ B / (δ / d) := by
    intro σ hσ
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (div_pos hδ hd) ?_
      fun t ht ↦ (hline σ hσ t (sphere_subset_closedBall ht)).2
    refine DifferentiableOn.diffContOnCl fun t ht ↦ ?_
    rw [closure_ball _ (div_pos hδ hd).ne'] at ht
    exact (hline σ hσ t ht).1.differentiableAt.differentiableWithinAt
  have hseg : segment ℝ (0 : ℂ) 1 ⊆ (fun σ : ℝ ↦ (σ : ℂ)) '' Icc (0 : ℝ) 1 := by
    rw [segment_eq_image]
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, by simp⟩
  have hmem : ∀ t ∈ segment ℝ (0 : ℂ) 1, ∃ σ ∈ Icc (0 : ℝ) 1, (σ : ℂ) = t := fun t ht ↦ hseg ht
  have h := (convex_segment (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := φ) (C := B / (δ / d)) (x := 0) (y := 1)
    (fun t ht ↦ by
      obtain ⟨σ, hσ, rfl⟩ := hmem t ht
      exact (hline σ hσ _ (mem_closedBall_self (by positivity))).1.differentiableAt)
    (fun t ht ↦ by
      obtain ⟨σ, hσ, rfl⟩ := hmem t ht
      exact hderiv σ hσ)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have h0 : φ 0 = F u := by simp [hφ]
  have h1 : φ 1 = F u' := by simp [hφ]
  rw [h0, h1, sub_zero, norm_one, mul_one, div_div_eq_mul_div] at h
  exact h

end RealSampling
