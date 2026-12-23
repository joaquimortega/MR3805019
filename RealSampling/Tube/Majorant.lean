/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.OneVariable.Tube
public import RealSampling.Tube.BernsteinWalsh

/-!
# The tube estimate

The integral of `|p| ^ q` in a tube of radius `a / k`, in a chart (Theorem 10), and its main
consequence: a majorant `S` on `M` that controls the values and the differences of `p` at
distances `1 / k`. The results of Sections 2.4 and 2.5 follow from the majorant. See
`blueprint/M08_Tube.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff Pointwise

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The tube `{x + iy : |xᵢ| < r / 2, |yᵢ| < min (r / 2) (a / k)}` in `ℂⁿ`. -/
def tube (n : ℕ) (r a : ℝ) (k : ℕ) : Set (Cn n) :=
  {z | ∀ i, |(z i).re| < r / 2 ∧ |(z i).im| < r / 2 ∧ |(z i).im| < a / k}

/-- The tube estimate in one variable in a disc of radius `r`. -/
private theorem exists_setIntegral_strip_le {E a r : ℝ} (hE : 1 ≤ E) (ha : 0 < a) (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ q : ℝ, 1 ≤ q → ∀ (f : ℂ → ℂ) (I : ℝ), 0 ≤ I →
      AnalyticOnNhd ℂ f (closedBall 0 r) → (∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ E ^ k * I) →
      ∫ z in {z : ℂ | |z.re| < r / 2 ∧ |z.im| < r / 2 ∧ |z.im| < a / k}, ‖f z‖ ^ q ≤
        C ^ q / k * ((∫ t in -r..r, ‖f t‖ ^ q) + I ^ q) := by
  obtain ⟨C, hC1, hC⟩ := exists_setIntegral_tube_le hE (div_pos ha hr)
  set D : ℝ := max 1 (max r (r ^ 2))
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨C * D, one_le_mul_of_one_le_of_one_le hC1 hD1, fun k hk q hq f I hI hf hfb ↦ ?_⟩
  have hmem : ∀ w ∈ closedBall (0 : ℂ) 1, r • w ∈ closedBall (0 : ℂ) r := fun w hw ↦ by
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hw
  set g : ℂ → ℂ := fun w ↦ f (r • w) with hg
  have hga : AnalyticOnNhd ℂ g (closedBall 0 1) := fun w hw ↦
    (hf _ (hmem w hw)).comp_of_eq
      ((analyticAt_const.mul analyticAt_id : AnalyticAt ℂ (fun w : ℂ ↦ (r : ℂ) * w) w).congr
        (Eventually.of_forall fun _ ↦ Complex.real_smul.symm)) rfl
  have h1 := hC k hk q hq g I hI hga fun w hw ↦ hfb _ (hmem w hw)
  set T : Set ℂ := {z : ℂ | |z.re| < r / 2 ∧ |z.im| < r / 2 ∧ |z.im| < a / k} with hT
  set S : Set ℂ := {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2 ∧ |z.im| < a / r / k} with hS
  have hST : r • S = T := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    have h2 : ∀ x y : ℝ, |r⁻¹ * x| < y ↔ |x| < r * y := fun x y ↦ by
      rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr]
    have h3 : r * (a / r / k) = a / k := by field_simp
    simp only [hS, hT, mem_ofPred_eq, Complex.smul_re, Complex.smul_im, smul_eq_mul, h2, h3,
      mul_one_div]
  have h4 : ∫ w in S, ‖g w‖ ^ q = (r ^ 2)⁻¹ * ∫ z in T, ‖f z‖ ^ q := by
    have := Measure.setIntegral_comp_smul_of_pos volume (fun z ↦ ‖f z‖ ^ q) S hr
    rw [Complex.finrank_real_complex, hST] at this
    exact this
  have h5 : ∫ t in (-1 : ℝ)..1, ‖g t‖ ^ q = r⁻¹ * ∫ t in -r..r, ‖f t‖ ^ q := by
    have := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1) (fun t : ℝ ↦ ‖f t‖ ^ q)
      hr.ne'
    simpa [hg, Complex.real_smul] using this
  rw [h4, h5, inv_mul_le_iff₀ (by positivity)] at h1
  set J := ∫ t in -r..r, ‖f t‖ ^ q
  have hJ : 0 ≤ J :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  have hIq : 0 ≤ I ^ q := by positivity
  have hDq : D ≤ D ^ q := Real.self_le_rpow_of_one_le hD1 hq
  have hr2 : r ^ 2 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hr' : r ^ 2 * r⁻¹ ≤ D := by
    have : r ^ 2 * r⁻¹ = r := by field_simp
    rw [this]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h6 : r ^ 2 * (r⁻¹ * J + I ^ q) ≤ D ^ q * (J + I ^ q) := by
    rw [mul_add, mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (hr'.trans hDq) hJ)
      (mul_le_mul_of_nonneg_right (hr2.trans hDq) hIq)
  calc ∫ z in T, ‖f z‖ ^ q ≤ r ^ 2 * (C ^ q / k * (r⁻¹ * J + I ^ q)) := h1
    _ = C ^ q / k * (r ^ 2 * (r⁻¹ * J + I ^ q)) := by ring
    _ ≤ C ^ q / k * (D ^ q * (J + I ^ q)) := by
      have : 0 ≤ C ^ q := Real.rpow_nonneg (zero_le_one.trans hC1) _
      gcongr
    _ = (C * D) ^ q / k * (J + I ^ q) := by
      rw [Real.mul_rpow (zero_le_one.trans hC1) (zero_le_one.trans hD1)]
      ring

/-- Iteration over the variables: if in each variable the integral for `ν` is bounded by `K`
times the integral for `σ` plus `I`, so are the integrals for the product measures. -/
private theorem lintegral_pi_le_of_update {G : (Fin n → ℂ) → ℝ≥0∞} (hGm : Measurable G)
    (ν σ : Measure ℂ) [IsFiniteMeasure ν] [IsFiniteMeasure σ] {K B b I : ℝ} (hK0 : 0 ≤ K)
    (hB1 : 1 ≤ B) (hb0 : 0 ≤ b) (hbK : b ≤ K) (hI : 0 ≤ I) (hνb : ν univ ≤ ENNReal.ofReal b)
    (hσB : σ univ ≤ ENNReal.ofReal B)
    (hone : ∀ (i : Fin n) (y : Fin n → ℂ), ∫⁻ z, G (Function.update y i z) ∂ν ≤
      ENNReal.ofReal K * ((∫⁻ t, G (Function.update y i t) ∂σ) + ENNReal.ofReal I)) :
    ∫⁻ x, G x ∂Measure.pi (fun _ : Fin n ↦ ν) ≤
      ENNReal.ofReal (K ^ n) *
        ((∫⁻ x, G x ∂Measure.pi (fun _ : Fin n ↦ σ)) + ENNReal.ofReal (n * B ^ n * I)) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  -- induction on the set of the variables that are integrated for `ν`
  set μ : Finset (Fin n) → Fin n → Measure ℂ := fun s i ↦ if i ∈ s then ν else σ with hμ
  have hμfin : ∀ s i, IsFiniteMeasure (μ s i) := fun s i ↦ by
    simp only [hμ]
    split_ifs <;> assumption
  set Φ : Finset (Fin n) → ℝ≥0∞ := fun s ↦ ∫⁻ x, G x ∂Measure.pi (μ s) with hΦ
  have hstep : ∀ (s : Finset (Fin n)) (i : Fin n), i ∉ s → Φ (insert i s) ≤
      ENNReal.ofReal K * (Φ s + ENNReal.ofReal I * ∏ l ∈ Finset.univ.erase i, μ s l univ) := by
    intro s i hi
    have huniv : (Finset.univ : Finset (Fin n)) = insert i (Finset.univ.erase i) :=
      (Finset.insert_erase (Finset.mem_univ i)).symm
    have hsplit : ∀ t : Finset (Fin n), Φ t = (∫⋯∫⁻_Finset.univ.erase i,
        (fun y ↦ ∫⁻ z, G (Function.update y i z) ∂μ t i) ∂μ t) 0 := by
      intro t
      have := hμfin t
      simp only [hΦ]
      have e := congrFun (MeasureTheory.lmarginal_univ (μ := μ t) (f := G)) 0
      rw [← e]
      conv_lhs => rw [huniv]
      rw [MeasureTheory.lmarginal_insert' _ hGm (Finset.notMem_erase _ _)]
    have hagree : ∀ f : (Fin n → ℂ) → ℝ≥0∞, (∫⋯∫⁻_Finset.univ.erase i, f ∂μ (insert i s)) 0 =
        (∫⋯∫⁻_Finset.univ.erase i, f ∂μ s) 0 := by
      intro f
      have : (fun l : (Finset.univ.erase i : Finset (Fin n)) ↦ μ (insert i s) l) =
          fun l : (Finset.univ.erase i : Finset (Fin n)) ↦ μ s l := by
        funext l
        have hl : (l : Fin n) ≠ i := Finset.ne_of_mem_erase l.property
        simp [hμ, hl]
      simp only [lmarginal, this]
    have := hμfin s
    have h1 : μ (insert i s) i = ν := by simp [hμ]
    have h2 : μ s i = σ := by simp [hμ, hi]
    rw [hsplit, hsplit s, hagree, h1, h2]
    have : Measurable fun y : Fin n → ℂ ↦ ∫⁻ t, G (Function.update y i t) ∂σ :=
      (hGm.comp measurable_update').lintegral_prod_right'
    refine (lmarginal_mono (fun y ↦ hone i y) 0).trans (le_of_eq ?_)
    simp only [lmarginal]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_right _ measurable_const, lintegral_const, Measure.pi_univ]
    congr 3
    exact Finset.prod_coe_sort (Finset.univ.erase i) fun l ↦ μ s l univ
  have hprod : ∀ (s : Finset (Fin n)) (i : Fin n), i ∉ s →
      ∏ l ∈ Finset.univ.erase i, μ s l univ ≤ ENNReal.ofReal (b ^ s.card * B ^ n) := by
    intro s i hi
    have hsub : s ⊆ Finset.univ.erase i := fun l hl ↦
      Finset.mem_erase.2 ⟨fun h ↦ hi (h ▸ hl), Finset.mem_univ _⟩
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hb0, ENNReal.ofReal_pow hB0,
      ← Finset.prod_sdiff hsub, mul_comm]
    refine mul_le_mul' ?_ ?_
    · refine Finset.prod_le_pow_card _ _ _ fun l hl ↦ ?_
      simpa [hμ, hl] using hνb
    · refine (Finset.prod_le_pow_card _ _ (ENNReal.ofReal B) fun l hl ↦ ?_).trans
        (pow_le_pow_right₀ (ENNReal.one_le_ofReal.2 hB1) ?_)
      · simpa [hμ, (Finset.mem_sdiff.1 hl).2] using hσB
      · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hind : ∀ s : Finset (Fin n), Φ s ≤
      ENNReal.ofReal (K ^ s.card) * (Φ ∅ + ENNReal.ofReal (s.card * B ^ n * I)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h1 : ENNReal.ofReal I * ∏ l ∈ Finset.univ.erase i, μ s l univ ≤
          ENNReal.ofReal (K ^ s.card) * ENNReal.ofReal (B ^ n * I) := by
        refine (mul_le_mul_right (hprod s i hi) _).trans ?_
        rw [← ENNReal.ofReal_mul hI, ← ENNReal.ofReal_mul (pow_nonneg hK0 _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm, mul_assoc]
        gcongr
      refine (hstep s i hi).trans ((mul_le_mul_right (add_le_add ih h1) _).trans_eq ?_)
      rw [Finset.card_insert_of_notMem hi, ← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hK0,
        ← pow_succ', add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 3
      push_cast
      ring
  have h0 : μ ∅ = fun _ ↦ σ := by
    funext i
    simp [hμ]
  have h1 : μ Finset.univ = fun _ ↦ ν := by
    funext i
    simp [hμ]
  have h2 := hind Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h2
  simpa only [hΦ, h0, h1] using h2

/-- The tube estimate for functions with exponential bounds in a polydisc. -/
theorem exists_setIntegral_tube_le_pi (n : ℕ) {E a r : ℝ} (hE : 1 ≤ E) (ha : 0 < a) (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ q : ℝ, 1 ≤ q → ∀ (F : Cn n → ℂ) (I : ℝ), 0 ≤ I →
      AnalyticOnNhd ℂ F (polydisc n r) → (∀ z ∈ polydisc n r, ‖F z‖ ≤ E ^ k * I) →
      ∫ z in tube n r a k, ‖F z‖ ^ q ≤
        C ^ q * ((k : ℝ) ^ n)⁻¹ * ((∫ u in cube n r, ‖F (toCn u)‖ ^ q) + I ^ q) := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := exists_setIntegral_strip_le hE ha hr
  set B : ℝ := max 1 (max (2 * r) (2 * a * r))
  have hB1 : 1 ≤ B := le_max_left _ _
  set C : ℝ := max C₀ B
  have hC1 : 1 ≤ C := hC₀1.trans (le_max_left _ _)
  set W : ℝ := max 1 (n * B ^ n)
  have hW1 : 1 ≤ W := le_max_left _ _
  refine ⟨C ^ n * W, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC1) hW1,
    fun k hk q hq F I hI hF hFb ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  -- the retraction onto the closed polydisc of radius `r`
  set cl : (Fin n → ℂ) → Cn n := fun x ↦
    WithLp.toLp 2 fun j ↦ r • clampC (r⁻¹ • x j) with hcl
  have hclc : Continuous cl :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦
      (continuous_clampC.comp ((continuous_apply j).const_smul r⁻¹)).const_smul r
  have hclm : ∀ x, cl x ∈ polydisc n r := fun x j ↦ by
    simp only [hcl, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (norm_clampC_le _)
  have hclid : ∀ x : Fin n → ℂ, (∀ j, ‖x j‖ ≤ r) → cl x = WithLp.toLp 2 x := by
    intro x hx
    ext j
    have h1 : ‖r⁻¹ • x j‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_one₀ hr]
      exact hx j
    simp only [hcl, clampC_of_norm_le h1, smul_inv_smul₀ hr.ne']
  set G : (Fin n → ℂ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖F (cl x)‖ ^ q) with hG
  have hGm : Measurable G :=
    ((hF.continuousOn.comp_continuous hclc hclm).norm.rpow_const
      fun _ ↦ Or.inr hq0).measurable.ennreal_ofReal
  -- the measures on the tube and on the segment
  set T : Set ℂ := {z : ℂ | |z.re| < r / 2 ∧ |z.im| < r / 2 ∧ |z.im| < a / k} with hT
  set ν : Measure ℂ := volume.restrict T with hν
  set σ : Measure ℂ := (volume.restrict (Icc (-r) r)).map Complex.ofReal with hσ
  have hofReal : MeasurableEmbedding Complex.ofReal :=
    Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding
  have hσfin : IsFiniteMeasure σ := by rw [hσ]; infer_instance
  have hTm : MeasurableSet T :=
    (measurableSet_lt Complex.measurable_re.norm measurable_const).inter
      ((measurableSet_lt Complex.measurable_im.norm measurable_const).inter
        (measurableSet_lt Complex.measurable_im.norm measurable_const))
  have hTr : ∀ z ∈ T, ‖z‖ ≤ r := fun z hz ↦
    (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hz.1, hz.2.1])
  -- the masses of the two measures
  have h2r : 2 * r ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h2ar : 2 * a * r ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hv : ∀ b : ℝ, 0 ≤ b → volume (Complex.measurableEquivRealProd ⁻¹'
      (Ioo (-(r / 2)) (r / 2) ×ˢ Ioo (-b) b)) = ENNReal.ofReal (r * (2 * b)) := by
    intro b _
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hνk : ν univ ≤ ENNReal.ofReal (B / k) := by
    have h1 : T ⊆ Complex.measurableEquivRealProd ⁻¹'
        (Ioo (-(r / 2)) (r / 2) ×ˢ Ioo (-(a / k)) (a / k)) := fun z hz ↦
      ⟨abs_lt.1 hz.1, abs_lt.1 hz.2.2⟩
    rw [hν, Measure.restrict_apply_univ]
    refine (measure_mono h1).trans ((hv _ (div_pos ha hk0).le).trans_le
      (ENNReal.ofReal_le_ofReal ?_))
    have : r * (2 * (a / k)) = 2 * a * r / k := by ring
    rw [this]
    gcongr
  have hσmass : σ univ ≤ ENNReal.ofReal B := by
    rw [hσ, hofReal.map_apply, preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hνfin : IsFiniteMeasure ν := ⟨hνk.trans_lt ENNReal.ofReal_lt_top⟩
  -- the one-variable estimate
  set K : ℝ := C ^ q / k with hK
  have hK0 : 0 ≤ K := div_nonneg (Real.rpow_nonneg hC0 _) hk0.le
  have hBK : B / k ≤ K := by
    refine div_le_div_of_nonneg_right ?_ hk0.le
    exact (le_max_right _ _).trans (Real.self_le_rpow_of_one_le hC1 hq)
  have hone : ∀ (i : Fin n) (y : Fin n → ℂ), ∫⁻ z, G (Function.update y i z) ∂ν ≤
      ENNReal.ofReal K * ((∫⁻ t, G (Function.update y i t) ∂σ) + ENNReal.ofReal (I ^ q)) := by
    intro i y
    set f : ℂ → ℂ := fun z ↦ F (slice (cl y) i z) with hf
    have hmem : ∀ z ∈ closedBall (0 : ℂ) r, slice (cl y) i z ∈ polydisc n r := fun z hz ↦
      slice_mem_polydisc (fun l _ ↦ hclm y l) (mem_closedBall_zero_iff.1 hz)
    have hfa : AnalyticOnNhd ℂ f (closedBall 0 r) := fun z hz ↦
      (hF _ (hmem z hz)).comp (analyticAt_coordSlice _ i z)
    have hGf : ∀ z : ℂ, ‖z‖ ≤ r → G (Function.update y i z) = ENNReal.ofReal (‖f z‖ ^ q) := by
      intro z hz
      have h1 : cl (Function.update y i z) = slice (cl y) i z := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · have h2 : ‖r⁻¹ • z‖ ≤ 1 := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_one₀ hr]
            exact hz
          simp only [hcl, slice_apply, Function.update_self, clampC_of_norm_le h2,
            smul_inv_smul₀ hr.ne']
        · simp only [hcl, slice_apply, Function.update_of_ne hj]
      simp only [hG, hf, h1]
    have hfint : IntegrableOn (fun z ↦ ‖f z‖ ^ q) (closedBall 0 r) :=
      (hfa.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hq0).integrableOn_compact
        (isCompact_closedBall _ _)
    have hTint : IntegrableOn (fun z ↦ ‖f z‖ ^ q) T :=
      hfint.mono_set fun z hz ↦ mem_closedBall_zero_iff.2 (hTr z hz)
    have h1 : ∫⁻ z, G (Function.update y i z) ∂ν = ENNReal.ofReal (∫ z in T, ‖f z‖ ^ q) := by
      rw [ofReal_integral_eq_lintegral_ofReal hTint (Eventually.of_forall fun _ ↦ by positivity)]
      exact setLIntegral_congr_fun hTm fun z hz ↦ hGf z (hTr z hz)
    have hreal : ∀ t ∈ Icc (-r) r, ‖(t : ℂ)‖ ≤ r := fun t ht ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ht
    have hcont : ContinuousOn (fun t : ℝ ↦ ‖f t‖ ^ q) (Icc (-r) r) :=
      (hfa.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦
        mem_closedBall_zero_iff.2 (hreal t ht)).norm.rpow_const fun _ _ ↦ Or.inr hq0
    have h2 : ∫⁻ t, G (Function.update y i t) ∂σ = ENNReal.ofReal (∫ t in -r..r, ‖f t‖ ^ q) := by
      rw [hσ, hofReal.lintegral_map, intervalIntegral.integral_of_le (by linarith),
        ← integral_Icc_eq_integral_Ioc,
        ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_compact isCompact_Icc)
          (Eventually.of_forall fun _ ↦ by positivity)]
      exact setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ hGf _ (hreal t ht)
    have hJ : 0 ≤ ∫ t in -r..r, ‖f t‖ ^ q :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
    have h3 := hC₀ k hk q hq f I hI hfa fun z hz ↦ hFb _ (hmem z hz)
    have h4 : C₀ ^ q / k ≤ K := by
      refine div_le_div_of_nonneg_right ?_ hk0.le
      exact Real.rpow_le_rpow (zero_le_one.trans hC₀1) (le_max_left _ _) hq0
    rw [h1, h2, ← ENNReal.ofReal_add hJ (by positivity), ← ENNReal.ofReal_mul hK0]
    exact ENNReal.ofReal_le_ofReal
      (h3.trans (mul_le_mul_of_nonneg_right h4 (add_nonneg hJ (by positivity))))
  -- translation of the two extreme cases
  have hmaps : ∀ u ∈ cube n r, toCn u ∈ polydisc n r := fun u hu i ↦ by
    simpa [toCn] using hu i
  have hJint : IntegrableOn (fun u ↦ ‖F (toCn u)‖ ^ q) (cube n r) :=
    ((hF.continuousOn.comp continuous_toCn.continuousOn hmaps).norm.rpow_const
      fun _ _ ↦ Or.inr hq0).integrableOn_compact (isCompact_cube n r)
  set J := ∫ u in cube n r, ‖F (toCn u)‖ ^ q with hJdef
  have hJ : 0 ≤ J := integral_nonneg fun _ ↦ by positivity
  have h0 : ∫⁻ x, G x ∂Measure.pi (fun _ : Fin n ↦ σ) = ENNReal.ofReal J := by
    have hmap : Measure.pi (fun _ : Fin n ↦ σ) =
        (Measure.pi fun _ : Fin n ↦ volume.restrict (Icc (-r) r)).map
          fun u i ↦ (u i : ℂ) :=
      (Measure.pi_map_pi fun _ ↦ Complex.measurable_ofReal.aemeasurable).symm
    rw [hJdef, ofReal_integral_eq_lintegral_ofReal hJint
        (Eventually.of_forall fun _ ↦ by positivity),
      hmap, lintegral_map hGm (by fun_prop), ← Measure.restrict_pi_pi, ← volume_pi,
      cube_eq_preimage_pi,
      ← (PiLp.volume_preserving_toLp (Fin n)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
    refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun u hu ↦ ?_
    have hu' : WithLp.toLp 2 u ∈ cube n r := fun i ↦ abs_le.2 (hu i (mem_univ i))
    change ENNReal.ofReal (‖F (cl fun i ↦ (u i : ℂ))‖ ^ q) = _
    rw [hclid (fun i ↦ (u i : ℂ)) fun i ↦ hmaps _ hu' i]
    rfl
  have htube : tube n r a k = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n ↦ T) := by
    ext z
    simp [tube, hT]
  have h1 : ∫⁻ x, G x ∂Measure.pi (fun _ : Fin n ↦ ν) =
      ENNReal.ofReal (∫ z in tube n r a k, ‖F z‖ ^ q) := by
    have htr : tube n r a k ⊆ polydisc n r := fun z hz i ↦ by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      linarith [(hz i).1, (hz i).2.1]
    have hint : IntegrableOn (fun z ↦ ‖F z‖ ^ q) (tube n r a k) :=
      ((hF.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hq0).integrableOn_compact
        (isCompact_polydisc n r)).mono_set htr
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
      hν, ← Measure.restrict_pi_pi, ← volume_pi, htube, setLIntegral_eq_pi]
    refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ hTm) fun x hx ↦ ?_
    have hx' : WithLp.toLp 2 x ∈ tube n r a k := by
      rw [htube]
      exact hx
    have h2 := hclid x fun i ↦ htr hx' i
    simp only [hG, h2]
  have h2 := lintegral_pi_le_of_update hGm ν σ hK0 hB1 (div_nonneg (zero_le_one.trans hB1) hk0.le)
    hBK (Real.rpow_nonneg hI q) hνk hσmass hone
  rw [h0, h1, ← ENNReal.ofReal_add hJ (by positivity),
    ← ENNReal.ofReal_mul (pow_nonneg hK0 _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hK0 _)
      (add_nonneg hJ (by positivity)))] at h2
  have hIq : 0 ≤ I ^ q := by positivity
  have h3 : J + n * B ^ n * I ^ q ≤ W ^ q * (J + I ^ q) := by
    have hWq : W ≤ W ^ q := Real.self_le_rpow_of_one_le hW1 hq
    rw [mul_add]
    refine add_le_add (le_mul_of_one_le_left hJ (hW1.trans hWq)) ?_
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hWq) hIq
  have h4 : (C ^ n * W) ^ q * ((k : ℝ) ^ n)⁻¹ = K ^ n * W ^ q := by
    rw [hK, Real.mul_rpow (pow_nonneg hC0 _) (zero_le_one.trans hW1), div_pow,
      Real.rpow_pow_comm hC0]
    ring
  rw [h4, mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (pow_nonneg hK0 _))

/-- `(∫ |f|) ^ q` is at most `max 1 (μ X) ^ q` times `∫ |f| ^ q` on a finite measure space. -/
private theorem rpow_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} {q : ℝ} (hq : 1 ≤ q) (hf : Integrable (fun x ↦ |f x|) μ)
    (hfq : Integrable (fun x ↦ |f x| ^ q) μ) :
    (∫ x, |f x| ∂μ) ^ q ≤ max 1 (μ.real univ) ^ q * ∫ x, |f x| ^ q ∂μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hJ : 0 ≤ ∫ x, |f x| ^ q ∂μ := integral_nonneg fun _ ↦ by positivity
  rcases eq_or_ne μ 0 with h | h
  · simp [h, Real.zero_rpow hq0.ne']
  have : NeZero μ := ⟨h⟩
  set V := μ.real univ with hV
  have hV0 : 0 < V := measureReal_univ_pos
  have h1 := (convexOn_rpow hq).map_average_le (μ := μ) (f := fun x ↦ |f x|)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le) isClosed_Ici
    (Eventually.of_forall fun x ↦ abs_nonneg (f x)) hf hfq
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul, ← hV,
    Real.mul_rpow (inv_nonneg.2 hV0.le) (integral_nonneg fun _ ↦ abs_nonneg _),
    Real.inv_rpow hV0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hV0 q)] at h1
  refine h1.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hJ
  have h2 : V ^ q * V⁻¹ ≤ V ^ q ∨ V ^ q * V⁻¹ ≤ 1 := by
    rcases le_total 1 V with h3 | h3
    · exact Or.inl (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h3))
    · right
      rw [mul_inv_le_iff₀ hV0, one_mul]
      exact Real.rpow_le_self_of_le_one hV0.le h3 hq
  rcases h2 with h2 | h2
  · exact h2.trans (Real.rpow_le_rpow hV0.le (le_max_right _ _) hq0.le)
  · exact h2.trans (Real.one_le_rpow (le_max_left _ _) hq0.le)

/-- **Theorem 10** in a chart: the integral of `|p| ^ q` in the tube of radius `a / k` is at most
`C ^ q k⁻ⁿ ∫_M |p| ^ q`. -/
theorem exists_setIntegral_tube_chart_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ b > (0 : ℝ), ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a : Rn m) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
        IsComplexChart M a ρ P g G → ∀ k : ℕ, 1 ≤ k →
          ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k →
          ∀ q : ℝ, 1 ≤ q → ∫ z in tube n (θ * ρ) b k, ‖cEval p (G z)‖ ^ q ≤
            C ^ q * ((k : ℝ) ^ n)⁻¹ * ∫ x, |polyFun M p x| ^ q ∂vol n M := by
  obtain ⟨θ, hθ0, hθ1, H1⟩ := exists_norm_chart_le hM hs ha
  obtain ⟨C₃, H3⟩ := exists_lintegral_chart_le m n
  have : IsFiniteMeasure (vol n M) := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  set V : ℝ := max 1 ((vol n M).real univ)
  set D : ℝ := max 1 (C₃ : ℝ) + V
  have hV1 : 1 ≤ V := le_max_left _ _
  have hC₃1 : (1 : ℝ) ≤ max 1 (C₃ : ℝ) := le_max_left _ _
  have hD1 : 1 ≤ D := hV1.trans (le_add_of_nonneg_left (zero_le_one.trans hC₃1))
  refine ⟨θ, hθ0, hθ1, fun ρ hρ hρ1 b hb ↦ ?_⟩
  obtain ⟨C₁, hC₁, H⟩ := H1 ρ hρ hρ1
  obtain ⟨C₂, hC₂, H2⟩ := exists_setIntegral_tube_le_pi n hC₁ hb (mul_pos hθ0 hρ)
  refine ⟨C₂ * D, one_le_mul_of_one_le_of_one_le hC₂ hD1, fun a P g G h k hk p hp q hq ↦ ?_⟩
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hsub : polydisc n (θ * ρ) ⊆ polydisc n ρ := fun z hz i ↦
    (hz i).trans (mul_le_of_le_one_left hρ.le hθ1.le)
  set F : Cn n → ℂ := fun z ↦ cEval p (G z) with hF
  have hFa : AnalyticOnNhd ℂ F (polydisc n (θ * ρ)) := fun z hz ↦
    analyticAt_cEval (h.analyticOnNhd z (hsub hz)) p
  set I := ∫ x, |polyFun M p x| ∂vol n M
  set J := ∫ x, |polyFun M p x| ^ q ∂vol n M
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  have hJ0 : 0 ≤ J := integral_nonneg fun _ ↦ by positivity
  have h1 := H2 k hk q hq F I hI0 hFa (H a P g G h k hk p hp)
  have hcube : ∀ u ∈ cube n (θ * ρ), u ∈ cube n ρ := fun u hu i ↦
    (hu i).trans (mul_le_of_le_one_left hρ.le hθ1.le)
  -- the integral on the real cube
  set e : Rn m → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p with he
  have hec : Continuous e := (contDiff_eval p).continuous
  have hpc : Continuous fun x : M ↦ |polyFun M p x| := (hec.comp continuous_subtypeVal).abs
  have hint : ∀ f : M → ℝ, Continuous f → Integrable f (vol n M) := fun f hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpq : Continuous fun x : M ↦ |polyFun M p x| ^ q := hpc.rpow_const fun _ ↦ Or.inr hq0
  have hIq : I ^ q ≤ V ^ q * J := rpow_integral_le hq (hint _ hpc) (hint _ hpq)
  have hFe : ∀ u ∈ cube n (θ * ρ), ‖F (toCn u)‖ = |e (g u)| := fun u hu ↦ by
    simp only [hF, h.real u (hcube u hu), cEval_toCn, Complex.norm_real, Real.norm_eq_abs, he]
  have hm : MeasurableSet (cube n (θ * ρ)) := measurableSet_cube n _
  have hcint : IntegrableOn (fun u ↦ ‖F (toCn u)‖ ^ q) (cube n (θ * ρ)) := by
    refine ((hFa.continuousOn.comp continuous_toCn.continuousOn fun u hu i ↦ ?_).norm.rpow_const
      fun _ _ ↦ Or.inr hq0).integrableOn_compact (isCompact_cube n _)
    simpa [toCn] using hu i
  have h2 : ∫ u in cube n (θ * ρ), ‖F (toCn u)‖ ^ q ≤ C₃ * J := by
    set Q : Rn m → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (|e y| ^ q)
    have hQm : Measurable Q :=
      (hec.abs.rpow_const fun _ ↦ Or.inr hq0).measurable.ennreal_ofReal
    have h3 : ∫⁻ u in cube n (θ * ρ), Q (g u) ≤ C₃ * ∫⁻ x, Q x ∂vol n M :=
      (H3 M a ρ P g h.toIsGraphChart _ hcube hm Q hQm).trans
        (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
    have h4 : ∫⁻ x : M, Q x ∂vol n M = ENNReal.ofReal J :=
      (ofReal_integral_eq_lintegral_ofReal (hint _ hpq)
        (Eventually.of_forall fun _ ↦ by positivity)).symm
    have h5 : ∫⁻ u in cube n (θ * ρ), Q (g u) =
        ENNReal.ofReal (∫ u in cube n (θ * ρ), ‖F (toCn u)‖ ^ q) := by
      rw [ofReal_integral_eq_lintegral_ofReal hcint (Eventually.of_forall fun _ ↦ by positivity)]
      exact setLIntegral_congr_fun hm fun u hu ↦ by rw [hFe u hu]
    rw [h4, h5, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₃.coe_nonneg] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C₃.coe_nonneg hJ0)).1 h3
  have h6 : (∫ u in cube n (θ * ρ), ‖F (toCn u)‖ ^ q) + I ^ q ≤ D ^ q * J := by
    refine (add_le_add h2 hIq).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hJ0
    refine le_trans (add_le_add ?_ le_rfl)
      (Real.add_rpow_le_rpow_add (zero_le_one.trans hC₃1) (zero_le_one.trans hV1) hq)
    exact (le_max_right _ _).trans (Real.self_le_rpow_of_one_le hC₃1 hq)
  have hC₂0 : 0 ≤ C₂ := zero_le_one.trans hC₂
  have h7 : 0 ≤ C₂ ^ q * ((k : ℝ) ^ n)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg hC₂0 _) (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _))
  refine h1.trans ((mul_le_mul_of_nonneg_left h6 h7).trans_eq ?_)
  rw [Real.mul_rpow hC₂0 (zero_le_one.trans hD1)]
  ring

/-- A uniform bound of `p` in all the charts gives a bound and a Lipschitz bound on `M`. -/
private theorem abs_eval_le_and_abs_sub_le {p : MvPolynomial (Fin m) ℝ} {ρ R' B : ℝ}
    (hR'0 : 0 < R') (hR'ρ : R' ≤ ρ) (hB : 0 ≤ B)
    (hchart : ∀ a ∈ M, ∃ (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
      IsComplexChart M a ρ P g G ∧ ∀ z ∈ polydisc n R', ‖cEval p (G z)‖ ≤ B) (x y : M) :
    |polyFun M p x| ≤ B ∧ |polyFun M p x - polyFun M p y| ≤ 8 / R' * B * dist x y := by
  have hρ : 0 < ρ := hR'0.trans_le hR'ρ
  set e : Rn m → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p with he
  have h00 : (0 : Rn n) ∈ cube n ρ := fun i ↦ by simpa using hρ.le
  have h0c : toCn (0 : Rn n) = 0 := by
    ext
    simp [toCn]
  have h0R : (0 : Cn n) ∈ polydisc n R' := fun i ↦ by simpa using hR'0.le
  have hb : ∀ x : M, |e x| ≤ B := by
    intro x
    obtain ⟨P, g, G, hx, hbound⟩ := hchart x x.property
    have h1 := hbound 0 h0R
    rwa [← h0c, hx.real 0 h00, hx.map_zero, cEval_toCn, Complex.norm_real,
      Real.norm_eq_abs] at h1
  refine ⟨hb x, ?_⟩
  change |e x - e y| ≤ 8 / R' * B * dist x y
  have hL : 0 ≤ 8 / R' * B := by positivity
  rcases le_or_gt (dist x y) (R' / 4) with h | h
  swap
  · have h5 : 2 ≤ 8 / R' * dist x y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR'0]
      linarith
    calc |e x - e y| ≤ 2 * B := by linarith [abs_sub (e x) (e y), hb x, hb y]
      _ ≤ (8 / R' * dist x y) * B := mul_le_mul_of_nonneg_right h5 hB
      _ = 8 / R' * B * dist x y := by ring
  rcases eq_or_ne (x : Rn m) y with hxy | hxy
  · rw [← hxy, sub_self, abs_zero]
    exact mul_nonneg hL dist_nonneg
  have hd : 0 < dist x y := dist_pos.2 fun h ↦ hxy (congrArg Subtype.val h)
  have hdist : dist (y : Rn m) x ≤ R' / 4 := by rwa [dist_comm]
  obtain ⟨P, g, G, hx, hbound⟩ := hchart x x.property
  obtain ⟨hu, hgu⟩ := hx.toIsGraphChart.proj_mem_cube y.property
    (show R' / 4 ≤ ρ by linarith) hdist
  set u := P ((y : Rn m) - x)
  have huρ : u ∈ cube n ρ := fun i ↦ (hu i).trans (by linarith)
  have hun : ‖u‖ ≤ dist x y := by
    refine (P.le_of_opNorm_le hx.norm_le _).trans ?_
    rw [one_mul, ← dist_eq_norm, dist_comm]
    rfl
  set F : Cn n → ℂ := fun z ↦ cEval p (G z) with hF
  have h1 := norm_sub_le_of_forall_polydisc (F := F) (u := 0) (u' := toCn u)
    (d := dist x y) (δ := R' / 2) (B := B) hd (by positivity)
    (fun j ↦ by
      simpa [toCn] using (norm_apply_le_norm_euclidean u j).trans hun)
    (fun σ hσ w hw ↦ by
      have hwR : w ∈ polydisc n R' := by
        intro j
        have h2 := hw j
        simp only [PiLp.zero_apply, zero_add, sub_zero] at h2
        have h3 : ‖(σ : ℂ) * toCn u j‖ ≤ R' / 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
          refine (mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans ?_
          simpa [toCn] using hu j
        linarith [norm_le_norm_add_norm_sub' (w j) ((σ : ℂ) * toCn u j)]
      exact ⟨analyticAt_cEval (hx.analyticOnNhd w fun j ↦ (hwR j).trans hR'ρ) p,
        hbound w hwR⟩)
  have h2 : F (toCn u) = (e y : ℂ) := by
    simp only [hF, hx.real u huρ, hgu, cEval_toCn, he]
  have h3 : F 0 = (e x : ℂ) := by
    simp only [hF, ← h0c, hx.real 0 h00, hx.map_zero, cEval_toCn, he]
  rw [h2, h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h1
  refine h1.trans ?_
  have h4 : B * dist x y / (R' / 2) = 2 / R' * B * dist x y := by field_simp
  rw [h4]
  gcongr
  norm_num

/-- The integral on a ball of `M` of the integrals on the polydiscs about the parameters. -/
theorem setLIntegral_ball_openPolydisc_le {C₃ : ℝ≥0}
    (Hvol : ∀ (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g → ∀ r ≤ ρ, ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ y in {y : M | dist (y : Rn m) a ≤ r}, F y ∂vol n M ≤ C₃ * ∫⁻ u in cube n r, F (g u))
    {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (hc : IsGraphChart M a ρ P g)
    {r δ : ℝ} (hr : r ≤ ρ) (hδ : 0 ≤ δ) {H : Cn n → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y in {y : M | dist (y : Rn m) a ≤ r},
        (∫⁻ w in openPolydisc (toCn (P ((y : Rn m) - a))) δ, H w) ∂vol n M ≤
      C₃ * (ENNReal.ofReal ((2 * δ) ^ n) *
        ∫⁻ w in {w : Cn n | ∀ j, |(w j).re| < r + δ ∧ |(w j).im| < δ}, H w) := by
  set Φ : Rn m → ℝ≥0∞ := fun y ↦ ∫⁻ w in openPolydisc (toCn (P (y - a))) δ, H w with hΦ
  have hΦm : Measurable Φ :=
    (measurable_lintegral_openPolydisc δ hH).comp
      (P.continuous.comp (continuous_id.sub continuous_const)).measurable
  refine (Hvol M a ρ P g hc r hr Φ hΦm).trans (mul_le_mul_right ?_ _)
  have h2 : ∫⁻ u in cube n r, Φ (g u) =
      ∫⁻ u in cube n r, ∫⁻ w in openPolydisc (toCn u) δ, H w := by
    refine setLIntegral_congr_fun (measurableSet_cube n r) fun u hu ↦ ?_
    simp only [hΦ, hc.proj u fun i ↦ (hu i).trans hr]
  rw [h2]
  exact lintegral_cube_le r hδ hH

/-- `S` is a majorant of `|f| ^ q` at scale `1 / k`: it controls the values of `f` and its
differences in the balls of radius `1 / k`. -/
structure IsMajorant (n : ℕ) (M : Set (Rn m)) (k : ℕ) (q C : ℝ) (f S : M → ℝ) : Prop where
  measurable : Measurable S
  nonneg : ∀ y, 0 ≤ S y
  integrable : Integrable S (vol n M)
  integral_le : ∫ y, S y ∂vol n M ≤ C ^ q * ∫ y, |f y| ^ q ∂vol n M
  value : ∀ x y, dist x y ≤ 1 / k → |f x| ^ q ≤ S y
  diff : ∀ x x' y, dist x y ≤ 1 / k → dist x' y ≤ 1 / k →
    |f x - f x'| ^ q ≤ (k * dist x x') ^ q * S y

/-- The integral on a chart of the local means of `‖p‖ ^ q`, in terms of the tube estimate. -/
private theorem setLIntegral_ball_polyWeight_le {C₃ : ℝ≥0}
    (Hvol : ∀ (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g → ∀ r ≤ ρ, ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ y in {y : M | dist (y : Rn m) a ≤ r}, F y ∂vol n M ≤ C₃ * ∫⁻ u in cube n r, F (g u))
    {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (hc : IsGraphChart M a ρ P g)
    {R q A : ℝ} (hR : 0 < R) (hRρ : R ≤ ρ) (hq : 0 ≤ q) {F : Cn n → ℂ}
    (hF : AnalyticOnNhd ℂ F (polydisc n R)) {k : ℕ} (hk : (4 : ℝ) / k ≤ R / 8)
    (hA : ∫ w in tube n R 4 k, ‖F w‖ ^ q ≤ A) :
    ∫⁻ y in {y : M | dist (y : Rn m) a ≤ R / 16},
        (∫⁻ w in openPolydisc (toCn (P ((y : Rn m) - a))) (4 / k), polyWeight R q F w) ∂vol n M ≤
      ENNReal.ofReal (C₃ * ((8 / k) ^ n * A)) := by
  have hδ : (0 : ℝ) ≤ 4 / k := by positivity
  refine (setLIntegral_ball_openPolydisc_le Hvol hc (by linarith) hδ
    (measurable_polyWeight hq hF)).trans ?_
  have h4 : {w : Cn n | ∀ j, |(w j).re| < R / 16 + 4 / k ∧ |(w j).im| < 4 / k} ⊆
      tube n R 4 k := fun w hw j ↦
    ⟨(hw j).1.trans_le (by linarith), (hw j).2.trans_le (by linarith), (hw j).2⟩
  have htube : tube n R 4 k ⊆ polydisc n R := fun z hz j ↦ by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    linarith [(hz j).1, (hz j).2.1]
  have htm : MeasurableSet (tube n R 4 k) := by
    have h : tube n R 4 k = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n ↦
        {z : ℂ | |z.re| < R / 2 ∧ |z.im| < R / 2 ∧ |z.im| < 4 / k}) := by
      ext z
      simp [tube]
    rw [h]
    exact (MeasurableSet.univ_pi fun _ ↦
      (measurableSet_lt Complex.measurable_re.norm measurable_const).inter
        ((measurableSet_lt Complex.measurable_im.norm measurable_const).inter
          (measurableSet_lt Complex.measurable_im.norm measurable_const))).preimage
      (WithLp.measurable_ofLp _ _)
  have h5 : ∫⁻ w in tube n R 4 k, polyWeight R q F w =
      ENNReal.ofReal (∫ w in tube n R 4 k, ‖F w‖ ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (((hF.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hq).integrableOn_compact
        (isCompact_polydisc n R)).mono_set htube) (Eventually.of_forall fun _ ↦ by positivity)]
    refine setLIntegral_congr_fun htm fun w hw ↦ ?_
    simp only [polyWeight, indicator_of_mem (htube hw)]
  rw [ENNReal.ofReal_mul C₃.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (8 / k) ^ n),
    show (2 : ℝ) * (4 / k) = 8 / k by ring]
  exact mul_le_mul_right (mul_le_mul_right
    ((lintegral_mono_set h4).trans (h5.trans_le (ENNReal.ofReal_le_ofReal hA))) _) _

/-- Existence of majorants for `1 / k` small with respect to the size of the charts. -/
private theorem exists_isMajorant_of_le {C₃ : ℝ≥0}
    (Hvol : ∀ (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g → ∀ r ≤ ρ, ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ y in {y : M | dist (y : Rn m) a ≤ r}, F y ∂vol n M ≤ C₃ * ∫⁻ u in cube n r, F (g u))
    {ρ R C₁ C q : ℝ} {k : ℕ} {p : MvPolynomial (Fin m) ℝ} (hR0 : 0 < R) (hRρ : R ≤ ρ)
    (hC₁ : 1 ≤ C₁)
    (Htube : ∀ (a : Rn m) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
      IsComplexChart M a ρ P g G → ∫ z in tube n R 4 k, ‖cEval p (G z)‖ ^ q ≤
        C₁ ^ q * ((k : ℝ) ^ n)⁻¹ * ∫ x, |polyFun M p x| ^ q ∂vol n M)
    (s : Finset (Rn m)) (P : Rn m → Rn m →L[ℝ] Rn n) (g : Rn m → Rn n → Rn m)
    (G : Rn m → Cn n → Cn m) (hsG : ∀ a ∈ s, IsComplexChart M a ρ (P a) (g a) (G a))
    (hcov : ∀ y ∈ M, ∃ a ∈ s, dist y a ≤ R / 16)
    (hk : 1 ≤ k) (hk32 : 1 / (k : ℝ) ≤ R / 32) (hq : 1 ≤ q)
    (hC : max 1 (s.card * C₃ * 8 ^ n : ℝ) * C₁ ≤ C) :
    ∃ S : M → ℝ, IsMajorant n M k q C (polyFun M p) S := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ : (0 : ℝ) < 1 / k := by positivity
  have h4k : (4 : ℝ) / k = 4 * (1 / k) := by ring
  set N : ℝ := max 1 (s.card * C₃ * 8 ^ n)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hC1 : 1 ≤ C := (one_le_mul_of_one_le_of_one_le hN1 hC₁).trans hC
  set J := ∫ x, |polyFun M p x| ^ q ∂vol n M
  have hJ0 : 0 ≤ J := integral_nonneg fun _ ↦ by positivity
  -- the charts at the points of `s`
  set Pa : s → Rn m →L[ℝ] Rn n := fun a ↦ P a
  have hc : ∀ a : s, IsComplexChart M a ρ (Pa a) (g a) (G a) := fun a ↦ hsG a a.property
  set F : s → Cn n → ℂ := fun a z ↦ cEval p (G a z) with hF
  have hRsub : polydisc n R ⊆ polydisc n ρ := fun z hz i ↦ (hz i).trans hRρ
  have hFa : ∀ a, AnalyticOnNhd ℂ (F a) (polydisc n R) := fun a z hz ↦
    analyticAt_cEval ((hc a).analyticOnNhd z (hRsub hz)) p
  set W : s → Rn n → ℝ≥0∞ := fun a v ↦
    ∫⁻ w in openPolydisc (toCn v) (4 / k), polyWeight R q (F a) w
  have hWm : ∀ a, Measurable (W a) := fun a ↦
    measurable_lintegral_openPolydisc _ (measurable_polyWeight hq0.le (hFa a))
  have hWtop : ∀ a v, W a v ≠ ⊤ := fun a v ↦
    lintegral_openPolydisc_polyWeight_ne_top hq0.le (hFa a) _ _
  set T : s → M → ℝ := fun a ↦ {y : M | dist (y : Rn m) a ≤ R / 16}.indicator
    fun y ↦ (W a (Pa a ((y : Rn m) - a))).toReal with hT
  set S : M → ℝ := fun y ↦ (k : ℝ) ^ (2 * n) * ∑ a, T a y with hS
  have hball : ∀ a : Rn m, MeasurableSet {y : M | dist (y : Rn m) a ≤ R / 16} := fun a ↦
    (isClosed_le (continuous_subtypeVal.dist continuous_const) continuous_const).measurableSet
  have hTm : ∀ a, Measurable (T a) := fun a ↦
    ((hWm a).comp ((Pa a).continuous.comp (continuous_subtypeVal.sub continuous_const)).measurable
      ).ennreal_toReal.indicator (hball a)
  have hT0 : ∀ a y, 0 ≤ T a y := fun a y ↦
    indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) y
  have hSm : Measurable S := (Finset.measurable_fun_sum _ fun a _ ↦ hTm a).const_mul _
  have hS0 : ∀ y, 0 ≤ S y := fun y ↦
    mul_nonneg (pow_nonneg hk0.le _) (Finset.sum_nonneg fun a _ ↦ hT0 a y)
  -- the integral of the majorant
  have hTint : ∀ a, ∫⁻ y, ENNReal.ofReal (T a y) ∂vol n M ≤
      ENNReal.ofReal (C₃ * ((8 / k) ^ n * (C₁ ^ q * ((k : ℝ) ^ n)⁻¹ * J))) := by
    intro a
    have h1 : ∫⁻ y, ENNReal.ofReal (T a y) ∂vol n M =
        ∫⁻ y in {y : M | dist (y : Rn m) a ≤ R / 16}, W a (Pa a ((y : Rn m) - a)) ∂vol n M := by
      rw [← lintegral_indicator (hball a)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ {y : M | dist (y : Rn m) a ≤ R / 16}
      · simp only [hT, indicator_of_mem hy, ENNReal.ofReal_toReal (hWtop a _)]
      · simp only [hT, indicator_of_notMem hy, ENNReal.ofReal_zero]
    rw [h1]
    exact setLIntegral_ball_polyWeight_le Hvol (hc a).toIsGraphChart hR0 hRρ hq0.le (hFa a)
      (by rw [h4k]; linarith) (Htube _ _ _ _ (hc a))
  have hSint : ∫⁻ y, ENNReal.ofReal (S y) ∂vol n M ≤ ENNReal.ofReal (C ^ q * J) := by
    have h1 : ∫⁻ y, ENNReal.ofReal (S y) ∂vol n M =
        ENNReal.ofReal ((k : ℝ) ^ (2 * n)) * ∑ a, ∫⁻ y, ENNReal.ofReal (T a y) ∂vol n M := by
      rw [← lintegral_finsetSum _ fun a _ ↦ (hTm a).ennreal_ofReal,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y ↦ ?_
      rw [hS]
      dsimp only
      rw [ENNReal.ofReal_mul (pow_nonneg hk0.le _),
        ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hT0 a y]
    have h2 : (k : ℝ) ^ (2 * n) * (s.card * (C₃ * ((8 / k) ^ n * (C₁ ^ q * ((k : ℝ) ^ n)⁻¹ * J))))
        = (s.card * C₃ * 8 ^ n) * (C₁ ^ q * J) := by
      rw [two_mul, pow_add, div_pow]
      field_simp
    have h3 : (s.card * C₃ * 8 ^ n) * (C₁ ^ q * J) ≤ C ^ q * J := by
      have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
      have hN0 : 0 ≤ N := zero_le_one.trans hN1
      have h4 : (s.card * C₃ * 8 ^ n : ℝ) ≤ N ^ q :=
        (le_max_right _ _).trans (Real.self_le_rpow_of_one_le hN1 hq)
      refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
      rw [← mul_assoc, ← Real.mul_rpow hN0 hC₁0]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (mul_nonneg hN0 hC₁0) hC hq0.le) hJ0
    rw [h1]
    refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ hTint a) _).trans ?_
    rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hk0.le _), h2]
    exact ENNReal.ofReal_le_ofReal h3
  have hSi : Integrable S (vol n M) :=
    (lintegral_ofReal_ne_top_iff_integrable hSm.aestronglyMeasurable
      (Eventually.of_forall hS0)).1 (hSint.trans_lt ENNReal.ofReal_lt_top).ne
  have hSle : ∫ y, S y ∂vol n M ≤ C ^ q * J := by
    rw [← ofReal_integral_eq_lintegral_ofReal hSi (Eventually.of_forall hS0),
      ENNReal.ofReal_le_ofReal_iff] at hSint
    · exact hSint
    · exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hC1) _) hJ0
  -- the local estimates at a point `y`
  have hlocal : ∀ y : M, ∃ a : s, ∃ c : Cn n, (∀ x : M, dist x y ≤ 1 / k → ∃ u : Rn n,
      (∀ j, ‖(toCn u : Cn n) j - c j‖ ≤ 1 / k) ∧ u = Pa a ((x : Rn m) - a) ∧
      F a (toCn u) = (polyFun M p x : ℂ)) ∧
      ∀ w : Cn n, (∀ j, ‖w j - c j‖ ≤ 2 * (1 / k)) → AnalyticAt ℂ (F a) w ∧ ‖F a w‖ ^ q ≤ S y := by
    intro y
    obtain ⟨a₀, has, hya⟩ := hcov y y.property
    set a : s := ⟨a₀, has⟩
    have hya' : dist (y : Rn m) a ≤ R / 16 := hya
    obtain ⟨hv, -⟩ := (hc a).toIsGraphChart.proj_mem_cube y.property
      (show R / 16 ≤ ρ by linarith) hya'
    set v := Pa a ((y : Rn m) - a) with hv'
    refine ⟨a, toCn v, fun x hx ↦ ?_, fun w hw ↦ ?_⟩
    · have hxa : dist (x : Rn m) a ≤ R / 8 := by
        have h1 : dist (x : Rn m) y ≤ 1 / k := hx
        linarith [dist_triangle (x : Rn m) y a]
      obtain ⟨hu, hgu⟩ := (hc a).toIsGraphChart.proj_mem_cube x.property
        (show R / 8 ≤ ρ by linarith) hxa
      set u := Pa a ((x : Rn m) - a) with hu'
      have huρ : u ∈ cube n ρ := fun j ↦ (hu j).trans (by linarith)
      refine ⟨u, fun j ↦ ?_, rfl, ?_⟩
      · have h1 : ‖u - v‖ ≤ 1 / k := by
          rw [hu', hv', ← map_sub, sub_sub_sub_cancel_right]
          refine ((Pa a).le_of_opNorm_le (hc a).norm_le _).trans ?_
          rw [one_mul, ← dist_eq_norm]
          exact hx
        have h2 := (norm_apply_le_norm_euclidean (u - v) j).trans h1
        change ‖((u j : ℝ) : ℂ) - ((v j : ℝ) : ℂ)‖ ≤ 1 / k
        rw [← Complex.ofReal_sub, Complex.norm_real]
        exact h2
      · simp only [hF, (hc a).real u huρ, hgu, cEval_toCn]
        rfl
    · have hvj : ∀ j, ‖(toCn v : Cn n) j‖ ≤ R / 16 := fun j ↦ by simpa [toCn] using hv j
      obtain ⟨h1, h2⟩ := analyticAt_and_norm_rpow_le_of_near hq0.le (hFa a) hk0 hk32 hvj hw
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hk0.le _))⟩
      have h3 : T a y = (W a v).toReal := by
        simp only [hT]
        rw [indicator_of_mem (show y ∈ {y : M | dist (y : Rn m) a ≤ R / 16} from hya')]
      change (W a v).toReal ≤ _
      rw [← h3]
      exact Finset.single_le_sum (f := fun a ↦ T a y) (fun a _ ↦ hT0 a y) (Finset.mem_univ a)
  refine ⟨S, hSm, hS0, hSi, hSle, fun x y hxy ↦ ?_, fun x x' y hxy hx'y ↦ ?_⟩
  · obtain ⟨a, c, hu, hw⟩ := hlocal y
    obtain ⟨u, hu1, -, hu3⟩ := hu x hxy
    have h1 := (hw (toCn u) fun j ↦ (hu1 j).trans (by linarith)).2
    rwa [hu3, Complex.norm_real, Real.norm_eq_abs] at h1
  · obtain ⟨a, c, hu, hw⟩ := hlocal y
    obtain ⟨u, hu1, hu4, hu3⟩ := hu x hxy
    obtain ⟨u', hu'1, hu'4, hu'3⟩ := hu x' hx'y
    have hrhs : 0 ≤ (k * dist x x') ^ q * S y :=
      mul_nonneg (Real.rpow_nonneg (mul_nonneg hk0.le dist_nonneg) _) (hS0 y)
    rcases eq_or_ne (x : Rn m) x' with hxx | hxx
    · rw [Subtype.val_injective hxx] at hrhs ⊢
      rwa [sub_self, abs_zero, Real.zero_rpow hq0.ne']
    have hd : 0 < dist x x' := dist_pos.2 fun h ↦ hxx (congrArg Subtype.val h)
    set B : ℝ := (S y) ^ q⁻¹
    have hB0 : 0 ≤ B := Real.rpow_nonneg (hS0 y) _
    have hBq : B ^ q = S y := Real.rpow_inv_rpow (hS0 y) hq0.ne'
    have huu : ∀ j, ‖(toCn u' : Cn n) j - toCn u j‖ ≤ dist x x' := by
      intro j
      have h1 : ‖u' - u‖ ≤ dist x x' := by
        rw [hu4, hu'4, ← map_sub, sub_sub_sub_cancel_right]
        refine ((Pa a).le_of_opNorm_le (hc a).norm_le _).trans ?_
        rw [one_mul, ← dist_eq_norm, dist_comm]
        rfl
      have h2 := (norm_apply_le_norm_euclidean (u' - u) j).trans h1
      change ‖((u' j : ℝ) : ℂ) - ((u j : ℝ) : ℂ)‖ ≤ dist x x'
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact h2
    have h1 := norm_sub_le_of_forall_polydisc (F := F a) (u := toCn u) (u' := toCn u')
      (d := dist x x') (δ := 1 / k) (B := B) hd hδ huu fun σ hσ w hww ↦ by
        have h2 : ∀ j, ‖w j - c j‖ ≤ 2 * (1 / k) := by
          intro j
          have h3 := (convex_closedBall (c j) (1 / k)).add_smul_sub_mem
            (mem_closedBall_iff_norm.2 (hu1 j)) (mem_closedBall_iff_norm.2 (hu'1 j)) hσ
          rw [mem_closedBall_iff_norm, Complex.real_smul] at h3
          linarith [norm_sub_le_norm_sub_add_norm_sub (w j)
            (toCn u j + σ * (toCn u' j - toCn u j)) (c j), hww j]
        obtain ⟨h3, h4⟩ := hw w h2
        refine ⟨h3, ?_⟩
        rw [← hBq] at h4
        exact (Real.rpow_le_rpow_iff (norm_nonneg _) hB0 hq0).1 h4
    rw [hu3, hu'3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h1
    have h4 : B * dist x x' / (1 / k) = (k * dist x x') * B := by
      field_simp
    rw [h4] at h1
    refine (Real.rpow_le_rpow (abs_nonneg _) h1 hq0.le).trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg hk0.le dist_nonneg) hB0, hBq]

/-- A polynomial with a uniform Lipschitz bound has a constant majorant. -/
private theorem exists_isMajorant_const (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    {p : MvPolynomial (Fin m) ℝ} {k : ℕ} (hk : 1 ≤ k) {q E V C : ℝ} (hq : 1 ≤ q) (hE1 : 1 ≤ E)
    (hV1 : 1 ≤ V) (hVM : (vol n M).real univ ≤ V) (hC : V * E * V ≤ C)
    (hpoint : ∀ x : M, |polyFun M p x| ≤ E * ∫ x, |polyFun M p x| ∂vol n M ∧
      ∀ x' : M, |polyFun M p x - polyFun M p x'| ≤
        E * (∫ x, |polyFun M p x| ∂vol n M) * dist x x') :
    ∃ S : M → ℝ, IsMajorant n M k q C (polyFun M p) S := by
  have : IsFiniteMeasure (vol n M) := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpc : Continuous fun x : M ↦ |polyFun M p x| :=
    ((contDiff_eval p).continuous.comp continuous_subtypeVal).abs
  have hint : ∀ f : M → ℝ, Continuous f → Integrable f (vol n M) := fun f hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpq : Continuous fun x : M ↦ |polyFun M p x| ^ q := hpc.rpow_const fun _ ↦ Or.inr hq0.le
  have hIq := rpow_integral_le hq (hint _ hpc) (hint _ hpq)
  have hVM' : max 1 ((vol n M).real univ) ≤ V := max_le hV1 hVM
  generalize hI : ∫ x, |polyFun M p x| ∂vol n M = I at hpoint hIq
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg fun _ ↦ abs_nonneg _
  have hE0 : 0 ≤ E := zero_le_one.trans hE1
  have hV0 : 0 ≤ V := zero_le_one.trans hV1
  have hEI : 0 ≤ E * I := mul_nonneg hE0 hI0
  have hJ0 : 0 ≤ ∫ x, |polyFun M p x| ^ q ∂vol n M := integral_nonneg fun _ ↦ by positivity
  refine ⟨fun _ ↦ (E * I) ^ q, measurable_const, fun _ ↦ Real.rpow_nonneg hEI _,
    integrable_const _, ?_, fun x y _ ↦ ?_, fun x x' y _ _ ↦ ?_⟩
  · have hVq : V ≤ V ^ q := Real.self_le_rpow_of_one_le hV1 hq
    have hIq' : I ^ q ≤ V ^ q * ∫ x, |polyFun M p x| ^ q ∂vol n M :=
      hIq.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (le_max_of_le_left zero_le_one) hVM' hq0.le) hJ0)
    rw [integral_const, smul_eq_mul, Real.mul_rpow hE0 hI0]
    calc (vol n M).real univ * (E ^ q * I ^ q)
        ≤ V ^ q * (E ^ q * (V ^ q * ∫ x, |polyFun M p x| ^ q ∂vol n M)) :=
          mul_le_mul (hVM.trans hVq) (mul_le_mul_of_nonneg_left hIq' (by positivity))
            (by positivity) (by positivity)
      _ = (V * E * V) ^ q * ∫ x, |polyFun M p x| ^ q ∂vol n M := by
        rw [Real.mul_rpow (mul_nonneg hV0 hE0) hV0, Real.mul_rpow hV0 hE0]
        ring
      _ ≤ C ^ q * ∫ x, |polyFun M p x| ^ q ∂vol n M := by
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ?_ hC hq0.le) hJ0
        positivity
  · exact Real.rpow_le_rpow (abs_nonneg _) (hpoint x).1 hq0.le
  · have h1 : |polyFun M p x - polyFun M p x'| ≤ k * dist x x' * (E * I) := by
      refine ((hpoint x).2 x').trans ?_
      rw [mul_comm (E * I)]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left dist_nonneg hk1) hEI
    rw [← Real.mul_rpow (mul_nonneg hk0.le dist_nonneg) hEI]
    exact Real.rpow_le_rpow (abs_nonneg _) h1 hq0.le

/-- **Existence of majorants.** The constant depends only on `M`. -/
theorem exists_isMajorant (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ q : ℝ, 1 ≤ q → ∀ f ∈ polySpace M k,
      ∃ S : M → ℝ, IsMajorant n M k q C f S := by
  obtain ⟨ρ, hρ, hρ1, hchart⟩ := exists_complexChart hM hs ha
  obtain ⟨θ, hθ0, hθ1, H1⟩ := exists_setIntegral_tube_chart_le hM hs ha
  obtain ⟨θ', hθ'0, hθ'1, H2⟩ := exists_norm_chart_le hM hs ha
  obtain ⟨C₁, hC₁, Htube⟩ := H1 ρ hρ hρ1 4 (by norm_num)
  obtain ⟨C₂, hC₂, Hbw⟩ := H2 ρ hρ hρ1
  obtain ⟨C₃, Hvol⟩ := exists_lintegral_le_chart m n
  have : IsFiniteMeasure (vol n M) := isFiniteMeasure_vol hM hs
  obtain ⟨V, hV1, hVM⟩ : ∃ V : ℝ, 1 ≤ V ∧ (vol n M).real univ ≤ V :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = θ * ρ := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, R' = θ' * ρ := ⟨_, rfl⟩
  have hR0 : 0 < R := hR ▸ mul_pos hθ0 hρ
  have hR'0 : 0 < R' := hR' ▸ mul_pos hθ'0 hρ
  have hRρ : R ≤ ρ := hR ▸ mul_le_of_le_one_left hρ.le hθ1.le
  have hR'ρ : R' ≤ ρ := hR' ▸ mul_le_of_le_one_left hρ.le hθ'1.le
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = ⌈32 / R⌉₊ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 8 / R' * C₂ ^ k₀ := ⟨_, rfl⟩
  have hL1 : 1 ≤ 8 / R' := by
    rw [le_div_iff₀ hR'0]
    linarith
  have hE1 : 1 ≤ E := hE ▸ one_le_mul_of_one_le_of_one_le hL1 (one_le_pow₀ hC₂)
  -- finitely many charts
  obtain ⟨t, htM, htfin, htc⟩ := finite_cover_balls_of_compact hM (e := R / 16) (by positivity)
  obtain ⟨s, hs'⟩ : ∃ s : Finset (Rn m), s = htfin.toFinset := ⟨_, rfl⟩
  have hsM : ∀ a ∈ s, a ∈ M := fun a ha' ↦ htM (htfin.mem_toFinset.1 (hs' ▸ ha'))
  choose! P g G hG using hchart
  obtain ⟨C, hCs, hCl⟩ : ∃ C : ℝ, V * E * V ≤ C ∧ max 1 (s.card * C₃ * 8 ^ n : ℝ) * C₁ ≤ C :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hC1 : 1 ≤ C := (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hC₁).trans hCl
  refine ⟨C, hC1, fun k hk q hq f hf ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hf
  rw [MvPolynomial.mem_restrictTotalDegree] at hp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x, |polyFun M p x| ∂vol n M := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg fun _ ↦ abs_nonneg _
  by_cases hkk : k < k₀
  · -- small degrees: the majorant is constant
    have hpoint : ∀ x : M, |polyFun M p x| ≤ E * I ∧ ∀ x' : M,
        |polyFun M p x - polyFun M p x'| ≤ E * I * dist x x' := by
      have hCk : C₂ ^ k * I ≤ C₂ ^ k₀ * I :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC₂ hkk.le) hI0
      have hall : ∀ a ∈ M, ∃ (Pa : Rn m →L[ℝ] Rn n) (ga : Rn n → Rn m) (Ga : Cn n → Cn m),
          IsComplexChart M a ρ Pa ga Ga ∧
            ∀ z ∈ polydisc n R', ‖cEval p (Ga z)‖ ≤ C₂ ^ k₀ * I := by
        intro a ha'
        refine ⟨P a, g a, G a, hG a ha', fun z hz ↦ ?_⟩
        have hz' : z ∈ polydisc n (θ' * ρ) := by rwa [← hR']
        have h1 := Hbw _ _ _ _ (hG a ha') k hk p hp z hz'
        rw [← hI] at h1
        exact h1.trans hCk
      have h := abs_eval_le_and_abs_sub_le (p := p) (B := C₂ ^ k₀ * I) hR'0 hR'ρ
        (mul_nonneg (pow_nonneg (zero_le_one.trans hC₂) _) hI0) hall
      intro x
      have h1 : C₂ ^ k₀ * I ≤ E * I := hE ▸ mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hC₂) _) hL1) hI0
      refine ⟨(h x x).1.trans h1, fun x' ↦ (h x x').2.trans_eq ?_⟩
      rw [hE]
      ring
    exact exists_isMajorant_const hM hs hk hq hE1 hV1 hVM
      hCs (hI ▸ hpoint)
  -- large degrees
  push Not at hkk
  have hk32 : 1 / (k : ℝ) ≤ R / 32 := by
    have h1 : 32 / R ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk₀ ▸ hkk)
    rw [div_le_iff₀ hR0] at h1
    rw [div_le_div_iff₀ hk0 (by norm_num)]
    linarith
  refine exists_isMajorant_of_le Hvol hR0 hRρ hC₁ (fun a P g G hc ↦ by
    rw [hR]; exact Htube a P g G hc k hk p hp q hq)
    s P g G (fun a ha' ↦ hG a (hsM a ha')) (fun y hy ↦ ?_) hk hk32 hq
    hCl
  obtain ⟨a, hat, hya⟩ : ∃ a ∈ t, y ∈ ball a (R / 16) := by simpa using htc hy
  exact ⟨a, hs' ▸ htfin.mem_toFinset.2 hat, (mem_ball.1 hya).le⟩

end RealSampling
