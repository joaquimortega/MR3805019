/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.ConvexBody
public import Pluripotential.Equilibrium
public import RealSampling.Convex.Domain
public import RealSampling.Convex.KernelBounds
public import RealSampling.Equilibrium
public import RealSampling.Extremal.Proposition7

/-!
# The theorem of Berman, Boucksom and Witt Nyström on convex domains

The statement `BermanBoucksomWittNystrom` for a smoothly bounded convex domain `Ω` of `ℝⁿ`
(`IsSmoothConvexDomain.bermanBoucksomWittNystrom`), and more generally for the weight `0` and a
measure on `ℝⁿ` whose support is a compact set with interior points and with a continuous extremal
function (`bermanBoucksomWittNystrom_univ`). The general theorem, for all real algebraic varieties,
is in `RealSampling/Variety/Convergence.lean`; the proof here is simpler and does not use it.

The convergence of the Bergman measures is `Pluripotential.tendsto_bergman`, which is stated with
the envelope of the polynomials on `ℂⁿ`. If it is continuous, it belongs to the Lelong class, and by
Siciak's theorem it is the largest function of the class that is nonpositive on the set, so it is
the extremal function of the paper (`extremalReg_eq_polyEnvelope`). The equilibrium measure is read
in the chart `id` of the complexification `ℂⁿ` of `ℝⁿ`, and the kernel on the diagonal is the
Bergman function of the image of the measure in `ℂⁿ`. See `blueprint/M17_ConvexEquilibrium.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace RealSampling

variable {n : ℕ} {L : Set (Rn n)}

/-- The inclusion of `ℝⁿ`, as the set of all its points, in `ℂⁿ`. -/
@[expose] def toCnVal (x : (univ : Set (Rn n))) : Cn n := toCn (x : Rn n)

/-- The complexification of `ℝⁿ` is `ℂⁿ`. -/
theorem complexification_univ : complexification (univ : Set (Rn n)) = univ := by
  refine eq_univ_of_forall fun z p hp ↦ ?_
  have h : p = 0 := MvPolynomial.funext fun y ↦ by
    simpa using hp (WithLp.toLp 2 y) (mem_univ _)
  rw [h, map_zero]

/-- The support of Lebesgue measure on a smoothly bounded convex domain is the closure of the
domain. -/
theorem IsSmoothConvexDomain.support_domainMeasure {Ω : Set (Rn n)} (hΩ : IsSmoothConvexDomain Ω) :
    (domainMeasure Ω).support = Subtype.val ⁻¹' closure Ω := by
  refine (support_domainMeasure_subset Ω).antisymm fun x hx ↦ ?_
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨u, hu, huU⟩ := mem_nhds_subtype _ _ _ |>.1 hU
  obtain ⟨W, hWu, hW, hxW⟩ := _root_.mem_nhds_iff.1 hu
  have h : 0 < domainMeasure Ω (Subtype.val ⁻¹' W) := by
    rw [domainMeasure_preimage hW.measurableSet]
    exact (hW.inter hΩ.isOpen).measure_pos volume (mem_closure_iff.1 hx W hW hxW)
  exact h.trans_le (measure_mono ((preimage_mono hWu).trans huU))

/-- The weight `0` is bounded below. -/
private lemma bddBelow_zero_image (S : Set (Cn n)) : BddBelow ((fun _ : Cn n ↦ (0 : ℝ)) '' S) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩

/-- A continuous envelope of the polynomials that are bounded by `1` on a set with interior points
belongs to the Lelong class. -/
theorem isLelong_polyEnvelope (hi : (interior L).Nonempty)
    (hV : Continuous (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0)) :
    IsLelong (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0) := by
  have hgr : Pluripotential.HasGrowthBound (toCn '' L) fun _ ↦ 0 :=
    Pluripotential.hasGrowthBound_of_interior hi
  refine ⟨hV.upperSemicontinuous,
    Pluripotential.isSubmean_polyEnvelope hgr (bddBelow_zero_image _) hV, ⟨0, ?_⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact Pluripotential.le_polyEnvelope hgr (fun _ _ ↦ le_rfl) z
  · obtain ⟨C, hC⟩ := hgr.hasLogGrowth (bddBelow_zero_image _)
    exact ⟨C, fun z ↦ by simpa [Pluripotential.logWeight] using hC z⟩

/-- **Siciak**: the extremal function of the Lelong class is the envelope of the polynomials, if
this is continuous. -/
theorem extremal_eq_polyEnvelope (hL : IsCompact L) (hi : (interior L).Nonempty)
    (hV : Continuous (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0)) :
    extremal (M := univ) (Subtype.val ⁻¹' L) (fun _ ↦ 0) =
      Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0 := by
  have hgr : Pluripotential.HasGrowthBound (toCn '' L) fun _ ↦ 0 :=
    Pluripotential.hasGrowthBound_of_interior hi
  funext z
  set V := Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0
  refine IsGreatest.csSup_eq ⟨⟨V, ⟨isLelong_polyEnvelope hi hV, fun x hx ↦ ?_⟩, rfl⟩, ?_⟩
  · exact Pluripotential.polyEnvelope_le_of_mem (bddBelow_zero_image _) (mem_image_of_mem _ hx)
  rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
  have hV0 : 0 ≤ V z := Pluripotential.le_polyEnvelope hgr (fun _ _ ↦ le_rfl) z
  obtain ⟨x₀, hx₀⟩ := hi.mono interior_subset
  have h := hu.le_of_bernsteinWalsh hL (Real.one_le_exp (by positivity : 0 ≤ V z / 2)) (z := z)
    (fun k hk p hp B hB ↦ ?_) fun x hx ↦ hu0 ⟨x, mem_univ x⟩ hx
  · rw [Real.log_exp] at h
    beta_reduce
    linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀ hx₀)
  have h := Pluripotential.sq_norm_le_mul_exp_polyEnvelope hgr hk hp (sq_nonneg B) (by
    rintro _ ⟨x, hx, rfl⟩
    rw [mul_zero, Real.exp_zero, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x hx) 2) z
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h.trans_eq ?_)
  rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- The regularized extremal function is the envelope of the polynomials, if this is continuous. -/
theorem extremalReg_eq_polyEnvelope (hL : IsCompact L) (hi : (interior L).Nonempty)
    (hV : Continuous (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0)) :
    extremalReg (M := univ) (Subtype.val ⁻¹' L) (fun _ ↦ 0) =
      Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0 := by
  funext z
  rw [extremalReg, complexification_univ, nhdsWithin_univ, extremal_eq_polyEnvelope hL hi hV]
  exact (hV.tendsto z).limsup_eq

/-- The inclusion of `ℝⁿ`, as a subtype, in `ℂⁿ` is continuous. -/
private lemma continuous_toCnVal : Continuous (toCnVal : ↥(univ : Set (Rn n)) → Cn n) :=
  Pluripotential.continuous_toCn.comp continuous_subtypeVal

/-- The image in `ℂⁿ` of the normalized equilibrium measure is a multiple of the Monge–Ampère
measure of the envelope. -/
theorem IsEquilibriumMeasure.isMongeAmpereLimit (hL : IsCompact L) (hi : (interior L).Nonempty)
    (hV : Continuous (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0))
    {ν : Measure (univ : Set (Rn n))}
    (hν : IsEquilibriumMeasure n univ (Subtype.val ⁻¹' L) (fun _ ↦ 0) ν) :
    Pluripotential.IsMongeAmpereLimit (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0)
      ((ν univ)⁻¹.toReal * (n.factorial / Real.pi ^ n))
      (((ν univ)⁻¹ • ν).map toCnVal) := by
  have hchart : IsRegularChart (complexification (univ : Set (Rn n))) univ id id :=
    { isOpen := isOpen_univ
      differentiableOn := differentiableOn_id
      injective_fderiv := fun w _ ↦ by rw [fderiv_id]; exact Function.injective_id
      exists_isOpen := ⟨univ, isOpen_univ, by rw [complexification_univ, image_id, inter_univ]⟩
      continuousOn := continuousOn_id
      leftInvOn := fun _ _ ↦ rfl }
  intro u hu ha hl f hf hfc
  have h := (hν.isMongeAmpere univ id id hchart univ u isOpen_univ subset_rfl
    (fun j ↦ ⟨(hu j).contDiff.contDiffOn, fun z _ ↦ (hu j).posSemidef z⟩) (fun z _ ↦ ha z)
    (fun z _ ↦ by rw [extremalReg_eq_polyEnvelope hL hi hV]; exact hl z) f hf hfc
    (subset_univ _)).const_mul (ν univ)⁻¹.toReal
  have hset : {x : (univ : Set (Rn n)) | toCn x ∈ id '' (univ : Set (Cn n))} = univ := by
    simp
  beta_reduce at h
  rw [hset, setIntegral_univ] at h
  rw [integral_map continuous_toCnVal.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_smul_measure, smul_eq_mul]
  refine h.congr fun j ↦ ?_
  rw [mul_assoc, ← integral_const_mul (n.factorial / Real.pi ^ n : ℝ)]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun z ↦ ?_))
  exact mul_left_comm _ _ _

variable {μ : Measure (univ : Set (Rn n))}

/-- The real polynomial with the real parts of the coefficients. -/
private noncomputable abbrev reCoeff (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℝ :=
  coeffPart Complex.reCLM.toLinearMap.toAddMonoidHom p

/-- The real polynomial with the imaginary parts of the coefficients. -/
private noncomputable abbrev imCoeff (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℝ :=
  coeffPart Complex.imCLM.toLinearMap.toAddMonoidHom p

/-- The function `reCoeff p` is in `H_k` if the degree of `p` is at most `k`. -/
private lemma reCoeff_mem {k : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ k) :
    polyFun univ (reCoeff p) ∈ polySpace (univ : Set (Rn n)) k :=
  mem_polySpace_iff.2 ⟨_, (totalDegree_coeffPart_le _ p).trans hp, rfl⟩

/-- The function `imCoeff p` is in `H_k` if the degree of `p` is at most `k`. -/
private lemma imCoeff_mem {k : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ k) :
    polyFun univ (imCoeff p) ∈ polySpace (univ : Set (Rn n)) k :=
  mem_polySpace_iff.2 ⟨_, (totalDegree_coeffPart_le _ p).trans hp, rfl⟩

/-- At a real point, `|p|²` is the sum of the squares of `reCoeff p` and `imCoeff p`. -/
private lemma sq_norm_polyEval_toCn (p : MvPolynomial (Fin n) ℂ) (x : (univ : Set (Rn n))) :
    ‖Pluripotential.polyEval p (toCnVal x)‖ ^ 2 =
      polyFun univ (reCoeff p) x ^ 2 + polyFun univ (imCoeff p) x ^ 2 := by
  rw [polyFun_apply, polyFun_apply, eval_coeffPart, eval_coeffPart, Complex.sq_norm,
    Complex.normSq_apply, ← sq, ← sq]
  rfl

/-- `|p|²` is continuous on `ℂⁿ`. -/
private lemma continuous_sq_norm (p : MvPolynomial (Fin n) ℂ) :
    Continuous fun z : Cn n ↦ ‖Pluripotential.polyEval p z‖ ^ 2 :=
  (Pluripotential.continuous_polyEval p).norm.pow 2

/-- The density of the weight `0` is `|p|²`. -/
private lemma sq_norm_mul_exp_zero (p : MvPolynomial (Fin n) ℂ) (k : ℕ) (z : Cn n) :
    ‖Pluripotential.polyEval p z‖ ^ 2 * Real.exp (-(k * (0 : ℝ))) =
      ‖Pluripotential.polyEval p z‖ ^ 2 := by simp

/-- The space `H_k` in `L²(μ)`, without the weight in the measure. -/
private lemma IsWeightedMeasure.isL2Space_zero (hμ : IsWeightedMeasure univ μ fun _ ↦ 0) (k : ℕ) :
    IsL2Space (polySpace (univ : Set (Rn n)) k) μ := by
  simpa only [weightedMeasure_zero] using hμ.isL2Space k 0

/-- The integral of `|p|²` for the image of `μ` in `ℂⁿ`. -/
private lemma integral_sq_norm_map (hμ : IsWeightedMeasure univ μ fun _ ↦ 0)
    (p : MvPolynomial (Fin n) ℂ) :
    ∫ z, ‖Pluripotential.polyEval p z‖ ^ 2 ∂μ.map toCnVal =
      (∫ x, polyFun univ (reCoeff p) x ^ 2 ∂μ) + ∫ x, polyFun univ (imCoeff p) x ^ 2 ∂μ := by
  have hL := hμ.isL2Space_zero p.totalDegree
  rw [integral_map continuous_toCnVal.measurable.aemeasurable
    (continuous_sq_norm p).aestronglyMeasurable]
  simp only [sq_norm_polyEval_toCn]
  exact integral_add (hL.memLp _ (reCoeff_mem le_rfl)).integrable_sq
    (hL.memLp _ (imCoeff_mem le_rfl)).integrable_sq

/-- The image in `ℂⁿ` of a weighted measure on `ℝⁿ` with weight `0` is admissible. -/
theorem IsWeightedMeasure.isAdmissible_map (hμ : IsWeightedMeasure univ μ fun _ ↦ 0) (k : ℕ) :
    Pluripotential.IsAdmissible (μ.map toCnVal) (fun _ ↦ 0) k := by
  refine ⟨fun p _ ↦ ?_, fun p hp h0 ↦ ?_⟩
  · simp only [sq_norm_mul_exp_zero]
    have hL := hμ.isL2Space_zero p.totalDegree
    rw [integrable_map_measure (continuous_sq_norm p).aestronglyMeasurable
      continuous_toCnVal.measurable.aemeasurable]
    exact ((hL.memLp _ (reCoeff_mem le_rfl)).integrable_sq.add
      (hL.memLp _ (imCoeff_mem le_rfl)).integrable_sq).congr
        (Eventually.of_forall fun x ↦ (sq_norm_polyEval_toCn p x).symm)
  · simp only [sq_norm_mul_exp_zero]
    rw [integral_sq_norm_map hμ]
    have hL := hμ.isL2Space_zero k
    have hinj : ∀ q : MvPolynomial (Fin n) ℝ, polyFun univ q = 0 → q = 0 := fun q hq ↦
      MvPolynomial.funext fun y ↦ by
        simpa [polyFun_apply] using congrFun hq ⟨WithLp.toLp 2 y, mem_univ _⟩
    have h1 : reCoeff p ≠ 0 ∨ imCoeff p ≠ 0 := by
      by_contra! h
      refine h0 (MvPolynomial.ext _ _ fun d ↦ Complex.ext ?_ ?_)
      · simpa [reCoeff, coeff_coeffPart] using congrArg (fun q ↦ q.coeff d) h.1
      · simpa [imCoeff, coeff_coeffPart] using congrArg (fun q ↦ q.coeff d) h.2
    rcases h1 with h | h
    · exact add_pos_of_pos_of_nonneg
        (hL.integral_sq_pos (reCoeff_mem hp) fun h' ↦ h (hinj _ h'))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _)
        (hL.integral_sq_pos (imCoeff_mem hp) fun h' ↦ h (hinj _ h'))

variable {K : ℕ → ↥(univ : Set (Rn n)) → ↥(univ : Set (Rn n)) → ℝ}

/-- The kernels for the weight `0`, without the weight in the measure. -/
private lemma IsPolyKernel.isKernel_zero (hK : IsPolyKernel univ μ (fun _ ↦ 0) K) (k : ℕ) :
    IsKernel (polySpace univ k) μ (K k) := by
  simpa only [weightedMeasure_zero] using hK k

/-- The Bernstein–Markov property for the image of the measure in `ℂⁿ`. -/
theorem BernsteinMarkov.hasBernsteinMarkov_map (hBM : BernsteinMarkov μ (fun _ ↦ 0) K)
    (hμ : IsWeightedMeasure univ μ fun _ ↦ 0) (hK : IsPolyKernel univ μ (fun _ ↦ 0) K)
    (hs : μ.support = Subtype.val ⁻¹' L) :
    Pluripotential.HasBernsteinMarkov (μ.map toCnVal) (toCn '' L) fun _ ↦ 0 := by
  intro ε hε
  obtain ⟨C, hC⟩ := hBM ε hε
  refine ⟨C, fun k _ p hp ↦ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hKk := hK.isKernel_zero k
  have hL := hμ.isL2Space_zero k
  have h := hC k ⟨x, mem_univ x⟩ (hs ▸ hx)
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  have key : ∀ f ∈ polySpace (univ : Set (Rn n)) k, f ⟨x, mem_univ x⟩ ^ 2 ≤
      C * Real.exp (ε * k) * ∫ y, f y ^ 2 ∂μ := fun f hf ↦
    (hKk.sq_le hL hf _).trans
      (mul_le_mul_of_nonneg_right h (integral_nonneg fun _ ↦ sq_nonneg _))
  simp only [sq_norm_mul_exp_zero]
  rw [integral_sq_norm_map hμ, mul_add]
  exact (sq_norm_polyEval_toCn p ⟨x, mem_univ x⟩).trans_le
    (add_le_add (key _ (reCoeff_mem hp)) (key _ (imCoeff_mem hp)))

/-- The reproducing kernel on the diagonal is the Bergman function of the image of the measure in
`ℂⁿ`. -/
theorem IsPolyKernel.diag_eq_bergmanFun (hK : IsPolyKernel univ μ (fun _ ↦ 0) K)
    (hμ : IsWeightedMeasure univ μ fun _ ↦ 0) {k : ℕ}
    {e : Pluripotential.Idx n k → MvPolynomial (Fin n) ℂ}
    (he : Pluripotential.IsPolyONB (μ.map toCnVal) (fun _ ↦ 0) k e)
    (x : (univ : Set (Rn n))) :
    K k x x = Pluripotential.bergmanFun (fun _ ↦ 0) k e (toCnVal x) := by
  have hKk := hK.isKernel_zero k
  have hL := hμ.isL2Space_zero k
  have hadm := hμ.isAdmissible_map k
  refine le_antisymm ?_ (he.bergmanFun_le hadm (hKk.diag_nonneg x) fun p hp ↦ ?_)
  · obtain ⟨q, hq, hqK⟩ := mem_polySpace_iff.1 (hKk.mem x)
    have hdeg : (MvPolynomial.map (algebraMap ℝ ℂ) q).totalDegree ≤ k :=
      (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hq
    have hreal (y : (univ : Set (Rn n))) :
        ‖Pluripotential.polyEval (MvPolynomial.map (algebraMap ℝ ℂ) q) (toCnVal y)‖ ^ 2 =
          K k x y ^ 2 := by
      have h : Pluripotential.polyEval (MvPolynomial.map (algebraMap ℝ ℂ) q) (toCnVal y) =
          (polyFun univ q y : ℂ) :=
        (MvPolynomial.map_eval (algebraMap ℝ ℂ) (fun i ↦ (y : Rn n) i) q).symm
      rw [h, hqK, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h := he.sq_norm_le hadm hdeg (toCnVal x)
    simp only [sq_norm_mul_exp_zero] at h
    rw [integral_map continuous_toCnVal.measurable.aemeasurable
      (continuous_sq_norm _).aestronglyMeasurable] at h
    simp only [hreal] at h
    rw [← hKk.diag_eq x] at h
    rcases (hKk.diag_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0]
      exact Pluripotential.bergmanFun_nonneg _ _ _ _
    · rw [sq] at h
      exact le_of_mul_le_mul_right h h0
  · simp only [sq_norm_mul_exp_zero]
    rw [integral_sq_norm_map hμ, sq_norm_polyEval_toCn, mul_add]
    exact add_le_add (hKk.sq_le hL (reCoeff_mem hp) x) (hKk.sq_le hL (imCoeff_mem hp) x)

/-- The set of real points of `ℂⁿ` is measurable. -/
private lemma measurableSet_range_toCn : MeasurableSet (range (toCn : Rn n → Cn n)) := by
  have h : range (toCn : Rn n → Cn n) = {z | toCn (Pluripotential.reCn z) = z} := by
    refine Subset.antisymm ?_ fun z hz ↦ ⟨_, hz⟩
    rintro _ ⟨x, rfl⟩
    exact congrArg toCn (Pluripotential.reCn_toCn x)
  rw [h]
  exact (isClosed_eq (Pluripotential.continuous_toCn.comp Pluripotential.reCn.continuous)
    continuous_id).measurableSet

/-- A function of `C_c(ℝⁿ)` is the restriction of a function of `C_c(ℂⁿ)`. -/
private lemma exists_extension_toCn {f : ↥(univ : Set (Rn n)) → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    ∃ F : Cn n → ℝ, Continuous F ∧ HasCompactSupport F ∧
      ∀ x : (univ : Set (Rn n)), F (toCnVal x) = f x := by
  have hre : Continuous fun z : Cn n ↦ (⟨Pluripotential.reCn z, mem_univ _⟩ :
      ↥(univ : Set (Rn n))) :=
    Pluripotential.reCn.continuous.subtype_mk _
  refine ⟨fun z ↦ f ⟨Pluripotential.reCn z, mem_univ _⟩ * max 0 (1 - ‖Pluripotential.imCn z‖),
    (hf.comp hre).mul (by fun_prop), ?_, fun x ↦ ?_⟩
  · refine HasCompactSupport.intro ((hfc.isCompact.prod (isCompact_closedBall (0 : Rn n) 1)).image
      (f := fun q : ↥(univ : Set (Rn n)) × Rn n ↦ toCnVal q.1 + Complex.I • toCn q.2)
      ((continuous_toCnVal.comp continuous_fst).add
        ((Pluripotential.continuous_toCn.comp continuous_snd).const_smul Complex.I))) fun z hz ↦ ?_
    by_contra h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    refine hz ⟨(⟨Pluripotential.reCn z, mem_univ _⟩, Pluripotential.imCn z),
      ⟨subset_tsupport _ h1, ?_⟩, Pluripotential.toCn_reCn_add_I_smul z⟩
    rw [mem_closedBall_zero_iff]
    by_contra h3
    exact h2 (max_eq_left (by linarith [not_le.1 h3]))
  · have h1 : Pluripotential.reCn (toCnVal x) = x := Pluripotential.reCn_toCn _
    have h2 : Pluripotential.imCn (toCnVal x) = 0 := Pluripotential.imCn_toCn _
    simp [h1, h2]

/-- If the support of a weighted measure on `ℝⁿ` is `L`, then `L` is compact. -/
private lemma IsWeightedMeasure.isCompact_of_support_eq (hμ : IsWeightedMeasure univ μ fun _ ↦ 0)
    (hs : μ.support = Subtype.val ⁻¹' L) : IsCompact L := by
  obtain ⟨S, hS, hS0⟩ := hμ.exists_isCompact
  have h := (hS.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed hS.isClosed (mem_ae_iff.2 hS0))).image continuous_subtypeVal
  rwa [hs, Subtype.image_preimage_coe, univ_inter] at h

/-- **Theorem of Berman, Boucksom and Witt Nyström** on `ℝⁿ` for the weight `0` and a measure whose
support is a compact set with interior points and with a continuous extremal function. -/
theorem bermanBoucksomWittNystrom_univ (hi : (interior L).Nonempty)
    (hV : Continuous (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0))
    (hs : μ.support = Subtype.val ⁻¹' L) :
    BermanBoucksomWittNystrom n univ μ (fun _ ↦ 0) K := by
  intro _ hμ hK hBM ν hν f hf hfc
  have hL := hμ.isCompact_of_support_eq hs
  have hto : Continuous (toCnVal : ↥(univ : Set (Rn n)) → Cn n) := continuous_toCnVal
  have hto' : Continuous (toCn : Rn n → Cn n) := Pluripotential.continuous_toCn
  have := hμ.isFiniteMeasure
  have := hν.isFiniteMeasure
  have : NeZero ν := ⟨hν.ne_zero⟩
  rw [hs] at hν
  have : IsProbabilityMeasure (((ν univ)⁻¹ • ν).map toCnVal) :=
    (Measure.isProbabilityMeasure_map_iff hto.measurable.aemeasurable).2 inferInstance
  choose e he using fun k ↦ (hμ.isAdmissible_map k).exists_isPolyONB
  obtain ⟨F, hF, hFc, hFf⟩ := exists_extension_toCn hf hfc
  have h0 : (μ.map toCnVal) (toCn '' L)ᶜ = 0 := by
    rw [Measure.map_apply hto.measurable (hL.image hto').measurableSet.compl]
    refine measure_mono_null (t := μ.supportᶜ) (fun x hx h ↦ hx ?_) Measure.measure_compl_support
    rw [hs] at h
    exact mem_image_of_mem _ h
  have hr : (((ν univ)⁻¹ • ν).map toCnVal)
      (range (toCn : Rn n → Cn n))ᶜ = 0 := by
    rw [Measure.map_apply hto.measurable measurableSet_range_toCn.compl]
    refine measure_mono_null (t := ∅) (fun x hx ↦ hx (mem_range_self _)) measure_empty
  have h := Pluripotential.tendsto_bergman (hL.image hto') (image_subset_range _ _) h0
    continuous_const (Pluripotential.hasGrowthBound_of_interior hi) hV
    (hBM.hasBernsteinMarkov_map hμ hK hs) (fun k _ ↦ he k) hr
    (hν.isMongeAmpereLimit hL hi hV) hF hFc
  rw [integral_map hto.measurable.aemeasurable hF.aestronglyMeasurable] at h
  simp only [hFf] at h
  refine h.congr fun k ↦ ?_
  have hB : Continuous (Pluripotential.bergmanFun (fun _ ↦ 0) k (e k)) :=
    Pluripotential.continuous_bergmanFun continuous_const k (e k)
  have hm := integral_map (μ := μ) hto.measurable.aemeasurable
    (f := fun z ↦ F z * Pluripotential.bergmanFun (fun _ ↦ 0) k (e k) z)
    (hF.mul hB).aestronglyMeasurable
  rw [hm, Pluripotential.card_idx, dimPoly_univ, add_comm n k, weightedMeasure_zero]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  beta_reduce
  rw [hFf, hK.diag_eq_bergmanFun hμ (he k)]

/-- **Theorem of Berman, Boucksom and Witt Nyström** for Lebesgue measure on a smoothly bounded
convex domain. -/
theorem IsSmoothConvexDomain.bermanBoucksomWittNystrom {Ω : Set (Rn n)}
    (hΩ : IsSmoothConvexDomain Ω) :
    BermanBoucksomWittNystrom n univ (domainMeasure Ω) (fun _ ↦ 0) K := by
  have hi : (interior (closure Ω)).Nonempty :=
    hΩ.nonempty.mono (interior_maximal subset_closure hΩ.isOpen)
  exact bermanBoucksomWittNystrom_univ hi
    (Pluripotential.continuous_polyEnvelope_convex hΩ.convex.closure hi) hΩ.support_domainMeasure

end RealSampling
