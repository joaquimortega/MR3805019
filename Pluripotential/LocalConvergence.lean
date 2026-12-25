/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Local
public import Pluripotential.Piola
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Local convergence of Monge–Ampère measures

An increasing and a decreasing sequence of smooth plurisubharmonic functions on a ball, with the
same limit almost everywhere, have Monge–Ampère measures with the same limit. The proof uses the
energy of functions that are equal to a fixed function outside a compact set, and no Bedford–Taylor
theory.
See `blueprint/M18_Varieties.md`, section 8.1.

The steps, for functions on `ℂⁿ` that differ in a compact set:

* `energy a b = ∫₀¹ ∫ (b - a) ma(a + τ (b - a)) dτ` is additive on triangles (`energy_add`): the
  form `χ ↦ ∫ χ ma(u)` is closed, because `χ ↦ tr (adj H(u) H(χ))` is symmetric.
* `(n + 1)⁻¹ ∫ (b - a) ma(a) ≤ energy a b ≤ ∫ (b - a) ma(a)` for `a ≤ b` (`le_energy`,
  `energy_le`).
* If `q + f` and `q - f` are plurisubharmonic and `a ≤ b`, then
  `|∫ f ma(b) - ∫ f ma(a)| ≤ energy (a + q) (b + q)` (`abs_integral_sub_le_energy`).

Hence `∫ f ma(v j)` is a Cauchy sequence, and `∫ f ma(w i)` has the same limit
(`exists_tendsto_of_eqOn_compl`). Functions on a ball are extended to `ℂⁿ` by a regularized maximum
with a quadratic function (`glue`).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

/-! ### The derivative of the Monge–Ampère density -/

/-- The derivative of `maDensity` at `w` in the direction `φ`. -/
private noncomputable def linMA (w φ : Cn n → ℝ) (z : Cn n) : ℝ :=
  n.factorial / Real.pi ^ n * ((complexHessian w z).adjugate * complexHessian φ z).trace.re

/-- A smooth function is `C²` at every point. -/
private lemma contDiffAt_two {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (z : Cn n) :
    ContDiffAt ℝ 2 u z :=
  hu.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)

/-- The complex Hessian of a smooth function is a continuous matrix function. -/
private lemma continuous_complexHessian {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous (complexHessian u) :=
  continuous_matrix fun i j ↦ (contDiff_complexHessian_apply hu i j).continuous

/-- The linearized density is continuous. -/
private lemma continuous_linMA {w φ : Cn n → ℝ} (hw : ContDiff ℝ ∞ w) (hφ : ContDiff ℝ ∞ φ) :
    Continuous (linMA w φ) :=
  continuous_const.mul (Complex.continuous_re.comp
    ((continuous_complexHessian hw).matrix_adjugate.matrix_mul
      (continuous_complexHessian hφ)).matrix_trace)

/-- The density of a smooth function is continuous. -/
private lemma continuous_maDensity {w : Cn n → ℝ} (hw : ContDiff ℝ ∞ w) :
    Continuous (maDensity w) :=
  continuous_const.mul
    (Complex.continuous_re.comp (contDiff_det_complexHessian hw).continuous)

/-- The product of a continuous function of compact support and a continuous function is
integrable. -/
private lemma integrable_mul {χ h : Cn n → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hh : Continuous h) : Integrable fun z ↦ χ z * h z :=
  (hχ.mul hh).integrable_of_hasCompactSupport hc.mul_right

/-- The complex Hessian on an affine plane of functions. -/
private lemma complexHessian_plane {a X Y : Cn n → ℝ} (ha : ContDiff ℝ ∞ a) (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (x y : ℝ) (z : Cn n) :
    complexHessian (fun w ↦ a w + x * X w + y * Y w) z =
      complexHessian a z + (x : ℂ) • complexHessian X z + (y : ℂ) • complexHessian Y z := by
  have h1 : ContDiff ℝ ∞ fun w ↦ x * X w := contDiff_const.mul hX
  have h2 : ContDiff ℝ ∞ fun w ↦ y * Y w := contDiff_const.mul hY
  rw [complexHessian_add (contDiffAt_two (ha.add h1) z) (contDiffAt_two h2 z),
    complexHessian_add (contDiffAt_two ha z) (contDiffAt_two h1 z), complexHessian_const_mul,
    complexHessian_const_mul]

section Det

open scoped Matrix.Norms.Operator

/-- The derivative of the determinant on an affine plane of matrices. -/
private lemma hasFDerivAt_det_plane (A B C : Matrix (Fin n) (Fin n) ℂ) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (A + (p.1 : ℂ) • B + (p.2 : ℂ) • C).det.re)
      ((((A + (p.1 : ℂ) • B + (p.2 : ℂ) • C).adjugate * B).trace.re) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (((A + (p.1 : ℂ) • B + (p.2 : ℂ) • C).adjugate * C).trace.re) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let L : ℝ × ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight B + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight C
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ A + (p.1 : ℂ) • B + (p.2 : ℂ) • C) L p := by
    have h : (fun p : ℝ × ℝ ↦ A + (p.1 : ℂ) • B + (p.2 : ℂ) • C) = fun p ↦ A + L p := by
      funext p
      simp [L, add_assoc]
    rw [h]
    exact L.hasFDerivAt.const_add A
  have h2 := Complex.reCLM.hasFDerivAt.comp p
    (((Matrix.differentiable_det (𝕜 := ℂ) _).hasFDerivAt.restrictScalars ℝ).comp p h1)
  have h3 (v : ℝ × ℝ) : (Complex.reCLM ∘L ((fderiv ℂ Matrix.det
      (A + (p.1 : ℂ) • B + (p.2 : ℂ) • C)).restrictScalars ℝ ∘L L)) v =
        ((A + (p.1 : ℂ) • B + (p.2 : ℂ) • C).adjugate * L v).trace.re :=
    congrArg Complex.re (Matrix.fderiv_det_apply_adjugate _ (L v))
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ (h3 v).trans ?_)
  simp [L, Matrix.mul_add, mul_comm]

end Det

/-- Differentiation under the integral sign of `∫ χ ma(a + x X + y Y)`. -/
private lemma hasFDerivAt_integral_maDensity {a X Y χ : Cn n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ ∫ z, χ z * maDensity (fun w ↦ a w + p.1 * X w + p.2 * Y w) z)
      ((∫ z, χ z * linMA (fun w ↦ a w + p.1 * X w + p.2 * Y w) X z) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ z, χ z * linMA (fun w ↦ a w + p.1 * X w + p.2 * Y w) Y z) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  set F : ℝ × ℝ → Cn n → ℝ := fun p z ↦ χ z * maDensity (fun w ↦ a w + p.1 * X w + p.2 * Y w) z
    with hF
  have hFs : ContDiff ℝ 1 F.uncurry := by
    have hd : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × Cn n ↦ (complexHessian a q.2 +
        (q.1.1 : ℂ) • complexHessian X q.2 + (q.1.2 : ℂ) • complexHessian Y q.2).det := by
      simp only [Matrix.det_apply]
      refine ContDiff.sum fun σ _ ↦ (contDiff_prod fun i _ ↦ ?_).const_smul _
      have e {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin n) :
          ContDiff ℝ ∞ fun q : (ℝ × ℝ) × Cn n ↦ complexHessian u q.2 i j :=
        (contDiff_complexHessian_apply hu i j).comp contDiff_snd
      have e1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × Cn n ↦ (q.1.1 : ℂ) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
      have e2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × Cn n ↦ (q.1.2 : ℂ) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
      exact ((e ha _ _).add (e1.mul (e hX _ _))).add (e2.mul (e hY _ _))
    have h : F.uncurry = fun q : (ℝ × ℝ) × Cn n ↦ χ q.2 * (n.factorial / Real.pi ^ n *
        (complexHessian a q.2 + (q.1.1 : ℂ) • complexHessian X q.2 +
          (q.1.2 : ℂ) • complexHessian Y q.2).det.re) := by
      funext q
      simp only [Function.uncurry, hF, maDensity, complexHessian_plane ha hX hY]
    rw [h]
    exact ((hχ.comp contDiff_snd).mul (contDiff_const.mul
      (Complex.reCLM.contDiff.comp hd))).of_le (WithTop.coe_le_coe.2 le_top)
  have hsupp (h : Cn n → ℝ) : ∫ z, χ z * h z = ∫ z in tsupport χ, χ z * h z := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hw : ContDiff ℝ ∞ fun w ↦ a w + p.1 * X w + p.2 * Y w :=
    (ha.add (contDiff_const.mul hX)).add (contDiff_const.mul hY)
  have key := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F) (x₀ := p) univ_mem
    hc.isCompact hc.isCompact.measure_ne_top Subset.rfl hFs.contDiffOn
  have hfd (z : Cn n) : fderiv ℝ (fun p ↦ F p z) p =
      (χ z * linMA (fun w ↦ a w + p.1 * X w + p.2 * Y w) X z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (χ z * linMA (fun w ↦ a w + p.1 * X w + p.2 * Y w) Y z) •
        ContinuousLinearMap.snd ℝ ℝ ℝ := by
    have h := ((hasFDerivAt_det_plane (complexHessian a z) (complexHessian X z)
      (complexHessian Y z) p).const_mul (n.factorial / Real.pi ^ n)).const_mul (χ z)
    simp only [hF, maDensity, linMA, complexHessian_plane ha hX hY]
    rw [h.fderiv]
    simp only [smul_add, smul_smul]
  simp only [hfd] at key
  rw [integral_add, integral_smul_const, integral_smul_const, ← hsupp, ← hsupp] at key
  · simpa only [hF, hsupp (maDensity _)] using key
  · exact ((integrable_mul hχ.continuous hc (continuous_linMA hw hX)).smul_const _).integrableOn
  · exact ((integrable_mul hχ.continuous hc (continuous_linMA hw hY)).smul_const _).integrableOn

/-- The linearized operator is symmetric. -/
private lemma integral_mul_linMA_comm {w f g : Cn n → ℝ} (hw : ContDiff ℝ ∞ w)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ z, f z * linMA w g z = ∫ z, g z * linMA w f z := by
  have h {f g : Cn n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (hc : ∀ z ∉ tsupport f ∩ tsupport g, (f z : ℂ) = 0 ∨ complexHessian g z = 0)
      (hK : IsCompact (tsupport f ∩ tsupport g)) :
      ∫ z, f z * linMA w g z = n.factorial / Real.pi ^ n *
        (∫ z, (f z : ℂ) * ((complexHessian w z).adjugate * complexHessian g z).trace).re := by
    have hi : Integrable fun z ↦
        (f z : ℂ) * ((complexHessian w z).adjugate * complexHessian g z).trace :=
      ((Complex.continuous_ofReal.comp hf.continuous).mul
        ((continuous_complexHessian hw).matrix_adjugate.matrix_mul
          (continuous_complexHessian hg)).matrix_trace).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hK fun z hz ↦ by rcases hc z hz with h | h <;> simp [h])
    have e := integral_re hi
    simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul] at e
    rw [← e, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [linMA]
    ring
  have hz (f g : Cn n → ℝ) (z : Cn n) (hz : z ∉ tsupport f ∩ tsupport g) :
      (f z : ℂ) = 0 ∨ complexHessian g z = 0 := by
    by_cases hf : z ∈ tsupport f
    · exact .inr (complexHessian_eq_zero_of_notMem_tsupport fun hg ↦ hz ⟨hf, hg⟩)
    · exact .inl (by rw [image_eq_zero_of_notMem_tsupport hf, Complex.ofReal_zero])
  rw [h hf hg (hz f g) (hgc.isCompact.inter_left (isClosed_tsupport f)),
    h hg hf (hz g f) (hgc.isCompact.inter_right (isClosed_tsupport f)),
    integral_mul_trace_adjugate hw hf hg hgc]

/-- The energy `∫₀¹ ∫ (b - a) ma(a + τ (b - a)) dτ` of the segment from `a` to `b`. -/
private noncomputable def energy (a b : Cn n → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, ∫ z, (b z - a z) * maDensity (fun w ↦ a w + τ * (b w - a w)) z

/-- The energy is additive on triangles: the form `χ ↦ ∫ χ ma(u)` is closed. -/
private lemma energy_add {a b c : Cn n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (hab : HasCompactSupport fun z ↦ b z - a z)
    (hac : HasCompactSupport fun z ↦ c z - a z) : energy a b + energy b c = energy a c := by
  set X : Cn n → ℝ := fun z ↦ b z - a z with hXd
  set Y : Cn n → ℝ := fun z ↦ c z - a z with hYd
  have hX : ContDiff ℝ ∞ X := hb.sub ha
  have hY : ContDiff ℝ ∞ Y := hc.sub ha
  set u : ℝ × ℝ → Cn n → ℝ := fun p w ↦ a w + p.1 * X w + p.2 * Y w with hu
  have hus (p : ℝ × ℝ) : ContDiff ℝ ∞ (u p) :=
    (ha.add (contDiff_const.mul hX)).add (contDiff_const.mul hY)
  set η : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    (∫ z, X z * maDensity (u p) z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (∫ z, Y z * maDensity (u p) z) • ContinuousLinearMap.snd ℝ ℝ ℝ with hη
  have hηd (p : ℝ × ℝ) : HasFDerivWithinAt η _ univ p :=
    (((hasFDerivAt_integral_maDensity ha hX hY hX hab p).smul_const
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).add ((hasFDerivAt_integral_maDensity ha hX hY hY hac
        p).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).hasFDerivWithinAt
  have h := convex_univ.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
    (a := (0, 0)) (b := (1, 0)) (c := (0, 1)) (fun p _ ↦ hηd p) (fun p _ x _ y _ ↦ by
      have := integral_mul_linMA_comm (hus p) hX hY hac
      simp only [hu] at this
      simp [this]
      ring) (mem_univ _) (mem_univ _) (mem_univ _)
  have hηv (p v : ℝ × ℝ) : η p v = v.1 * (∫ z, X z * maDensity (u p) z) +
      v.2 * ∫ z, Y z * maDensity (u p) z := by
    simp [hη, mul_comm]
  simp only [curveIntegral_segment, AffineMap.lineMap_apply_module', hηv,
    sub_zero, zero_sub, one_mul, zero_mul, add_zero, zero_add, neg_one_mul,
    Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, mul_neg] at h
  have e1 (t : ℝ) : (fun w ↦ a w + t * (b w - a w)) = u (t, 0) := by
    funext w
    simp only [hu, hXd]
    ring
  have e2 (t : ℝ) : (fun w ↦ b w + t * (c w - b w)) = u (-t + 1, t) := by
    funext w
    simp only [hu, hXd, hYd]
    ring
  have e3 (t : ℝ) : (fun w ↦ a w + t * (c w - a w)) = u (0, t) := by
    funext w
    simp only [hu, hYd]
    ring
  have e4 (p : ℝ × ℝ) : -(∫ z, X z * maDensity (u p) z) + ∫ z, Y z * maDensity (u p) z =
      ∫ z, (c z - b z) * maDensity (u p) z := by
    rw [neg_add_eq_sub, ← integral_sub
      (integrable_mul hY.continuous hac (continuous_maDensity (hus p)))
      (integrable_mul hX.continuous hab (continuous_maDensity (hus p)))]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hXd, hYd]
    ring
  simp only [energy, e1, e2, e3]
  simpa only [e4] using h

/-- The derivative of `∫ χ ma(a + τ X)` in `τ`. -/
private lemma hasDerivAt_integral_maDensity {a X χ : Cn n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hX : ContDiff ℝ ∞ X) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ∫ z, χ z * maDensity (fun w ↦ a w + τ * X w) z)
      (∫ z, χ z * linMA (fun w ↦ a w + τ * X w) X z) τ := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (τ, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ 0)
  have h := (hasFDerivAt_integral_maDensity ha hX hX hχ hc (τ, 0)).comp_hasDerivAt τ h1
  simpa [Function.comp_def] using h

/-! ### Positivity -/

/-- The complex Hessian at a minimum is positive semidefinite. -/
private lemma posSemidef_complexHessian_of_le {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) {z : Cn n}
    (h : ∀ y, u z ≤ u y) : (complexHessian u z).PosSemidef := by
  have hD : Differentiable ℝ u := hu.differentiable (by simp)
  have hD2 : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  have key (v : Cn n) : 0 ≤ fderiv ℝ (fderiv ℝ u) z v v := by
    have hl (t : ℝ) : HasDerivAt (fun s : ℝ ↦ z + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add z
    have d0 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ u (z + s • v)) (fderiv ℝ u (z + t • v) v) t :=
      (hD _).hasFDerivAt.comp_hasDerivAt t (hl t)
    have d1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (z + s • v) v)
        (fderiv ℝ (fderiv ℝ u) (z + (0 : ℝ) • v) v v) 0 := by
      simpa using ((hD2 _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl 0)).clm_apply
        (hasDerivAt_const (0 : ℝ) v)
    have := TauCeti.deriv_deriv_nonneg_of_isLocalMin (d0 0).continuousAt
      (.of_forall fun s ↦ by simpa using h (z + s • v))
    rwa [show deriv (fun s : ℝ ↦ u (z + s • v)) = fun t ↦ fderiv ℝ u (z + t • v) v from
      funext fun t ↦ (d0 t).deriv, d1.deriv, zero_smul, add_zero] at this
  exact (posSemidef_complexHessian_iff (contDiffAt_two hu z)).2 fun v ↦ add_nonneg (key _) (key _)

/-- `R ‖z - c‖² + f` is plurisubharmonic if the second derivative of `f` is at most `2 R`. -/
private lemma isSmoothPsh_sq_norm_add {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f) {R : ℝ}
    (hR : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ 2 * R) (c : Cn n) :
    IsSmoothPsh fun z ↦ R * ‖z - c‖ ^ 2 + f z := by
  have hs : ContDiff ℝ ∞ fun z : Cn n ↦ R * ‖z - c‖ ^ 2 :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℂ)
  refine ⟨hs.add hf, fun z ↦ (posSemidef_complexHessian_iff
    (contDiffAt_two (hs.add hf) z)).2 fun v ↦ ?_⟩
  have h1 : fderiv ℝ (fun z : Cn n ↦ R * ‖z - c‖ ^ 2) = fun z ↦ (2 * R) • innerSL ℝ (z - c) := by
    funext z
    have h := (((hasFDerivAt_id z).sub_const c).norm_sq).const_mul R
    refine h.fderiv.trans ?_
    ext v
    simp
    ring
  have h2 : fderiv ℝ (fderiv ℝ (fun z : Cn n ↦ R * ‖z - c‖ ^ 2)) z =
      (2 * R) • (innerSL ℝ : Cn n →L[ℝ] Cn n →L[ℝ] ℝ) := by
    rw [h1]
    exact (((innerSL ℝ : Cn n →L[ℝ] Cn n →L[ℝ] ℝ).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const c)).const_smul (2 * R)).fderiv
  have h3 (v : Cn n) : 0 ≤ fderiv ℝ (fderiv ℝ fun z ↦ R * ‖z - c‖ ^ 2 + f z) z v v := by
    have h := TauCeti.fderiv_fderiv_add (𝕜 := ℝ) (contDiffAt_two hs z) (contDiffAt_two hf z)
    have e : ((fun z : Cn n ↦ R * ‖z - c‖ ^ 2) + f) = fun z ↦ R * ‖z - c‖ ^ 2 + f z := rfl
    rw [e] at h
    rw [h, h2]
    have h4 := (fderiv ℝ (fderiv ℝ f) z).le_opNorm₂ v v
    have h5 := mul_le_mul_of_nonneg_right (hR z) (mul_nonneg (norm_nonneg v) (norm_nonneg v))
    have h6 := neg_le_of_abs_le (Real.norm_eq_abs _ ▸ h4)
    have h7 : (innerSL ℝ : Cn n →L[ℝ] Cn n →L[ℝ] ℝ) v v = ‖v‖ * ‖v‖ :=
      real_inner_self_eq_norm_mul_norm v
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [h7]
    linarith
  exact add_nonneg (h3 _) (h3 _)

/-- For a test function `f` there is a plurisubharmonic `q` such that `q + f` and `q - f` are
plurisubharmonic. -/
private lemma exists_isSmoothPsh_add_sub {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ∃ q : Cn n → ℝ, IsSmoothPsh q ∧
      (IsSmoothPsh fun z ↦ q z + f z) ∧ IsSmoothPsh fun z ↦ q z - f z := by
  obtain ⟨M, hM⟩ := (hf.fderiv_right (m := ∞) le_rfl).fderiv_right (m := ∞) le_rfl
    |>.continuous.bounded_above_of_compact_support ((hc.fderiv ℝ).fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨fun z ↦ M / 2 * ‖z - 0‖ ^ 2 + 0, isSmoothPsh_sq_norm_add contDiff_const
    (fun z ↦ ?_) 0, ?_, ?_⟩
  · have h0 : fderiv ℝ (fderiv ℝ fun _ : Cn n ↦ (0 : ℝ)) z = 0 := by simp
    rw [h0]
    exact ((norm_zero (E := Cn n →L[ℝ] Cn n →L[ℝ] ℝ)).trans_le hM0).trans_eq (by ring)
  · simpa only [add_zero] using isSmoothPsh_sq_norm_add hf (R := M / 2)
      (fun z ↦ (hM z).trans_eq (by ring)) 0
  · have h (z : Cn n) : ‖fderiv ℝ (fderiv ℝ fun z ↦ -f z) z‖ ≤ 2 * (M / 2) := by
      have : (fderiv ℝ fun z ↦ -f z) = fun z ↦ -fderiv ℝ f z := funext fun z ↦ fderiv_fun_neg
      rw [this, fderiv_fun_neg]
      exact ((norm_neg (fderiv ℝ (fderiv ℝ f) z)).trans_le (hM z)).trans_eq (by ring)
    simpa only [add_zero, sub_eq_add_neg] using isSmoothPsh_sq_norm_add hf.neg (R := M / 2) h 0

/-- The linearized density is additive in the direction. -/
private lemma linMA_add {w φ ψ : Cn n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (a : ℝ)
    (z : Cn n) : linMA w (fun y ↦ φ y + a * ψ y) z = linMA w φ z + a * linMA w ψ z := by
  rw [linMA, complexHessian_add (contDiffAt_two hφ z)
    (contDiffAt_two (contDiff_const.mul hψ) z), complexHessian_const_mul, Matrix.mul_add,
    Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul]
  simp only [linMA]
  ring

/-- The linearized density is nonnegative in a direction with positive semidefinite Hessian. -/
private lemma linMA_nonneg {w φ : Cn n → ℝ} {z : Cn n} (hw : (complexHessian w z).PosSemidef)
    (hφ : (complexHessian φ z).PosSemidef) : 0 ≤ linMA w φ z :=
  mul_nonneg (by positivity) (re_trace_adjugate_mul_nonneg hw hφ)

/-- `∫ χ tr (adj H(w) H(χ)) ≤ 0` for `w` plurisubharmonic: `∫ tr (adj H(w) H(χ²)) = 0`, and
`H(χ²) - 2 χ H(χ) ≥ 0`. -/
private lemma integral_mul_linMA_self_nonpos {w χ : Cn n → ℝ} (hw : IsSmoothPsh w)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) : ∫ z, χ z * linMA w χ z ≤ 0 := by
  have hχ2 : ContDiff ℝ ∞ fun z ↦ χ z ^ 2 := hχ.pow 2
  have hc2 : HasCompactSupport fun z ↦ χ z ^ 2 := hc.comp_left (g := fun x ↦ x ^ 2) (by simp)
  have h0 : ∫ z, linMA w (fun y ↦ χ y ^ 2) z = 0 := by
    have h := integral_mul_linMA_comm hw.contDiff (contDiff_const (c := (1 : ℝ))) hχ2 hc2
    have h1 (z : Cn n) : linMA w (fun _ ↦ 1) z = 0 := by
      have : complexHessian (fun _ : Cn n ↦ (1 : ℝ)) z = 0 := by
        have h := complexHessian_const_mul 0 (u := fun _ : Cn n ↦ (1 : ℝ)) (z := z)
        have h' := complexHessian_add_const (fun _ : Cn n ↦ 0 * (1 : ℝ)) 1 z
        simp only [zero_mul, zero_add, Complex.ofReal_zero, zero_smul] at h h'
        rw [h', h]
      simp [linMA, this]
    simpa only [one_mul, h1, mul_zero, integral_zero] using h
  have hpt (z : Cn n) : χ z * linMA w χ z ≤ 2⁻¹ * linMA w (fun y ↦ χ y ^ 2) z := by
    have h := linMA_nonneg (hw.posSemidef z) (posSemidef_complexHessian_of_le (z := z)
      (hχ2.add ((contDiff_const (c := -(2 * χ z))).mul hχ))
      (fun y ↦ by linarith [sq_nonneg (χ y - χ z)]))
    rw [linMA_add hχ2 hχ] at h
    linarith
  have hi : Integrable (linMA w fun y ↦ χ y ^ 2) :=
    (continuous_linMA hw.contDiff hχ2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc2.isCompact fun z hz ↦ by
        simp [linMA, complexHessian_eq_zero_of_notMem_tsupport hz])
  refine (integral_mono (integrable_mul hχ.continuous hc (continuous_linMA hw.contDiff hχ))
    (hi.const_mul 2⁻¹) hpt).trans_eq ?_
  rw [integral_const_mul, h0, mul_zero]

/-! ### Estimates of the energy -/

/-- The functions on the segment between two plurisubharmonic functions. -/
private lemma isSmoothPsh_segment {a b : Cn n → ℝ} (ha : IsSmoothPsh a) (hb : IsSmoothPsh b)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : IsSmoothPsh fun w ↦ a w + τ * (b w - a w) := by
  have e : (fun w ↦ a w + τ * (b w - a w)) = fun w ↦ (1 - τ) * a w + τ * b w := by
    funext w
    ring
  rw [e]
  exact ha.combo hb (sub_nonneg.2 hτ.2) hτ.1

/-- The integrand of the energy is continuous in the parameter. -/
private lemma continuous_energy_integrand {a b χ : Cn n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    Continuous fun τ : ℝ ↦ ∫ z, χ z * maDensity (fun w ↦ a w + τ * (b w - a w)) z :=
  continuous_iff_continuousAt.2 fun τ ↦
    (hasDerivAt_integral_maDensity ha (hb.sub ha) hχ hc τ).continuousAt

/-- Upper estimate of the energy. -/
private lemma energy_le {a b : Cn n → ℝ} (ha : IsSmoothPsh a) (hb : IsSmoothPsh b)
    (hc : HasCompactSupport fun z ↦ b z - a z) :
    energy a b ≤ ∫ z, (b z - a z) * maDensity a z := by
  have hX : ContDiff ℝ ∞ fun z ↦ b z - a z := hb.contDiff.sub ha.contDiff
  have hd := hasDerivAt_integral_maDensity ha.contDiff hX hX hc
  have hcont := continuous_energy_integrand ha.contDiff hb.contDiff hX hc
  have hanti : AntitoneOn (fun τ : ℝ ↦ ∫ z, (b z - a z) *
      maDensity (fun w ↦ a w + τ * (b w - a w)) z) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont.continuousOn
      (fun τ _ ↦ (hd τ).differentiableAt.differentiableWithinAt) fun τ hτ ↦ ?_
    rw [(hd τ).deriv]
    exact integral_mul_linMA_self_nonpos
      (isSmoothPsh_segment ha hb (interior_subset hτ)) hX hc
  have h := intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
    (intervalIntegrable_const (μ := volume) (c := ∫ z, (b z - a z) * maDensity a z)) fun τ hτ ↦ by
      simpa using hanti (left_mem_Icc.2 zero_le_one) hτ hτ.1
  simpa [energy] using h

/-- Lower estimate of the energy. -/
private lemma le_energy {a b : Cn n → ℝ} (ha : IsSmoothPsh a) (hb : IsSmoothPsh b)
    (hab : ∀ z, a z ≤ b z) (hc : HasCompactSupport fun z ↦ b z - a z) :
    (∫ z, (b z - a z) * maDensity a z) / (n + 1) ≤ energy a b := by
  have hX : ContDiff ℝ ∞ fun z ↦ b z - a z := hb.contDiff.sub ha.contDiff
  have hcont := continuous_energy_integrand ha.contDiff hb.contDiff hX hc
  have hpt (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (z : Cn n) : (1 - τ) ^ n * maDensity a z ≤
      maDensity (fun w ↦ a w + τ * (b w - a w)) z := by
    have e : (fun w ↦ a w + τ * (b w - a w)) = fun w ↦ (1 - τ) * a w + τ * b w := by
      funext w
      ring
    have h1 : (((1 - τ : ℝ) : ℂ) • complexHessian a z).PosSemidef :=
      (ha.posSemidef z).smul (by exact_mod_cast sub_nonneg.2 hτ.2)
    have h2 : ((τ : ℂ) • complexHessian b z).PosSemidef :=
      (hb.posSemidef z).smul (by exact_mod_cast hτ.1)
    have h := (Complex.le_def.1 (h1.det_le_det_add h2)).1
    rw [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at h
    rw [e, maDensity, maDensity, complexHessian_add
      (contDiffAt_two (contDiff_const.mul ha.contDiff) z)
      (contDiffAt_two (contDiff_const.mul hb.contDiff) z), complexHessian_const_mul,
      complexHessian_const_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hI : ∫ τ in (0 : ℝ)..1, (1 - τ) ^ n * ∫ z, (b z - a z) * maDensity a z =
      (∫ z, (b z - a z) * maDensity a z) / (n + 1) := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ n) 1]
    simp [integral_pow]
    ring
  rw [← hI]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous _).intervalIntegrable 0 1) (hcont.intervalIntegrable 0 1)
    fun τ hτ ↦ ?_
  rw [← integral_const_mul]
  refine integral_mono ((integrable_mul hX.continuous hc
    (continuous_maDensity ha.contDiff)).const_mul _) (integrable_mul hX.continuous hc
      (continuous_maDensity (isSmoothPsh_segment ha hb hτ).contDiff)) fun z ↦ ?_
  have := mul_le_mul_of_nonneg_left (hpt τ hτ z) (sub_nonneg.2 (hab z))
  linarith

/-- The linearized density in the direction `f` is at most the density of `w + q`, if `q + f` and
`q - f` are plurisubharmonic. -/
private lemma abs_linMA_le {w q f : Cn n → ℝ} (hw : IsSmoothPsh w) (hq : IsSmoothPsh q)
    (hf : ContDiff ℝ ∞ f) (h1 : IsSmoothPsh fun z ↦ q z + f z)
    (h2 : IsSmoothPsh fun z ↦ q z - f z) (z : Cn n) :
    |linMA w f z| ≤ maDensity (fun y ↦ w y + q y) z := by
  have e1 := linMA_nonneg (hw.posSemidef z) (h1.posSemidef z)
  have e2 := linMA_nonneg (hw.posSemidef z) (h2.posSemidef z)
  have e3 : linMA w q z ≤ maDensity (fun y ↦ w y + q y) z := by
    rw [linMA, maDensity, complexHessian_add (contDiffAt_two hw.contDiff z)
      (contDiffAt_two hq.contDiff z)]
    exact mul_le_mul_of_nonneg_left
      (trace_adjugate_mul_le_det_add (hw.posSemidef z) (hq.posSemidef z)) (by positivity)
  have e4 := linMA_add (w := w) hq.contDiff hf 1 z
  have e5 := linMA_add (w := w) hq.contDiff hf (-1) z
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at e4 e5
  rw [abs_le]
  constructor <;> linarith

/-- The difference of the densities, tested with `f`, is at most the energy between `a + q` and
`b + q`. -/
private lemma abs_integral_sub_le_energy {a b q f : Cn n → ℝ} (ha : IsSmoothPsh a)
    (hb : IsSmoothPsh b) (hab : ∀ z, a z ≤ b z) (hc : HasCompactSupport fun z ↦ b z - a z)
    (hq : IsSmoothPsh q) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (h1 : IsSmoothPsh fun z ↦ q z + f z) (h2 : IsSmoothPsh fun z ↦ q z - f z) :
    |(∫ z, f z * maDensity b z) - ∫ z, f z * maDensity a z| ≤
      energy (fun z ↦ a z + q z) fun z ↦ b z + q z := by
  have hX : ContDiff ℝ ∞ fun z ↦ b z - a z := hb.contDiff.sub ha.contDiff
  have haq : ContDiff ℝ ∞ fun z ↦ a z + q z := ha.contDiff.add hq.contDiff
  have hbq : ContDiff ℝ ∞ fun z ↦ b z + q z := hb.contDiff.add hq.contDiff
  have hd := hasDerivAt_integral_maDensity ha.contDiff hX hf hfc
  have hcont := continuous_energy_integrand haq hbq hX hc
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := fun τ : ℝ ↦ (∫ z, f z * maDensity (fun w ↦ a w + τ * (b w - a w)) z) -
      ∫ z, f z * maDensity a z)
    (B := fun t ↦ ∫ τ in (0 : ℝ)..t, ∫ z, (b z - a z) *
      maDensity (fun w ↦ a w + q w + τ * (b w + q w - (a w + q w))) z)
    (fun τ _ ↦ ((hd τ).sub_const _).continuousAt.continuousWithinAt)
    (fun τ _ ↦ ((hd τ).sub_const _).hasDerivWithinAt) (by simp)
    (fun τ ↦ (hcont.integral_hasStrictDerivAt 0 τ).hasDerivAt) (fun τ hτ ↦ ?_)
    (right_mem_Icc.2 zero_le_one)
  · simpa [energy] using key
  have hw := isSmoothPsh_segment ha hb (Ico_subset_Icc_self hτ)
  rw [integral_mul_linMA_comm hw.contDiff hf hX hc]
  have hwq : ContDiff ℝ ∞ fun w ↦ a w + q w + τ * (b w + q w - (a w + q w)) :=
    haq.add (contDiff_const.mul (hbq.sub haq))
  refine norm_integral_le_of_norm_le (integrable_mul hX.continuous hc
    (continuous_maDensity hwq)) (.of_forall fun z ↦ ?_)
  have e : (fun w ↦ a w + q w + τ * (b w + q w - (a w + q w))) =
      fun w ↦ a w + τ * (b w - a w) + q w := by
    funext w
    ring
  rw [e, norm_mul, Real.norm_of_nonneg (sub_nonneg.2 (hab z)), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_linMA_le hw hq hf h1 h2 z) (sub_nonneg.2 (hab z))

/-! ### Sequences of plurisubharmonic functions on `ℂⁿ` -/

/-- For an increasing sequence with increments bounded by a function of compact support the energies
are small. -/
private lemma exists_energy_le {a : ℕ → Cn n → ℝ} (ha : ∀ j, IsSmoothPsh (a j))
    (hm : ∀ z, Monotone fun j ↦ a j z) (hc : ∀ i j, HasCompactSupport fun z ↦ a i z - a j z)
    {D : Cn n → ℝ} (hD : Continuous D) (hDc : HasCompactSupport D)
    (haD : ∀ j z, a j z - a 0 z ≤ D z) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ j l, j ≤ l → energy (a j) (a l) ≤ δ j := by
  have hadd (j l : ℕ) : energy (a 0) (a j) + energy (a j) (a l) = energy (a 0) (a l) :=
    energy_add (ha 0).contDiff (ha j).contDiff (ha l).contDiff (hc j 0) (hc l 0)
  have hpos {j l : ℕ} (hjl : j ≤ l) : 0 ≤ energy (a j) (a l) := by
    refine le_trans (div_nonneg (integral_nonneg fun z ↦ ?_) (by positivity))
      (le_energy (ha j) (ha l) (fun z ↦ hm z hjl) (hc l j))
    exact mul_nonneg (sub_nonneg.2 (hm z hjl)) ((ha j).maDensity_nonneg z)
  have hmono : Monotone fun j ↦ energy (a 0) (a j) := fun j l hjl ↦ by
    linarith [hadd j l, hpos hjl]
  have hbdd : BddAbove (range fun j ↦ energy (a 0) (a j)) := by
    refine ⟨∫ z, D z * maDensity (a 0) z, ?_⟩
    rintro _ ⟨j, rfl⟩
    refine (energy_le (ha 0) (ha j) (hc j 0)).trans (integral_mono
      (integrable_mul ((ha j).contDiff.continuous.sub (ha 0).contDiff.continuous) (hc j 0)
        (ha 0).continuous_maDensity) (integrable_mul hD hDc (ha 0).continuous_maDensity)
      fun z ↦ mul_le_mul_of_nonneg_right (haD j z) ((ha 0).maDensity_nonneg z))
  refine ⟨fun j ↦ (⨆ j, energy (a 0) (a j)) - energy (a 0) (a j), ?_, fun j l _ ↦ ?_⟩
  · simpa using (tendsto_atTop_ciSup hmono hbdd).const_sub (⨆ j, energy (a 0) (a j))
  · linarith [hadd j l, le_ciSup hbdd l]

/-- The sum of two plurisubharmonic functions. -/
private lemma isSmoothPsh_add {u v : Cn n → ℝ} (hu : IsSmoothPsh u) (hv : IsSmoothPsh v) :
    IsSmoothPsh fun z ↦ u z + v z := by
  simpa only [one_mul] using hu.combo hv zero_le_one zero_le_one

/-- A diagonal argument for real sequences. -/
private lemma tendsto_of_abs_sub_le {a b δ : ℕ → ℝ} {e : ℕ → ℕ → ℝ} {I C : ℝ}
    (ha : Tendsto a atTop (𝓝 I)) (hδ : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, Tendsto (e j) atTop (𝓝 0))
    (h : ∀ j i, j ≤ i → |b i - a j| ≤ e j i + C * δ j) : Tendsto b atTop (𝓝 I) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have h1 : Tendsto (fun j ↦ C * δ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul C
  obtain ⟨j, hj1, hj2⟩ := ((h1.eventually_lt_const (half_pos (half_pos hε))).and
    (Metric.tendsto_nhds.1 ha _ (half_pos (half_pos hε)))).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((he j).eventually_lt_const (half_pos hε))
  refine ⟨max j N, fun i hi ↦ ?_⟩
  have h2 := h j i ((le_max_left j N).trans hi)
  have h3 := hN i ((le_max_right j N).trans hi)
  have h4 := abs_sub_le (b i) (a j) I
  rw [Real.dist_eq] at hj2 ⊢
  linarith

/-- The integrals of `w i - v i` against a fixed density tend to `0`, by dominated convergence. -/
private lemma tendsto_integral_sub_mul {v w : ℕ → Cn n → ℝ} (hv : ∀ j, Continuous (v j))
    (hw : ∀ j, Continuous (w j)) (hvm : ∀ z, Monotone fun j ↦ v j z)
    (hwm : ∀ z, Antitone fun j ↦ w j z) (hle : ∀ i z, v i z ≤ w i z)
    (hc : HasCompactSupport fun z ↦ w 0 z - v 0 z)
    (hlim : ∀ᵐ z : Cn n, Tendsto (fun j ↦ w j z - v j z) atTop (𝓝 0))
    {u : Cn n → ℝ} (hu : IsSmoothPsh u) :
    Tendsto (fun i ↦ ∫ z, (w i z - v i z) * maDensity u z) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun i z ↦ (w i z - v i z) * maDensity u z) (f := fun _ ↦ 0)
    (fun z ↦ (w 0 z - v 0 z) * maDensity u z)
    (fun i ↦ (((hw i).sub (hv i)).mul hu.continuous_maDensity).aestronglyMeasurable)
    (integrable_mul ((hw 0).sub (hv 0)) hc hu.continuous_maDensity)
    (fun i ↦ .of_forall fun z ↦ ?_) ?_
  · simpa only [integral_zero] using h
  · rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 (hle i z)) (hu.maDensity_nonneg z))]
    exact mul_le_mul_of_nonneg_right (sub_le_sub (hwm z (Nat.zero_le i)) (hvm z (Nat.zero_le i)))
      (hu.maDensity_nonneg z)
  · filter_upwards [hlim] with z hz
    simpa only [zero_mul] using hz.mul_const (maDensity u z)

/-- The theorem for functions on `ℂⁿ` that are equal outside a compact set. -/
private theorem exists_tendsto_of_eqOn_compl {v w : ℕ → Cn n → ℝ} (hv : ∀ j, IsSmoothPsh (v j))
    (hw : ∀ j, IsSmoothPsh (w j)) (hvm : ∀ z, Monotone fun j ↦ v j z)
    (hwm : ∀ z, Antitone fun j ↦ w j z) (hle : ∀ i j z, v j z ≤ w i z) {K : Set (Cn n)}
    (hK : IsCompact K) (hvw : ∀ i j, ∀ z ∉ K, v j z = w i z)
    (hlim : ∀ᵐ z : Cn n, Tendsto (fun j ↦ w j z - v j z) atTop (𝓝 0))
    {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ I : ℝ, Tendsto (fun j ↦ ∫ z, f z * maDensity (v j) z) atTop (𝓝 I) ∧
      Tendsto (fun j ↦ ∫ z, f z * maDensity (w j) z) atTop (𝓝 I) := by
  obtain ⟨q, hq, hq1, hq2⟩ := exists_isSmoothPsh_add_sub hf hfc
  have ha (j : ℕ) : IsSmoothPsh fun z ↦ v j z + q z := isSmoothPsh_add (hv j) hq
  have hvv (i j : ℕ) : HasCompactSupport fun z ↦ v i z - v j z :=
    HasCompactSupport.intro hK fun z hz ↦ by rw [hvw 0 i z hz, hvw 0 j z hz, sub_self]
  have hwv (i j : ℕ) : HasCompactSupport fun z ↦ w i z - v j z :=
    HasCompactSupport.intro hK fun z hz ↦ by rw [hvw i j z hz, sub_self]
  have hcv (j : ℕ) : Continuous (v j) := (hv j).contDiff.continuous
  have hcw (j : ℕ) : Continuous (w j) := (hw j).contDiff.continuous
  obtain ⟨δ, hδ, hE⟩ := exists_energy_le (D := fun z ↦ w 0 z - v 0 z) ha
    (fun z i j hij ↦ add_le_add_left (hvm z hij) _)
    (fun i j ↦ by simpa only [add_sub_add_right_eq_sub] using hvv i j)
    ((hcw 0).sub (hcv 0)) (hwv 0 0)
    (fun j z ↦ by simpa only [add_sub_add_right_eq_sub] using sub_le_sub_right (hle 0 j z) _)
  -- the functions `v j`
  obtain ⟨I, hI⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0'
    (s := fun j ↦ ∫ z, f z * maDensity (v j) z) δ (fun j l hjl ↦ (abs_sub_comm _ _).trans_le
      ((abs_integral_sub_le_energy (hv j) (hv l) (fun z ↦ hvm z hjl) (hvv l j) hq hf hfc hq1
        hq2).trans (hE j l hjl))) hδ)
  -- the functions `w i` against a fixed `v j`
  refine ⟨I, hI, tendsto_of_abs_sub_le (C := n + 1) hI hδ (fun j ↦ tendsto_integral_sub_mul hcv
    hcw hvm hwm (fun i ↦ hle i i) (hwv 0 0) hlim (ha j)) fun j i hji ↦ ?_⟩
  refine (abs_integral_sub_le_energy (hv j) (hw i) (hle i j) (hwv i j) hq hf hfc hq1 hq2).trans
    ((energy_le (ha j) (isSmoothPsh_add (hw i) hq)
      (by simpa only [add_sub_add_right_eq_sub] using hwv i j)).trans ?_)
  have h := (le_energy (ha j) (ha i) (fun z ↦ add_le_add_left (hvm z hji) _)
    (by simpa only [add_sub_add_right_eq_sub] using hvv i j)).trans (hE j i hji)
  rw [div_le_iff₀ (by positivity)] at h
  simp only [add_sub_add_right_eq_sub] at h ⊢
  have hs : ∫ z, (w i z - v j z) * maDensity (fun y ↦ v j y + q y) z =
      (∫ z, (w i z - v i z) * maDensity (fun y ↦ v j y + q y) z) +
        ∫ z, (v i z - v j z) * maDensity (fun y ↦ v j y + q y) z := by
    rw [← integral_add
      (integrable_mul (χ := fun z ↦ w i z - v i z) ((hcw i).sub (hcv i)) (hwv i i)
        (ha j).continuous_maDensity)
      (integrable_mul (χ := fun z ↦ v i z - v j z) ((hcv i).sub (hcv j)) (hvv i j)
        (ha j).continuous_maDensity)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    ring
  rw [hs]
  linarith

/-! ### Gluing -/

/-- The regularized maximum of `u` and `g` in the ball of radius `ρ`, continued by `g`. -/
private noncomputable def glue (θ : ℝ → ℝ) (g : Cn n → ℝ) (z₀ : Cn n) (ρ : ℝ) (u : Cn n → ℝ)
    (z : Cn n) : ℝ := open scoped Classical in if z ∈ ball z₀ ρ then g z + θ (u z - g z) else g z

/-- The glued function in the ball. -/
private lemma glue_of_mem (θ : ℝ → ℝ) (g u : Cn n → ℝ) {z₀ z : Cn n} {ρ : ℝ}
    (h : z ∈ ball z₀ ρ) : glue θ g z₀ ρ u z = g z + θ (u z - g z) := ite_eq_left h

/-- The glued function outside the ball. -/
private lemma glue_of_notMem (θ : ℝ → ℝ) (g u : Cn n → ℝ) {z₀ z : Cn n} {ρ : ℝ}
    (h : z ∉ ball z₀ ρ) : glue θ g z₀ ρ u z = g z := ite_eq_right h

/-- The glued function is `g` where `u ≤ g - 1`. -/
private lemma glue_eq_right {θ : ℝ → ℝ} (hl : ∀ s ≤ -1, θ s = 0) {g u : Cn n → ℝ} {z₀ z : Cn n}
    {ρ : ℝ} (h : z ∈ ball z₀ ρ → u z - g z ≤ -1) : glue θ g z₀ ρ u z = g z := by
  by_cases hz : z ∈ ball z₀ ρ
  · rw [glue_of_mem θ g u hz, hl _ (h hz), add_zero]
  · exact glue_of_notMem θ g u hz

/-- The glued function is smooth and plurisubharmonic. -/
private lemma isSmoothPsh_glue {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : ∀ s, 0 ≤ deriv θ s)
    (h1 : ∀ s, deriv θ s ≤ 1) (h2 : ∀ s, 0 ≤ deriv (deriv θ) s) (hl : ∀ s ≤ -1, θ s = 0)
    {g : Cn n → ℝ} (hg : IsSmoothPsh g) {z₀ : Cn n} {ρ' ρ r : ℝ} (hρ' : ρ' < ρ) (hρ : ρ < r)
    {u : Cn n → ℝ} (hu : IsSmoothPshOn u (ball z₀ r))
    (hug : ∀ z ∈ ball z₀ r, ρ' ≤ dist z z₀ → u z - g z ≤ -1) :
    IsSmoothPsh (glue θ g z₀ ρ u) := by
  obtain ⟨V, hV, hVu⟩ := hu.exists_isSmoothPsh_eqOn hρ
  have hm := hg.regularizedMax hV hθ h0 h1 h2
  have hloc (z : Cn n) : glue θ g z₀ ρ u =ᶠ[𝓝 z] (fun z ↦ g z + θ (V z - g z)) ∨
      glue θ g z₀ ρ u =ᶠ[𝓝 z] g := by
    rcases lt_or_ge (dist z z₀) ρ with h | h
    · left
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 h)] with y hy
      rw [glue_of_mem θ g u hy, hVu hy]
    · right
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        (hρ'.trans_le h)] with y hy
      exact glue_eq_right hl fun hyb ↦ hug y (ball_subset_ball hρ.le hyb) (le_of_lt hy)
  refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_, fun z ↦ ?_⟩
  · rcases hloc z with h | h
    · exact hm.contDiff.contDiffAt.congr_of_eventuallyEq h
    · exact hg.contDiff.contDiffAt.congr_of_eventuallyEq h
  · rcases hloc z with h | h
    · rw [complexHessian_congr h]
      exact hm.posSemidef z
    · rw [complexHessian_congr h]
      exact hg.posSemidef z

/-- The glued function is monotone in `u`, with Lipschitz constant `1`. -/
private lemma glue_sub_glue {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : ∀ s, 0 ≤ deriv θ s)
    (h1 : ∀ s, deriv θ s ≤ 1) (g : Cn n → ℝ) (z₀ : Cn n) (ρ : ℝ) {u v : Cn n → ℝ} {z : Cn n}
    (h : z ∈ ball z₀ ρ → u z ≤ v z) : 0 ≤ glue θ g z₀ ρ v z - glue θ g z₀ ρ u z ∧
      (z ∈ ball z₀ ρ → glue θ g z₀ ρ v z - glue θ g z₀ ρ u z ≤ v z - u z) := by
  have hd : Differentiable ℝ θ := hθ.differentiable (by simp)
  by_cases hz : z ∈ ball z₀ ρ
  · have hs : u z - g z ≤ v z - g z := sub_le_sub_right (h hz) _
    have e1 := monotone_of_deriv_nonneg hd h0 hs
    have e2 := image_sub_le_mul_sub_of_deriv_le hd h1 hs
    rw [glue_of_mem θ g v hz, glue_of_mem θ g u hz]
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  · simp [glue_of_notMem, hz]

/-- Gluing does not change the density where `u ≥ g + 1`. -/
private lemma integral_mul_maDensity_glue {θ : ℝ → ℝ} (hr : ∀ s, 1 ≤ s → θ s = s)
    {f g u : Cn n → ℝ} {z₀ : Cn n} {ρ₁ ρ : ℝ} (hρ : ρ₁ ≤ ρ) (hf : tsupport f ⊆ ball z₀ ρ₁)
    (h : ∀ z ∈ ball z₀ ρ₁, 1 ≤ u z - g z) :
    ∫ z, f z * maDensity (glue θ g z₀ ρ u) z = ∫ z, f z * maDensity u z := by
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ tsupport f
  · have : glue θ g z₀ ρ u =ᶠ[𝓝 z] u := by
      filter_upwards [isOpen_ball.mem_nhds (hf hz)] with y hy
      rw [glue_of_mem θ g u (ball_subset_ball hρ hy), hr _ (h y hy), add_sub_cancel]
    simp only [maDensity_congr this]
  · simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-- A quadratic function that is below `-B - 1` for `‖z - z₀‖ ≤ ρ₁` and above `B + 1` for
`‖z - z₀‖ ≥ ρ₂`. -/
private lemma exists_isSmoothPsh_barrier (z₀ : Cn n) {B ρ₁ ρ₂ : ℝ} (hB : 0 ≤ B) (h1 : 0 < ρ₁)
    (h12 : ρ₁ < ρ₂) : ∃ g : Cn n → ℝ, IsSmoothPsh g ∧ (∀ z, dist z z₀ < ρ₁ → g z ≤ -B - 1) ∧
      ∀ z, ρ₂ ≤ dist z z₀ → B + 1 ≤ g z := by
  have hd : 0 < ρ₂ ^ 2 - ρ₁ ^ 2 := by nlinarith
  set A := (2 * B + 2) / (ρ₂ ^ 2 - ρ₁ ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hAe : A * ρ₂ ^ 2 - A * ρ₁ ^ 2 = 2 * B + 2 := by
    rw [← mul_sub, hA, div_mul_cancel₀ _ hd.ne']
  refine ⟨fun z ↦ A * ‖z - z₀‖ ^ 2 + (-B - 1 - A * ρ₁ ^ 2),
    isSmoothPsh_sq_norm_add contDiff_const (fun z ↦ ?_) z₀, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h0 : fderiv ℝ (fderiv ℝ fun _ : Cn n ↦ -B - 1 - A * ρ₁ ^ 2) z = 0 := by simp
    rw [h0]
    exact (norm_zero (E := Cn n →L[ℝ] Cn n →L[ℝ] ℝ)).trans_le (by positivity)
  · rw [dist_eq_norm] at hz
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le 2) hA0
    linarith
  · rw [dist_eq_norm] at hz
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h1.trans h12).le hz 2) hA0
    linarith

/-- **Local convergence of Monge–Ampère measures.** On a ball let `v j` be an increasing and `w i` a
decreasing sequence of smooth plurisubharmonic functions, `v j ≤ w i`, uniformly bounded, with
`w j - v j → 0` almost everywhere. Then their Monge–Ampère measures converge to the same limit. -/
theorem exists_tendsto_integral_maDensity {z₀ : Cn n} {r : ℝ} {v w : ℕ → Cn n → ℝ}
    (hv : ∀ j, IsSmoothPshOn (v j) (ball z₀ r)) (hw : ∀ j, IsSmoothPshOn (w j) (ball z₀ r))
    (hvm : ∀ z ∈ ball z₀ r, Monotone fun j ↦ v j z)
    (hwm : ∀ z ∈ ball z₀ r, Antitone fun j ↦ w j z)
    (hle : ∀ i j, ∀ z ∈ ball z₀ r, v j z ≤ w i z) {B : ℝ} (hvB : ∀ j, ∀ z ∈ ball z₀ r, -B ≤ v j z)
    (hwB : ∀ j, ∀ z ∈ ball z₀ r, w j z ≤ B)
    (hlim : ∀ᵐ z ∂volume.restrict (ball z₀ r), Tendsto (fun j ↦ w j z - v j z) atTop (𝓝 0))
    {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ ball z₀ r) :
    ∃ I : ℝ, Tendsto (fun j ↦ ∫ z, f z * maDensity (v j) z) atTop (𝓝 I) ∧
      Tendsto (fun j ↦ ∫ z, f z * maDensity (w j) z) atTop (𝓝 I) := by
  rcases le_or_gt r 0 with hr | hr
  · have hf0 (z : Cn n) : f z = 0 := image_eq_zero_of_notMem_tsupport fun hz ↦ by
      simpa [ball_eq_empty.2 hr] using hfs hz
    exact ⟨0, by simp [hf0], by simp [hf0]⟩
  obtain ⟨ρ₁, ⟨hρ₁, hρ₁r⟩, hfρ⟩ := exists_pos_lt_subset_ball hr (isClosed_tsupport f) hfs
  obtain ⟨ρ₂, h12, hρ₂r⟩ := exists_between hρ₁r
  obtain ⟨ρ, h2ρ, hρr⟩ := exists_between hρ₂r
  have hz₀ : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hB : 0 ≤ B := by linarith [hvB 0 z₀ hz₀, hle 0 0 z₀ hz₀, hwB 0 z₀ hz₀]
  obtain ⟨g, hg, hg1, hg2⟩ := exists_isSmoothPsh_barrier z₀ hB hρ₁ h12
  obtain ⟨θ, hθ, h0, h1, h2, hl, hr', -⟩ := exists_smooth_convex_pos_part
  have hsub : ball z₀ ρ ⊆ ball z₀ r := ball_subset_ball hρr.le
  -- both sequences are bounded by `B`, so the glued functions are plurisubharmonic
  have hgl {u : Cn n → ℝ} (hu : IsSmoothPshOn u (ball z₀ r)) (huB : ∀ z ∈ ball z₀ r, u z ≤ B) :
      IsSmoothPsh (glue θ g z₀ ρ u) :=
    isSmoothPsh_glue hθ h0 h1 h2 hl hg h2ρ hρr hu fun z hz hd ↦ by
      linarith [huB z hz, hg2 z hd]
  have hvB' (j : ℕ) (z : Cn n) (hz : z ∈ ball z₀ r) : v j z ≤ B :=
    (hle 0 j z hz).trans (hwB 0 z hz)
  have hwB' (j : ℕ) (z : Cn n) (hz : z ∈ ball z₀ r) : -B ≤ w j z :=
    (hvB 0 z hz).trans (hle j 0 z hz)
  have hmono {u u' : Cn n → ℝ} {z : Cn n} (h : z ∈ ball z₀ ρ → u z ≤ u' z) :=
    glue_sub_glue hθ h0 h1 g z₀ ρ h
  have key := exists_tendsto_of_eqOn_compl (v := fun j ↦ glue θ g z₀ ρ (v j))
    (w := fun j ↦ glue θ g z₀ ρ (w j)) (fun j ↦ hgl (hv j) (hvB' j)) (fun j ↦ hgl (hw j) (hwB j))
    (fun z i j hij ↦ sub_nonneg.1 (hmono fun hz ↦ hvm z (hsub hz) hij).1)
    (fun z i j hij ↦ sub_nonneg.1 (hmono fun hz ↦ hwm z (hsub hz) hij).1)
    (fun i j z ↦ sub_nonneg.1 (hmono fun hz ↦ hle i j z (hsub hz)).1)
    (isCompact_closedBall z₀ ρ₂)
    (fun i j z hz ↦ ?_) ?_ hf hfc
  · have hin {u : Cn n → ℝ} (huB : ∀ z ∈ ball z₀ r, -B ≤ u z) :=
      integral_mul_maDensity_glue (u := u) (g := g) hr' (h12.trans h2ρ).le hfρ fun z hz ↦ by
        linarith [huB z (ball_subset_ball hρ₁r.le hz), hg1 z hz]
    simpa only [hin (hvB _), hin (hwB' _)] using key
  · have hz' : ρ₂ ≤ dist z z₀ := (not_le.1 hz).le
    rw [glue_eq_right hl fun hzb ↦ by linarith [hvB' j z (hsub hzb), hg2 z hz'],
      glue_eq_right hl fun hzb ↦ by linarith [hwB i z (hsub hzb), hg2 z hz']]
  filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hlim] with z hz
  by_cases hzb : z ∈ ball z₀ ρ
  · exact squeeze_zero (fun j ↦ (hmono fun hz ↦ hle j j z (hsub hz)).1)
      (fun j ↦ (hmono fun hz ↦ hle j j z (hsub hz)).2 hzb) (hz (hsub hzb))
  · simp [glue_of_notMem, hzb]

end Pluripotential
