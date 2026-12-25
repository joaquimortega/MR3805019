/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Gram
public import Pluripotential.Variety.Defs
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Gram determinants for the polynomials on a variety

The polynomials of degree at most `k` are considered as functions on `X`. Orthonormal bases, the
Bergman function, and the two inequalities for the logarithm of the Gram determinant, as in
`Pluripotential/Gram.lean` for `X = ℂⁿ`; and an estimate of the integral of the Bergman function
over a set from an estimate on a subspace.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder MatrixOrder ComplexConjugate Matrix

public section

namespace Pluripotential

variable {m n : ℕ}

/-! ### A finite family of functions with a weighted scalar product -/

section Family

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} {w : Ω → ℝ}
  {b : ι → Ω → ℂ}

/-- The combination of the functions `b i` with coefficients `x`. -/
private def comb (b : ι → Ω → ℂ) (x : ι → ℂ) (y : Ω) : ℂ := ∑ i, x i * b i y

/-- The Gram matrix of the family `b` for the weight `w`. -/
private noncomputable def gramF (μ : Measure Ω) (w : Ω → ℝ) (b : ι → Ω → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun s t ↦ ∫ y, b t y * conj (b s y) * (w y : ℂ) ∂μ

/-- The functions of the family are square integrable for the nonnegative weight `w`. -/
private structure SqFam (μ : Measure Ω) (w : Ω → ℝ) (b : ι → Ω → ℂ) : Prop where
  meas : ∀ i, AEStronglyMeasurable (b i) μ
  wmeas : AEStronglyMeasurable w μ
  nonneg : ∀ y, 0 ≤ w y
  integrable : ∀ i, Integrable (fun y ↦ ‖b i y‖ ^ 2 * w y) μ

omit [Fintype ι] in
private lemma SqFam.integrable_mul (h : SqFam μ w b) (s t : ι) :
    Integrable (fun y ↦ b s y * conj (b t y) * (w y : ℂ)) μ := by
  refine Integrable.mono' (((h.integrable s).add (h.integrable t)).div_const 2) ?_
    (Eventually.of_forall fun y ↦ ?_)
  · exact ((h.meas s).mul (Complex.continuous_conj.comp_aestronglyMeasurable (h.meas t))).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable h.wmeas)
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (h.nonneg y), Pi.add_apply]
  have h1 := mul_le_mul_of_nonneg_right (two_mul_le_add_sq ‖b s y‖ ‖b t y‖) (h.nonneg y)
  linarith

private lemma integral_self (f : Ω → ℂ) :
    ∫ y, f y * conj (f y) * (w y : ℂ) ∂μ = ((∫ y, ‖f y‖ ^ 2 * w y ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  congr 1 with y
  rw [Complex.mul_conj']
  push_cast
  ring

omit [Fintype ι] in
private lemma isHermitian_gramF : (gramF μ w b).IsHermitian := by
  ext s t
  rw [Matrix.conjTranspose_apply, gramF, Matrix.of_apply, Matrix.of_apply, ← starRingEnd_apply,
    ← integral_conj]
  congr 1 with y
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

omit [MeasurableSpace Ω] in
private lemma comb_mul_conj (x z : ι → ℂ) (y : Ω) :
    comb b x y * conj (comb b z y) * (w y : ℂ) =
      ∑ t, ∑ s, conj (z t) * (x s * (b s y * conj (b t y) * (w y : ℂ))) := by
  rw [comb, comb, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul]
  ring

/-- The scalar product in terms of the coefficient vectors and the Gram matrix. -/
private lemma inner_comb (h : SqFam μ w b) (x z : ι → ℂ) :
    ∫ y, comb b x y * conj (comb b z y) * (w y : ℂ) ∂μ = star z ⬝ᵥ (gramF μ w b *ᵥ x) := by
  have hm := h.integrable_mul
  simp only [comb_mul_conj]
  rw [integral_finsetSum _ fun t _ ↦ integrable_finsetSum _
    fun s _ ↦ ((hm s t).const_mul _).const_mul _]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, ← starRingEnd_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_finsetSum _ fun s _ ↦ ((hm s t).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, mul_comm (gramF μ w b t s)]
  rfl

private lemma norm_comb (h : SqFam μ w b) (x : ι → ℂ) :
    ((∫ y, ‖comb b x y‖ ^ 2 * w y ∂μ : ℝ) : ℂ) = star x ⬝ᵥ (gramF μ w b *ᵥ x) := by
  rw [← integral_self, inner_comb h]

private lemma posDef_gramF (h : SqFam μ w b)
    (hpos : ∀ x : ι → ℂ, x ≠ 0 → 0 < ∫ y, ‖comb b x y‖ ^ 2 * w y ∂μ) :
    (gramF μ w b).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos isHermitian_gramF fun x hx ↦ ?_
  rw [← norm_comb h, Complex.zero_lt_real]
  exact hpos x hx

/-- An entry of `Cᴴ G C` is the form `G` evaluated on two columns of `C`. -/
private lemma conj_mul_mul_apply (C G : Matrix ι ι ℂ) (i j : ι) :
    (Cᴴ * G * C) j i = star (C · j) ⬝ᵥ (G *ᵥ (C · i)) := by
  rw [Matrix.mul_assoc]
  rfl

variable [DecidableEq ι]

private lemma exists_conj_mul_mul_eq_one {G : Matrix ι ι ℂ} (hG : G.PosDef) :
    ∃ C : Matrix ι ι ℂ, Cᴴ * G * C = 1 := by
  obtain ⟨B, hB, hBG⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1
    hG.isStrictlyPositive
  have hd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
  refine ⟨B⁻¹, ?_⟩
  rw [hBG, Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
    Matrix.mul_nonsing_inv _ hd, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_nonsing_inv _ hd]

/-- The family is orthonormal for the weight `w`. -/
private def IsON (μ : Measure Ω) (w : Ω → ℝ) (f : ι → Ω → ℂ) : Prop :=
  ∀ i j, ∫ y, f i y * conj (f j y) * (w y : ℂ) ∂μ = if i = j then 1 else 0

omit [Fintype ι] in
private lemma IsON.integral_sq {f : ι → Ω → ℂ} (hf : IsON μ w f) (i : ι) :
    ∫ y, ‖f i y‖ ^ 2 * w y ∂μ = 1 := by
  have h := hf i i
  rw [integral_self, ite_eq_left rfl] at h
  exact_mod_cast h

/-- The columns of `C` give an orthonormal family if `Cᴴ G C = 1`. -/
private lemma isON_comb (h : SqFam μ w b) {C : Matrix ι ι ℂ} (hC : Cᴴ * gramF μ w b * C = 1) :
    IsON μ w fun i ↦ comb b (C · i) := fun i j ↦ by
  rw [inner_comb h, ← conj_mul_mul_apply, hC, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

private lemma conj_eq_one_of_isON (h : SqFam μ w b) {C : Matrix ι ι ℂ}
    (hC : IsON μ w fun i ↦ comb b (C · i)) : Cᴴ * gramF μ w b * C = 1 := by
  ext j i
  rw [conj_mul_mul_apply, ← inner_comb h, hC, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

/-- The norm of a combination of an orthonormal family. -/
private lemma IsON.integral_sq_comb {f : ι → Ω → ℂ} (h : SqFam μ w f) (hf : IsON μ w f)
    (c : ι → ℂ) : ∫ y, ‖comb f c y‖ ^ 2 * w y ∂μ = ∑ i, ‖c i‖ ^ 2 := by
  have h1 : gramF μ w f = 1 := by
    ext s t
    rw [gramF, Matrix.of_apply, hf, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  have h2 := norm_comb h c
  have h3 : star c ⬝ᵥ c = ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ Complex.conj_mul' _
  rw [h1, Matrix.one_mulVec, h3] at h2
  exact_mod_cast h2

omit [MeasurableSpace Ω] in
/-- A combination of `b` is a combination of the orthonormal family given by `C`. -/
private lemma comb_comb {G C : Matrix ι ι ℂ} (hC : Cᴴ * G * C = 1) (x : ι → ℂ) (y : Ω) :
    comb (fun i ↦ comb b (C · i)) ((Cᴴ * G) *ᵥ x) y = comb b x y := by
  have h1 (a : ι → ℂ) : comb (fun i ↦ comb b (C · i)) a y = comb b (C *ᵥ a) y := by
    simp only [comb, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, Matrix.mulVec_mulVec, mul_eq_one_comm.1 hC, Matrix.one_mulVec]

/-- The upper bound of the Bergman function of an orthonormal family. -/
private lemma IsON.sum_sq_mul_le {f : ι → Ω → ℂ} (h : SqFam μ w f) (hf : IsON μ w f) {y : Ω}
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ c : ι → ℂ,
      ‖comb f c y‖ ^ 2 * w y ≤ M * ∫ x, ‖comb f c x‖ ^ 2 * w x ∂μ) :
    (∑ i, ‖f i y‖ ^ 2) * w y ≤ M := by
  set S := ∑ i, ‖f i y‖ ^ 2 with hS
  set c : ι → ℂ := fun i ↦ conj (f i y)
  have h1 : comb f c y = (S : ℂ) := by
    rw [hS]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ Complex.conj_mul' _
  have h2 : ∑ i, ‖c i‖ ^ 2 = S := by simp only [c, Complex.norm_conj, hS]
  have h4 := hb c
  rw [hf.integral_sq_comb h, h1, h2, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h4
  have h5 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases h5.eq_or_lt with h6 | h6
  · rw [← h6, zero_mul]
    exact hM
  · refine le_of_mul_le_mul_left ?_ h6
    linarith

/-- Comparison of the determinants of two Gram matrices. -/
private lemma log_det_le_add {μ' : Measure Ω} {w' : Ω → ℝ} {b' : ι → Ω → ℂ}
    (h : SqFam μ w b) (h' : SqFam μ' w' b') (hG : (gramF μ w b).PosDef)
    (hG' : (gramF μ' w' b').PosDef) {c : ℝ} (hc : 0 < c)
    (hle : ∀ x : ι → ℂ, ∫ y, ‖comb b x y‖ ^ 2 * w y ∂μ ≤
      c * ∫ y, ‖comb b' x y‖ ^ 2 * w' y ∂μ') :
    Real.log (gramF μ w b).det.re ≤
      Fintype.card ι * Real.log c + Real.log (gramF μ' w' b').det.re := by
  have hGG : gramF μ w b ≤ (c : ℂ) • gramF μ' w' b' := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((hG'.isHermitian.smul (Complex.conj_ofReal c)).sub isHermitian_gramF) fun x ↦ ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, ← norm_comb h,
      ← norm_comb h', smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.zero_le_real, sub_nonneg]
    exact hle x
  have h1 := hG.posSemidef.det_le_det hGG
  rw [Matrix.det_smul, ← Complex.ofReal_pow] at h1
  have h2 := (Complex.le_def.1 h1).1
  rw [Complex.re_ofReal_mul] at h2
  have h3 := Real.log_le_log (Complex.pos_iff.1 hG.det_pos).1 h2
  rwa [Real.log_mul (pow_ne_zero _ hc.ne') (Complex.pos_iff.1 hG'.det_pos).1.ne',
    Real.log_pow] at h3

/-- A basis that is orthonormal for `G` and orthogonal for `G'`. -/
private lemma exists_simultaneous {G G' C : Matrix ι ι ℂ} (hC : Cᴴ * G * C = 1)
    (hG : 0 < G.det.re) (hG' : G'.PosDef) :
    ∃ (D : Matrix ι ι ℂ) (ev : ι → ℝ), Dᴴ * G * D = 1 ∧
      Dᴴ * G' * D = Matrix.diagonal (RCLike.ofReal ∘ ev) ∧ (∀ i, 0 < ev i) ∧
      Real.log G'.det.re - Real.log G.det.re = ∑ i, Real.log (ev i) := by
  have hCu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).2
    (Matrix.isUnit_det_of_left_inverse hC)
  set M := Cᴴ * G' * C with hMdef
  have hM : M.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff hCu).2 hG'
  set U : Matrix ι ι ℂ := ↑hM.isHermitian.eigenvectorUnitary
  set ev := hM.isHermitian.eigenvalues
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hdiag : Uᴴ * M * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
    have := hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  refine ⟨C * U, ev, ?_, ?_, hM.eigenvalues_pos, ?_⟩
  · have : (C * U)ᴴ * G * (C * U) = Uᴴ * (Cᴴ * G * C) * U := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hC, Matrix.mul_one, hU]
  · rw [← hdiag]
    simp only [hMdef, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h1 : M.det = ((∏ i, ev i : ℝ) : ℂ) := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    push_cast
    rfl
  have h2 : M.det * G.det = G'.det := by
    have h3 := congrArg Matrix.det hC
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h3
    rw [hMdef, Matrix.det_mul, Matrix.det_mul]
    linear_combination G'.det * h3
  have h4 : (∏ i, ev i) * G.det.re = G'.det.re := by
    rw [← h2, h1, Complex.re_ofReal_mul]
  rw [← h4, Real.log_mul (Finset.prod_pos fun i _ ↦ hM.eigenvalues_pos i).ne' hG.ne',
    Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne']
  ring

/-- An orthonormal basis of the coordinate space, a part of which is in the subspace `W`. -/
private lemma exists_adapted (W : Submodule ℂ (EuclideanSpace ℂ ι)) :
    ∃ (U : Matrix ι ι ℂ) (S : Finset ι), Uᴴ * U = 1 ∧ S.card = Module.finrank ℂ W ∧
      ∀ i ∈ S, WithLp.toLp 2 (U · i) ∈ W := by
  have hle : Module.finrank ℂ W ≤ (Finset.univ : Finset ι).card :=
    (Submodule.finrank_le W).trans_eq finrank_euclideanSpace
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hle
  let q := S.equivFinOfCardEq hS
  let o := stdOrthonormalBasis ℂ W
  let v : ι → EuclideanSpace ℂ ι := fun i ↦ if hi : i ∈ S then (o (q ⟨i, hi⟩) : W) else 0
  have hv : Orthonormal ℂ ((S : Set ι).domRestrict v) := by
    have h1 : (S : Set ι).domRestrict v = fun i ↦ W.subtypeₗᵢ (o (q i)) := by
      funext i
      exact dite_eq_left i.property
    rw [h1]
    exact (o.orthonormal.comp _ q.injective).comp_linearIsometry W.subtypeₗᵢ
  obtain ⟨c, hc⟩ := hv.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  refine ⟨Matrix.of fun s i ↦ c i s, S, ?_, hS, fun i hi ↦ ?_⟩
  · ext i j
    rw [Matrix.one_apply, ← orthonormal_iff_ite.1 c.orthonormal i j, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun s _ ↦ (RCLike.inner_apply' _ _).symm
  · have h2 : WithLp.toLp 2 ((Matrix.of fun s i ↦ c i s) · i) = c i := rfl
    rw [h2, hc i hi]
    simp only [v, dite_eq_left hi, SetLike.coe_mem]

end Family

/-! ### The polynomials on `X` -/

/-- The measure `ρ` is carried by `X`, all the polynomials of degree at most `k` are square
integrable for the weight `e^{-kψ}`, and the norm is not zero for those that do not vanish on
`X`. -/
structure IsAdmissibleOn (X : Set (Cn m)) (ρ : Measure (Cn m)) (ψ : Cn m → ℝ) (k : ℕ) : Prop where
  compl_eq_zero : ρ Xᶜ = 0
  integrable : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k →
    Integrable (fun y ↦ ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) ρ
  pos : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → (∃ y ∈ X, polyEval p y ≠ 0) →
    0 < ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ

/-- There are polynomials of degree at most `k` whose restrictions are a basis of `polySpaceOn`. -/
theorem exists_basisOn (X : Set (Cn m)) (k : ℕ) :
    ∃ b : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ, (∀ i, (b i).totalDegree ≤ k) ∧
      LinearIndependent ℂ (fun i ↦ evalOn X (b i)) ∧
      Submodule.span ℂ (range fun i ↦ evalOn X (b i)) = polySpaceOn X k := by
  have : Module.Finite ℂ (polySpaceOn X k) := by
    rw [polySpaceOn]
    infer_instance
  let B : Module.Basis (Fin (polyDim X k)) ℂ (polySpaceOn X k) := Module.finBasis ℂ _
  have h (i) : ∃ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k ∧ evalOn X p = B i := by
    obtain ⟨p, hp, h⟩ := Submodule.mem_map.1 (B i).property
    exact ⟨p, (MvPolynomial.mem_restrictTotalDegree ..).1 hp, h⟩
  choose b hb hB using h
  have h1 : (fun i ↦ evalOn X (b i)) = (polySpaceOn X k).subtype ∘ B := funext hB
  refine ⟨b, hb, ?_, ?_⟩
  · rw [h1]
    exact B.linearIndependent.map' _ (Submodule.ker_subtype _)
  · rw [h1, range_comp, Submodule.span_image, B.span_eq, Submodule.map_top,
      Submodule.range_subtype]

/-- A fixed basis of `polySpaceOn X k`. -/
noncomputable def basisOn (X : Set (Cn m)) (k : ℕ) : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ :=
  (exists_basisOn X k).choose

/-- `L_k(ρ, ψ) = -(k N_k)⁻¹ log det` of the Gram matrix of the basis `basisOn X k`. -/
noncomputable def logGramOn (X : Set (Cn m)) (ρ : Measure (Cn m)) (ψ : Cn m → ℝ) (k : ℕ) : ℝ :=
  -((k : ℝ) * polyDim X k)⁻¹ * Real.log (Matrix.of fun i j ↦
    polyInner ρ ψ k (basisOn X k j) (basisOn X k i)).det.re

variable {X : Set (Cn m)} {ρ : Measure (Cn m)} {ψ : Cn m → ℝ} {k : ℕ}

private lemma totalDegree_basisOn_le (i : Fin (polyDim X k)) : (basisOn X k i).totalDegree ≤ k :=
  (exists_basisOn X k).choose_spec.1 i

private lemma linearIndependent_basisOn :
    LinearIndependent ℂ fun i ↦ evalOn X (basisOn X k i) :=
  (exists_basisOn X k).choose_spec.right.left

/-- The values of the fixed basis. -/
private noncomputable abbrev bas (X : Set (Cn m)) (k : ℕ) (i : Fin (polyDim X k)) : Cn m → ℂ :=
  polyEval (basisOn X k i)

/-- The polynomial with coefficient vector `x` in the fixed basis. -/
private noncomputable def poly (X : Set (Cn m)) (k : ℕ) :
    (Fin (polyDim X k) → ℂ) →ₗ[ℂ] MvPolynomial (Fin m) ℂ :=
  Fintype.linearCombination ℂ (basisOn X k)

private lemma totalDegree_poly_le (x : Fin (polyDim X k) → ℂ) : (poly X k x).totalDegree ≤ k := by
  rw [poly, Fintype.linearCombination_apply]
  exact MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
    (MvPolynomial.totalDegree_smul_le _ _).trans (totalDegree_basisOn_le i)

private lemma polyEval_poly (x : Fin (polyDim X k) → ℂ) :
    polyEval (poly X k x) = comb (bas X k) x := by
  funext y
  simp [poly, Fintype.linearCombination_apply, comb, polyEval, MvPolynomial.smul_eval]

private lemma exists_eqOn_comb {p : MvPolynomial (Fin m) ℂ} (hp : p.totalDegree ≤ k) :
    ∃ x : Fin (polyDim X k) → ℂ, EqOn (polyEval p) (comb (bas X k) x) X := by
  have h : evalOn X p ∈ Submodule.span ℂ (range fun i ↦ evalOn X (basisOn X k i)) := by
    rw [basisOn, (exists_basisOn X k).choose_spec.right.right]
    exact Submodule.mem_map_of_mem ((MvPolynomial.mem_restrictTotalDegree ..).2 hp)
  obtain ⟨x, hx⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 h
  refine ⟨x, fun y hy ↦ ?_⟩
  have := congrFun hx ⟨y, hy⟩
  simpa [evalOn, comb] using this.symm

private lemma IsAdmissibleOn.ae_mem (h : IsAdmissibleOn X ρ ψ k) : ∀ᵐ y ∂ρ, y ∈ X :=
  mem_ae_iff.2 h.compl_eq_zero

private lemma IsAdmissibleOn.integral_congr (h : IsAdmissibleOn X ρ ψ k) {f g : Cn m → ℂ}
    (hfg : EqOn f g X) :
    ∫ y, ‖f y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ = ∫ y, ‖g y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ :=
  integral_congr_ae (h.ae_mem.mono fun y hy ↦ by simp only [hfg hy])

private lemma IsAdmissibleOn.sqFam {ι : Type*} (h : IsAdmissibleOn X ρ ψ k)
    {f : ι → MvPolynomial (Fin m) ℂ} (hf : ∀ i, (f i).totalDegree ≤ k) :
    SqFam ρ (fun y ↦ Real.exp (-(k * ψ y))) fun i ↦ polyEval (f i) where
  meas i := ((MvPolynomial.continuous_eval (f i)).comp
    (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable
  wmeas := by simpa [polyEval] using (h.integrable 1 (by simp)).aestronglyMeasurable
  nonneg _ := (Real.exp_pos _).le
  integrable i := h.integrable _ (hf i)

private lemma IsAdmissibleOn.sqFam_bas (h : IsAdmissibleOn X ρ ψ k) :
    SqFam ρ (fun y ↦ Real.exp (-(k * ψ y))) (bas X k) :=
  h.sqFam totalDegree_basisOn_le

private lemma IsAdmissibleOn.posDef (h : IsAdmissibleOn X ρ ψ k) :
    (gramF ρ (fun y ↦ Real.exp (-(k * ψ y))) (bas X k)).PosDef := by
  refine posDef_gramF h.sqFam_bas fun x hx ↦ ?_
  rw [← polyEval_poly]
  refine h.pos _ (totalDegree_poly_le x) ?_
  by_contra! h0
  refine hx (funext (Fintype.linearIndependent_iff.1
    (linearIndependent_basisOn (X := X) (k := k)) x ?_))
  funext y
  have := h0 y y.property
  rw [polyEval_poly] at this
  simpa [evalOn, comb] using this

private lemma logGramOn_eq (X : Set (Cn m)) (ρ : Measure (Cn m)) (ψ : Cn m → ℝ) (k : ℕ) :
    logGramOn X ρ ψ k = -((k : ℝ) * polyDim X k)⁻¹ *
      Real.log (gramF ρ (fun y ↦ Real.exp (-(k * ψ y))) (bas X k)).det.re := rfl

/-- The columns of `C` give an orthonormal basis if `Cᴴ G C = 1`. -/
private lemma isONBOn_poly (h : IsAdmissibleOn X ρ ψ k)
    {C : Matrix (Fin (polyDim X k)) (Fin (polyDim X k)) ℂ}
    (hC : Cᴴ * gramF ρ (fun y ↦ Real.exp (-(k * ψ y))) (bas X k) * C = 1) :
    IsONBOn X ρ ψ k fun i ↦ poly X k (C · i) := by
  refine ⟨fun i ↦ totalDegree_poly_le _, fun i j ↦ ?_⟩
  simp only [polyInner, polyEval_poly]
  exact isON_comb h.sqFam_bas hC i j

/-- For an admissible measure and weight there is an orthonormal basis of the polynomials on `X`. -/
theorem IsAdmissibleOn.exists_isONBOn (h : IsAdmissibleOn X ρ ψ k) : ∃ e, IsONBOn X ρ ψ k e := by
  obtain ⟨C, hC⟩ := exists_conj_mul_mul_eq_one h.posDef
  exact ⟨_, isONBOn_poly h hC⟩

variable {e : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}

private lemma IsONBOn.isON (he : IsONBOn X ρ ψ k e) :
    IsON ρ (fun y ↦ Real.exp (-(k * ψ y))) fun i ↦ polyEval (e i) :=
  he.orthonormal

/-- The coefficients of an orthonormal basis in the fixed basis. -/
private lemma IsONBOn.exists_matrix (h : IsAdmissibleOn X ρ ψ k) (he : IsONBOn X ρ ψ k e) :
    ∃ C : Matrix (Fin (polyDim X k)) (Fin (polyDim X k)) ℂ,
      (∀ i, EqOn (polyEval (e i)) (comb (bas X k) (C · i)) X) ∧
      Cᴴ * gramF ρ (fun y ↦ Real.exp (-(k * ψ y))) (bas X k) * C = 1 := by
  choose c hc using fun i ↦ exists_eqOn_comb (X := X) (he.totalDegree_le i)
  refine ⟨Matrix.of fun s i ↦ c i s, hc, conj_eq_one_of_isON h.sqFam_bas fun i j ↦ ?_⟩
  rw [← he.isON i j]
  refine integral_congr_ae (h.ae_mem.mono fun y hy ↦ ?_)
  simp only [hc i hy, hc j hy]
  rfl

/-- The Bergman function is nonnegative. -/
theorem bergmanOn_nonneg (ψ : Cn m → ℝ) (k : ℕ) {ι : Type*} [Fintype ι]
    (e : ι → MvPolynomial (Fin m) ℂ) (y : Cn m) : 0 ≤ bergmanOn ψ k e y := by
  unfold bergmanOn
  positivity

/-- The integral of the Bergman function is the dimension. -/
theorem IsONBOn.integral_bergmanOn (h : IsAdmissibleOn X ρ ψ k) (he : IsONBOn X ρ ψ k e) :
    Integrable (bergmanOn ψ k e) ρ ∧ ∫ y, bergmanOn ψ k e y ∂ρ = polyDim X k := by
  have h1 (i) := h.integrable (e i) (he.totalDegree_le i)
  have h2 : bergmanOn ψ k e =
      fun y ↦ ∑ i, ‖polyEval (e i) y‖ ^ 2 * Real.exp (-(k * ψ y)) :=
    funext fun y ↦ Finset.sum_mul ..
  rw [h2]
  refine ⟨integrable_finsetSum _ fun i _ ↦ h1 i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ h1 i]
  simp [he.isON.integral_sq]

/-- The value at a point of `X` of a polynomial of degree at most `k` is bounded by the Bergman
function times the norm. -/
theorem IsONBOn.sq_norm_le (h : IsAdmissibleOn X ρ ψ k) (he : IsONBOn X ρ ψ k e)
    {p : MvPolynomial (Fin m) ℂ} (hp : p.totalDegree ≤ k) {y : Cn m} (hy : y ∈ X) :
    ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ≤
      bergmanOn ψ k e y * ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂ρ := by
  obtain ⟨C, hCe, hC⟩ := he.exists_matrix h
  obtain ⟨x, hx⟩ := exists_eqOn_comb (X := X) hp
  set a := (Cᴴ * gramF ρ (fun y ↦ Real.exp (-(k * ψ y))) (bas X k)) *ᵥ x
  have ha : EqOn (polyEval p) (comb (fun i ↦ polyEval (e i)) a) X := fun z hz ↦ by
    rw [hx hz, ← comb_comb hC x z]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (a i * ·) (hCe i hz).symm
  rw [h.integral_congr ha, he.isON.integral_sq_comb (h.sqFam he.totalDegree_le), ha hy]
  have h1 : ‖comb (fun i ↦ polyEval (e i)) a y‖ ≤ ∑ i, ‖a i‖ * ‖polyEval (e i) y‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ norm_mul _ _)
  have h2 : ‖comb (fun i ↦ polyEval (e i)) a y‖ ^ 2 ≤
      (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖polyEval (e i) y‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq ..)
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
  rw [bergmanOn]
  ring

/-- A constant that bounds the values at `y` of all the polynomials, relative to their norms, bounds
the Bergman function at `y`. -/
theorem IsONBOn.bergmanOn_le (h : IsAdmissibleOn X ρ ψ k) (he : IsONBOn X ρ ψ k e) {y : Cn m}
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k →
      ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ≤
        M * ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂ρ) :
    bergmanOn ψ k e y ≤ M := by
  refine he.isON.sum_sq_mul_le (h.sqFam he.totalDegree_le) hM fun c ↦ ?_
  have h1 : polyEval (∑ i, c i • e i) = comb (fun i ↦ polyEval (e i)) c := by
    funext z
    simp [comb, polyEval, MvPolynomial.smul_eval]
  rw [← h1]
  exact hb _ (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
    (MvPolynomial.totalDegree_smul_le _ _).trans (he.totalDegree_le i))

/-- The Bergman function does not depend on the orthonormal basis, on `X`. -/
private lemma IsONBOn.bergmanOn_eqOn (h : IsAdmissibleOn X ρ ψ k) (he : IsONBOn X ρ ψ k e)
    {e' : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ} (he' : IsONBOn X ρ ψ k e') :
    EqOn (bergmanOn ψ k e) (bergmanOn ψ k e') X := fun y hy ↦ by
  have h0 (f : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ) : 0 ≤ bergmanOn ψ k f y :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_pos _).le
  exact le_antisymm (he.bergmanOn_le h (h0 e') fun p hp ↦ he'.sq_norm_le h hp hy)
    (he'.bergmanOn_le h (h0 e) fun p hp ↦ he.sq_norm_le h hp hy)

/-- The dimension is positive if `X` is not empty. -/
lemma polyDim_pos (hX : X.Nonempty) (k : ℕ) : 0 < polyDim X k := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have : IsEmpty (Fin (polyDim X k)) := by
    rw [h0]
    infer_instance
  obtain ⟨x, hx⟩ := exists_eqOn_comb (X := X) (p := 1) (k := k) (by simp)
  obtain ⟨y, hy⟩ := hX
  simpa [comb, polyEval] using hx hy

/-- (G1): comparison of the two norms. -/
theorem logGramOn_le_add {ρ' : Measure (Cn m)} {ψ' : Cn m → ℝ} (hk : 1 ≤ k) (hX : X.Nonempty)
    (h : IsAdmissibleOn X ρ ψ k) (h' : IsAdmissibleOn X ρ' ψ' k) {c : ℝ} (hc : 0 < c)
    (hle : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k →
      ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ ≤
        c * ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ' y)) ∂ρ') :
    logGramOn X ρ' ψ' k ≤ logGramOn X ρ ψ k + (k : ℝ)⁻¹ * Real.log c := by
  have hN : (0 : ℝ) < polyDim X k := Nat.cast_pos.2 (polyDim_pos hX k)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h3 := log_det_le_add h.sqFam_bas h'.sqFam_bas h.posDef h'.posDef hc fun x ↦ by
    rw [← polyEval_poly]
    exact hle _ (totalDegree_poly_le x)
  rw [Fintype.card_fin] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (mul_pos hk' hN).le)
  have h5 : ((k : ℝ) * polyDim X k)⁻¹ * (polyDim X k * Real.log c) =
      (k : ℝ)⁻¹ * Real.log c := by
    field_simp
  rw [mul_add, h5] at h4
  simp only [logGramOn_eq, neg_mul]
  linarith

/-- The step of (G2) for one polynomial of norm one. -/
private lemma exp_neg_le_integral {ψ' : Cn m → ℝ} (h : IsAdmissibleOn X ρ ψ k)
    (h' : IsAdmissibleOn X ρ ψ' k) {p : MvPolynomial (Fin m) ℂ} (hp : p.totalDegree ≤ k)
    (h1 : ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ = 1)
    (hi : Integrable (fun y ↦
      (ψ' y - ψ y) * (‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)))) ρ) :
    Real.exp (-(k * ∫ y, (ψ' y - ψ y) * (‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) ∂ρ)) ≤
      ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ' y)) ∂ρ := by
  have hE (y : Cn m) : Real.exp (-k * (ψ' y - ψ y)) *
      (‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) =
        ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ' y)) := by
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  have h2 := exp_integral_mul_le (μ := ρ) (g := fun y ↦ -k * (ψ' y - ψ y))
    (w := fun y ↦ ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) (fun y ↦ by positivity)
    (h.integrable p hp) h1 (by simpa only [mul_assoc] using hi.const_mul (-(k : ℝ)))
    (by simpa only [hE] using h'.integrable p hp)
  simp only [hE] at h2
  simpa only [mul_assoc, integral_const_mul, neg_mul, integral_neg] using h2

/-- (G2): change of the weight. -/
theorem logGramOn_sub_le {ψ' : Cn m → ℝ} (hk : 1 ≤ k) (hX : X.Nonempty)
    (h : IsAdmissibleOn X ρ ψ k) (h' : IsAdmissibleOn X ρ ψ' k) (he : IsONBOn X ρ ψ k e)
    (hint : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → Integrable (fun y ↦
      (ψ' y - ψ y) * (‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)))) ρ) :
    logGramOn X ρ ψ' k - logGramOn X ρ ψ k ≤
      (polyDim X k : ℝ)⁻¹ * ∫ y, (ψ' y - ψ y) * bergmanOn ψ k e y ∂ρ := by
  have hN : (0 : ℝ) < polyDim X k := Nat.cast_pos.2 (polyDim_pos hX k)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨C, -, hC⟩ := he.exists_matrix h
  obtain ⟨D, ev, hD1, hD2, hev, hdet⟩ :=
    exists_simultaneous hC (Complex.pos_iff.1 h.posDef.det_pos).1 h'.posDef
  set f : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ := fun i ↦ poly X k (D · i)
  have hf : IsONBOn X ρ ψ k f := isONBOn_poly h hD1
  have hfint (i) := hint (f i) (hf.totalDegree_le i)
  have hev' (i) : ∫ y, ‖polyEval (f i) y‖ ^ 2 * Real.exp (-(k * ψ' y)) ∂ρ = ev i := by
    have h1 := norm_comb h'.sqFam_bas (D · i)
    rw [← conj_mul_mul_apply, hD2, Matrix.diagonal_apply_eq, ← polyEval_poly] at h1
    exact Complex.ofReal_injective h1
  have hlog (i) : -(k * ∫ y, (ψ' y - ψ y) *
      (‖polyEval (f i) y‖ ^ 2 * Real.exp (-(k * ψ y))) ∂ρ) ≤ Real.log (ev i) := by
    have h1 := exp_neg_le_integral h h' (hf.totalDegree_le i) (hf.isON.integral_sq i) (hfint i)
    rw [hev' i] at h1
    exact (Real.le_log_iff_exp_le (hev i)).2 h1
  have hsum : ∑ i, ∫ y, (ψ' y - ψ y) * (‖polyEval (f i) y‖ ^ 2 * Real.exp (-(k * ψ y))) ∂ρ =
      ∫ y, (ψ' y - ψ y) * bergmanOn ψ k e y ∂ρ := by
    rw [← integral_finsetSum _ fun i _ ↦ hfint i]
    refine integral_congr_ae (h.ae_mem.mono fun y hy ↦ ?_)
    dsimp only
    rw [← Finset.mul_sum, ← hf.bergmanOn_eqOn h he hy, bergmanOn, Finset.sum_mul]
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlog i
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hsum, ← hdet] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (mul_pos hk' hN).le)
  have h3 (I : ℝ) : ((k : ℝ) * polyDim X k)⁻¹ * -(k * I) = -((polyDim X k : ℝ)⁻¹ * I) := by
    field_simp
  rw [h3, mul_sub] at h2
  simp only [logGramOn_eq, neg_mul]
  linarith

/-- An orthonormal basis, `finrank V` elements of which are in the subspace `V`. -/
private lemma exists_onbOn_adapted (h : IsAdmissibleOn X ρ ψ k)
    {C : Matrix (Fin (polyDim X k)) (Fin (polyDim X k)) ℂ}
    (hC : Cᴴ * gramF ρ (fun y ↦ Real.exp (-(k * ψ y))) (bas X k) * C = 1)
    {V : Submodule ℂ (X → ℂ)} (hV : V ≤ polySpaceOn X k) :
    ∃ (f : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ) (S : Finset (Fin (polyDim X k))),
      IsONBOn X ρ ψ k f ∧ S.card = Module.finrank ℂ V ∧ ∀ i ∈ S, evalOn X (f i) ∈ V := by
  let L : EuclideanSpace ℂ (Fin (polyDim X k)) →ₗ[ℂ] (X → ℂ) :=
    evalOn X ∘ₗ poly X k ∘ₗ C.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℂ _).toLinearMap
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun a ha ↦ ?_
    have h1 : C *ᵥ a.ofLp = 0 := by
      refine funext (Fintype.linearIndependent_iff.1
        (linearIndependent_basisOn (X := X) (k := k)) _ ?_)
      funext y
      have := congrFun ha y
      simp only [L, LinearMap.comp_apply] at this
      simpa [evalOn, polyEval_poly, comb] using this
    have h2 := congrArg (fun v ↦
      (Cᴴ * gramF ρ (fun y ↦ Real.exp (-(k * ψ y))) (bas X k)) *ᵥ v) h1
    simp only [Matrix.mulVec_mulVec, hC, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    exact (WithLp.ofLp_eq_zero 2).1 h2
  have hVL : V ≤ LinearMap.range L := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 (hV hg)
    obtain ⟨x, hx⟩ := exists_eqOn_comb (X := X) ((MvPolynomial.mem_restrictTotalDegree ..).1 hp)
    refine ⟨WithLp.toLp 2 ((Cᴴ * gramF ρ (fun y ↦ Real.exp (-(k * ψ y))) (bas X k)) *ᵥ x), ?_⟩
    funext y
    change polyEval (poly X k (C *ᵥ (_ *ᵥ x))) y = polyEval p y
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 hC, Matrix.one_mulVec, polyEval_poly, hx y.property]
  obtain ⟨U, S, hU, hS, hUS⟩ := exists_adapted (V.comap L)
  have hD : (C * U)ᴴ * gramF ρ (fun y ↦ Real.exp (-(k * ψ y))) (bas X k) * (C * U) = 1 := by
    have : (C * U)ᴴ * gramF ρ (fun y ↦ Real.exp (-(k * ψ y))) (bas X k) * (C * U) =
        Uᴴ * (Cᴴ * gramF ρ (fun y ↦ Real.exp (-(k * ψ y))) (bas X k) * C) * U := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hC, Matrix.mul_one, hU]
  refine ⟨_, S, isONBOn_poly h hD, ?_, fun i hi ↦ hUS i hi⟩
  rw [hS, (Submodule.equivMapOfInjective L hL _).finrank_eq, Submodule.map_comap_eq_self hVL]

/-- If the functions of the subspace `V` have at most the part `τ` of their norm on the set `E`,
then the integral of the Bergman function over `E` is at most `codim V + τ dim V`. -/
theorem IsONBOn.setIntegral_bergmanOn_le (h : IsAdmissibleOn X ρ ψ k) (he : IsONBOn X ρ ψ k e)
    {V : Submodule ℂ (X → ℂ)} (hV : V ≤ polySpaceOn X k) {E : Set (Cn m)}
    {τ : ℝ} (hτ : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → evalOn X p ∈ V →
      ∫ y in E, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ ≤
        τ * ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ) :
    ∫ y in E, bergmanOn ψ k e y ∂ρ ≤
      polyDim X k - Module.finrank ℂ V + τ * Module.finrank ℂ V := by
  obtain ⟨C, -, hC⟩ := he.exists_matrix h
  obtain ⟨f, S, hf, hS, hfV⟩ := exists_onbOn_adapted h hC hV
  have h1 (i) := h.integrable (f i) (hf.totalDegree_le i)
  have h2 : ∫ y in E, bergmanOn ψ k e y ∂ρ =
      ∑ i, ∫ y in E, ‖polyEval (f i) y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ := by
    rw [← integral_finsetSum _ fun i _ ↦ (h1 i).restrict]
    refine integral_congr_ae (ae_restrict_of_ae (h.ae_mem.mono fun y hy ↦ ?_))
    dsimp only
    rw [he.bergmanOn_eqOn h hf hy, bergmanOn, Finset.sum_mul]
  have h3 (i) : ∫ y in E, ‖polyEval (f i) y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ ≤
      if i ∈ S then τ else 1 := by
    split_ifs with hi
    · simpa only [hf.isON.integral_sq, mul_one] using hτ _ (hf.totalDegree_le i) (hfV i hi)
    · exact (setIntegral_le_integral (h1 i) (Eventually.of_forall fun y ↦ by positivity)).trans_eq
        (hf.isON.integral_sq i)
  rw [h2]
  refine (Finset.sum_le_sum fun i _ ↦ h3 i).trans_eq ?_
  have h4 : (Sᶜ.card : ℝ) = polyDim X k - S.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub]
    exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
  rw [Finset.sum_ite, Finset.filter_univ_mem, Finset.filter_notMem_eq_sdiff,
    ← Finset.compl_eq_univ_sdiff, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul, h4, hS]
  ring

end Pluripotential
