/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Tube.Majorant

/-!
# The tube around `M` in its complexification

Theorem 10 and Lemma 8 of the paper, in terms of the volume of the complexification `X`. See
`blueprint/M08_Tube.md`.
The estimates in `L^q` are for `k ≥ k₀`: for small `k` the tube can contain singular points of `X`.
The polynomials are real; the estimates for complex polynomials follow, with another constant, from
`p = p₁ + i p₂`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The neighbourhood `U_r = {z ∈ X : d(z, M) < r}` of `M` in its complexification. -/
def complexTube (M : Set (Rn m)) (r : ℝ) : Set (Cn m) :=
  complexification M ∩ thickening r (toCn '' M)

/-- The real parts of the coordinates of a point of `ℂᵐ`. -/
private def reV (z : Cn m) : Rn m := WithLp.toLp 2 fun i ↦ (z i).re

/-- The imaginary parts of the coordinates of a point of `ℂᵐ`. -/
private def imV (z : Cn m) : Rn m := WithLp.toLp 2 fun i ↦ (z i).im

private theorem norm_sq_eq_reV_imV (z : Cn m) : ‖z‖ ^ 2 = ‖reV z‖ ^ 2 + ‖imV z‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, reV, imV, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

private theorem reV_add_imV (z : Cn m) : toCn (reV z) + Complex.I • toCn (imV z) = z := by
  ext i
  simp [toCn, reV, imV, mul_comm Complex.I, Complex.re_add_im]

private theorem norm_imV_le (z : Cn m) : ‖imV z‖ ≤ ‖z‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by rw [norm_sq_eq_reV_imV z]; exact le_add_of_nonneg_left (sq_nonneg _))

/-- The complexification of the linear map `P`. -/
private def cproj (P : Rn m →L[ℝ] Rn n) : Cn m →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦
        ∑ j, (P (EuclideanSpace.single j 1) i : ℂ) * v j
      map_add' := fun v w ↦ by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext i
        simp [Finset.mul_sum, mul_left_comm] }

private theorem cproj_apply (P : Rn m →L[ℝ] Rn n) (v : Cn m) (i : Fin n) :
    cproj P v i = ∑ j, (P (EuclideanSpace.single j 1) i : ℂ) * v j := rfl

private theorem apply_eq_sum (P : Rn m →L[ℝ] Rn n) (u : Rn m) (i : Fin n) :
    P u i = ∑ j, u j * P (EuclideanSpace.single j 1) i := by
  have h1 : u = ∑ j, u j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr u]
    simp
  conv_lhs => rw [h1, map_sum]
  simp

private theorem reV_cproj (P : Rn m →L[ℝ] Rn n) (v : Cn m) : reV (cproj P v) = P (reV v) := by
  ext i
  rw [apply_eq_sum]
  simp [reV, cproj_apply, Complex.re_sum, mul_comm]

private theorem imV_cproj (P : Rn m →L[ℝ] Rn n) (v : Cn m) : imV (cproj P v) = P (imV v) := by
  ext i
  rw [apply_eq_sum]
  simp [imV, cproj_apply, Complex.im_sum, mul_comm]

private theorem norm_cproj_le {P : Rn m →L[ℝ] Rn n} (hP : ‖P‖ ≤ 1) (v : Cn m) :
    ‖cproj P v‖ ≤ ‖v‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  have h : ∀ u : Rn m, ‖P u‖ ≤ ‖u‖ := fun u ↦
    (P.le_of_opNorm_le hP u).trans_eq (one_mul _)
  rw [norm_sq_eq_reV_imV, norm_sq_eq_reV_imV v, reV_cproj, imV_cproj]
  gcongr <;> exact h _

private theorem abs_im_cproj_le {P : Rn m →L[ℝ] Rn n} (hP : ‖P‖ ≤ 1) (v : Cn m) (i : Fin n) :
    |(cproj P v i).im| ≤ ‖imV v‖ := by
  have h1 := norm_apply_le_norm_euclidean (imV (cproj P v)) i
  rw [imV_cproj] at h1
  change |imV (cproj P v) i| ≤ ‖imV v‖
  rw [imV_cproj]
  exact h1.trans ((P.le_of_opNorm_le hP _).trans_eq (one_mul _))

/-- The projection of a complex chart, as an identity of linear maps. -/
private theorem cproj_chart {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m}
    {G : Cn n → Cn m} (h : IsComplexChart M a ρ P g G) {z : Cn n} (hz : z ∈ polydisc n ρ) :
    cproj P (G z - toCn a) = z := by
  ext i
  rw [← h.proj_complex hz i, cproj_apply]
  rfl

/-- The differential of a real polynomial at a real point, on real vectors. -/
private theorem fderiv_cEval_toCn (p : MvPolynomial (Fin m) ℝ) (a u : Rn m) :
    fderiv ℂ (cEval p) (toCn a) (toCn u) =
      (inner ℝ (gradient (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) a) u : ℂ) := by
  set e : Rn m → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p
  have hd : HasFDerivAt (cEval p) (fderiv ℂ (cEval p) (toCn a)) (toCn a) :=
    (analyticAt_cEval analyticAt_id p).differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℂ ↦ cEval p (toCn a + t • toCn u))
      (fderiv ℂ (cEval p) (toCn a) (toCn u)) ((0 : ℝ) : ℂ) := by
    have h2 : HasDerivAt (fun t : ℂ ↦ toCn a + t • toCn u) (toCn u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (toCn u)).const_add (toCn a)
    rw [Complex.ofReal_zero]
    exact hd.comp_hasDerivAt_of_eq (0 : ℂ) h2 (by simp)
  have h3 : HasDerivAt (fun t : ℝ ↦ e (a + t • u)) (inner ℝ (gradient e a) u) 0 := by
    have h4 : HasFDerivAt e (fderiv ℝ e a) a :=
      ((contDiff_eval p).differentiable (by simp) a).hasFDerivAt
    have h5 : HasDerivAt (fun t : ℝ ↦ a + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add a
    rw [inner_gradient_left]
    exact h4.comp_hasDerivAt_of_eq (0 : ℝ) h5 (by simp)
  have h6 : (fun t : ℝ ↦ cEval p (toCn a + (t : ℂ) • toCn u)) =
      fun t : ℝ ↦ (e (a + t • u) : ℂ) := by
    funext t
    have h7 : toCn a + (t : ℂ) • toCn u = toCn (a + t • u) := by
      ext i
      simp [toCn]
    rw [h7, cEval_toCn]
  have h8 := h1.comp_ofReal
  rw [h6] at h8
  exact h8.unique h3.ofReal_comp

/-- A real vector orthogonal to the gradients of the ideal and with vanishing projection is zero.
-/
private theorem eq_zero_of_inner_gradient (h : IsNonsingularVariety n M) {a : Rn m} (ha : a ∈ M)
    {ρ : ℝ} (hρ : 0 < ρ) {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (hg : IsGraphChart M a ρ P g)
    {u : Rn m} (hP : P u = 0)
    (hu : ∀ v ∈ {v : Rn m | ∃ p ∈ idealOf M,
      v = gradient (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) a}, inner ℝ v u = 0) :
    u = 0 := by
  set S := {v : Rn m | ∃ p ∈ idealOf M,
    v = gradient (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) a} with hS
  have hmemO : ∀ x : Rn m, (∀ v ∈ S, inner ℝ v x = 0) → x ∈ (Submodule.span ℝ S)ᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact hx v hv
    | zero => exact inner_zero_left _
    | add v w _ _ hv hw => rw [inner_add_left, hv, hw, add_zero]
    | smul c v _ hv => rw [inner_smul_left, hv, mul_zero]
  -- the differential of the chart
  obtain ⟨V, hVo, hVc, hV⟩ := hg.contDiffOn
  have h0 : (0 : Rn n) ∈ cube n ρ := fun i ↦ by simpa using hρ.le
  set A : Rn n →L[ℝ] Rn m := fderiv ℝ g 0
  have hgd : HasFDerivAt g A 0 :=
    ((hV.contDiffAt (hVo.mem_nhds (hVc h0))).differentiableAt (by simp)).hasFDerivAt
  have hev : ∀ᶠ v in 𝓝 (0 : Rn n), v ∈ cube n ρ := by
    filter_upwards [ball_mem_nhds (0 : Rn n) hρ] with v hv i
    exact (norm_apply_le_norm_euclidean v i).trans (mem_ball_zero_iff.1 hv).le
  have hPA : ∀ w, P (A w) = w := by
    intro w
    have h1 : HasFDerivAt (fun v ↦ P (g v - a)) (P.comp A) 0 :=
      P.hasFDerivAt.comp (0 : Rn n) (hgd.sub_const a)
    have h2 : HasFDerivAt (fun v ↦ P (g v - a)) (ContinuousLinearMap.id ℝ (Rn n)) 0 :=
      (hasFDerivAt_id 0).congr_of_eventuallyEq (hev.mono fun v hv ↦ hg.proj v hv)
    exact congr($(h1.unique h2) w)
  have hrange : LinearMap.range (A : Rn n →ₗ[ℝ] Rn m) ≤ (Submodule.span ℝ S)ᗮ := by
    rintro _ ⟨w, rfl⟩
    refine hmemO _ ?_
    rintro v ⟨p, hp, rfl⟩
    have h1 : HasFDerivAt (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p)
        (fderiv ℝ (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) a) (g 0) := by
      rw [hg.map_zero]
      exact ((contDiff_eval p).differentiable (by simp) a).hasFDerivAt
    have h2 := h1.comp (0 : Rn n) hgd
    have h3 : HasFDerivAt ((fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) ∘ g)
        (0 : Rn n →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq
        (hev.mono fun v hv ↦ hp _ (hg.mem v hv))
    rw [inner_gradient_left]
    exact congr($(h2.unique h3) w)
  have hdim : LinearMap.range (A : Rn n →ₗ[ℝ] Rn m) = (Submodule.span ℝ S)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_le hrange ?_
    have h1 : Module.finrank ℝ (LinearMap.range (A : Rn n →ₗ[ℝ] Rn m)) = n := by
      rw [LinearMap.finrank_range_of_inj (f := (A : Rn n →ₗ[ℝ] Rn m))
        (Function.LeftInverse.injective (g := P) hPA)]
      simp
    have h2 := (Submodule.span ℝ S).finrank_add_finrank_orthogonal
    have h3 := h.rank_eq a ha
    rw [← hS] at h3
    rw [finrank_euclideanSpace_fin] at h2
    lia
  obtain ⟨w, hw⟩ : u ∈ LinearMap.range (A : Rn n →ₗ[ℝ] Rn m) := hdim ▸ hmemO u hu
  have hw0 : w = 0 := by
    have h1 := hPA w
    change A w = u at hw
    rw [hw, hP] at h1
    exact h1.symm
  rw [← hw, hw0, map_zero]

/-- A map with an injective strict differential is injective near the point. -/
private theorem exists_injOn_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {L : E →L[ℂ] F}
    {x : E} (hf : HasStrictFDerivAt f L x) (hL : Function.Injective L) :
    ∃ σ > 0, InjOn f (ball x σ) := by
  obtain ⟨K, hK0, hK⟩ := (L : E →ₗ[ℂ] F).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  have hK' : (0 : ℝ) < K := hK0
  have h1 := hf.isLittleO.def (c := (2 * (K : ℝ))⁻¹) (by positivity)
  rw [nhds_prod_eq] at h1
  obtain ⟨σ, hσ, hb⟩ := Metric.mem_nhds_iff.1 (mem_prod_self_iff.1 h1 |>.choose_spec.1)
  have h2 := (mem_prod_self_iff.1 h1).choose_spec.2
  refine ⟨σ, hσ, fun y hy z hz hyz ↦ ?_⟩
  have h3 := h2 (mk_mem_prod (hb hy) (hb hz))
  simp only [mem_ofPred_eq, hyz, sub_self, zero_sub, norm_neg] at h3
  have h4 : ‖y - z‖ ≤ K * ‖L (y - z)‖ := by
    have := hK.le_mul_dist y z
    rwa [dist_eq_norm, dist_eq_norm, ContinuousLinearMap.coe_coe, ← map_sub] at this
  have h5 : ‖y - z‖ ≤ ‖y - z‖ / 2 := by
    refine h4.trans ((mul_le_mul_of_nonneg_left h3 hK'.le).trans_eq ?_)
    field_simp
  have h6 : ‖y - z‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h6)

/-- Near a point of `M`, the complexification of a nonsingular variety is the image of the complex
chart. -/
theorem IsNonsingularVariety.exists_complexTube_subset (hM : IsCompact M)
    (h : IsNonsingularVariety n M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a ∈ M, ∃ (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
      IsComplexChart M a ρ P g G ∧ G '' polydisc n ρ ⊆ complexification M ∧
        ∃ s : ℝ, 0 < s ∧ complexification M ∩ ball (toCn a) s ⊆ G '' polydisc n ρ := by
  obtain ⟨ρ, hρ, hρ1, hchart⟩ :=
    exists_complexChart hM h.isSmoothSubmanifold h.hasAlgebraicDimLE
  refine ⟨ρ, hρ, hρ1, fun a ha ↦ ?_⟩
  obtain ⟨P, g, G, hc⟩ := hchart a ha
  have hsub : G '' polydisc n ρ ⊆ complexification M := by
    rintro _ ⟨z, hz, rfl⟩ p hp
    refine eqOn_zero_polydisc_of_real (R := fun w ↦ cEval p (G w)) hρ
      (fun w hw ↦ analyticAt_cEval (hc.analyticOnNhd w hw) p) (fun u hu ↦ ?_) z hz
    rw [hc.real u hu, cEval_toCn, hp _ (hc.mem u hu), Complex.ofReal_zero]
  refine ⟨P, g, G, hc, hsub, ?_⟩
  -- independent gradients at `a`
  set S := {v : Rn m | ∃ p ∈ idealOf M,
    v = gradient (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) a}
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℝ S
  have : Finite b := hbli.finite
  have : Fintype b := Fintype.ofFinite b
  choose p hp hpv using fun v : b ↦ hbS v.property
  set Ψ : Cn m → Cn n × (b → ℂ) := fun z ↦
    (cproj P (z - toCn a), fun v ↦ cEval (p v) z)
  set L : Cn m →L[ℂ] Cn n × (b → ℂ) :=
    (cproj P).prod (ContinuousLinearMap.pi fun v ↦ fderiv ℂ (cEval (p v)) (toCn a))
  have hstrict : HasStrictFDerivAt Ψ L (toCn a) := by
    refine HasStrictFDerivAt.prodMk ?_ (hasStrictFDerivAt_pi.2 fun v ↦ ?_)
    · have := (cproj P).hasStrictFDerivAt.comp (toCn a)
        ((hasStrictFDerivAt_id (toCn a)).sub_const (toCn a))
      simpa using this
    · exact (analyticAt_cEval analyticAt_id (p v)).hasStrictFDerivAt
  have hLinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun w hw ↦ ?_
    have h1 : cproj P w = 0 := congrArg Prod.fst hw
    have h2 : ∀ v : b, fderiv ℂ (cEval (p v)) (toCn a) w = 0 := fun v ↦
      congrFun (congrArg Prod.snd hw) v
    have h3 : ∀ v : b, inner ℝ (v : Rn m) (reV w) = 0 ∧ inner ℝ (v : Rn m) (imV w) = 0 := by
      intro v
      have h4 := h2 v
      rw [← reV_add_imV w, map_add, map_smul, fderiv_cEval_toCn, fderiv_cEval_toCn, ← hpv v,
        smul_eq_mul] at h4
      exact ⟨by simpa using congrArg Complex.re h4, by simpa using congrArg Complex.im h4⟩
    have hspan : ∀ u : Rn m, (∀ v : b, inner ℝ (v : Rn m) u = 0) → ∀ v ∈ S, inner ℝ v u = 0 := by
      intro u hu v hv
      have hv' : v ∈ Submodule.span ℝ b := hbspan ▸ Submodule.subset_span hv
      clear hv
      induction hv' using Submodule.span_induction with
      | mem x hx => exact hu ⟨x, hx⟩
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    have hre : reV w = 0 := by
      refine eq_zero_of_inner_gradient h ha hρ hc.toIsGraphChart ?_
        (hspan _ fun v ↦ (h3 v).1)
      rw [← reV_cproj, h1]
      ext
      simp [reV]
    have him : imV w = 0 := by
      refine eq_zero_of_inner_gradient h ha hρ hc.toIsGraphChart ?_
        (hspan _ fun v ↦ (h3 v).2)
      rw [← imV_cproj, h1]
      ext
      simp [imV]
    rw [← reV_add_imV w, hre, him]
    ext i
    simp [toCn]
  obtain ⟨σ, hσ, hinj⟩ := exists_injOn_ball hstrict hLinj
  refine ⟨min (σ / 2) ρ, lt_min (half_pos hσ) hρ, fun z ⟨hzV, hzb⟩ ↦ ?_⟩
  have hza : ‖z - toCn a‖ < min (σ / 2) ρ := by rwa [← dist_eq_norm]
  set w := cproj P (z - toCn a)
  have hwn : ‖w‖ ≤ ‖z - toCn a‖ := norm_cproj_le hc.norm_le _
  have hwρ : w ∈ polydisc n ρ := fun i ↦
    (norm_apply_le_norm_euclidean w i).trans (hwn.trans (hza.le.trans (min_le_right _ _)))
  have h0 : (0 : Cn n) ∈ polydisc n ρ := fun i ↦ by simpa using hρ.le
  have hG0 : G 0 = toCn a := by
    have h1 := hc.real 0 fun i ↦ by simpa using hρ.le
    have h2 : toCn (0 : Rn n) = 0 := by
      ext
      simp [toCn]
    rwa [h2, hc.map_zero] at h1
  have hGw : G w ∈ ball (toCn a) σ := by
    have h1 := hc.dist_le_complex w hwρ 0 h0
    rw [hG0, dist_zero_right] at h1
    have h2 := hza.trans_le (min_le_left _ _)
    exact mem_ball.2 (by linarith)
  have hzσ : z ∈ ball (toCn a) σ :=
    mem_ball.2 (hzb.trans_le ((min_le_left _ _).trans (half_le_self hσ.le)))
  refine ⟨w, hwρ, hinj hGw hzσ (Prod.ext ?_ (funext fun v ↦ ?_))⟩
  · exact cproj_chart hc hwρ
  · exact (hsub (mem_image_of_mem G hwρ) (p v) (hp v)).trans (hzV (p v) (hp v)).symm

/-- The charts of the finite cover of `M` used in the tube estimates: near `M` the points of the
complexification are in the polydiscs of finitely many complex charts. -/
private theorem exists_cover (hM : IsCompact M) (h : IsNonsingularVariety n M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ R' : ℝ, 0 < R' →
      ∃ (t : Finset (Rn m)) (P : Rn m → Rn m →L[ℝ] Rn n) (g : Rn m → Rn n → Rn m)
        (G : Rn m → Cn n → Cn m), (∀ a ∈ t, a ∈ M ∧ IsComplexChart M a ρ (P a) (g a) (G a)) ∧
          ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → 1 / (k : ℝ) ≤ R' ∧
            ∀ z ∈ complexTube M (1 / k), ∃ a ∈ t, ∃ w : Cn n, z = G a w ∧
              (∀ j, ‖w j‖ < R') ∧ ∀ j, |(w j).im| < 1 / k := by
  obtain ⟨ρ, hρ, hρ1, hsub⟩ := h.exists_complexTube_subset hM
  refine ⟨ρ, hρ, hρ1, fun R' hR' ↦ ?_⟩
  choose! P g G hc _ σ hσ hloc using hsub
  set σ' : Rn m → ℝ := fun a ↦ min (σ a) R'
  have hσ'0 : ∀ a ∈ M, 0 < σ' a := fun a ha ↦ lt_min (hσ a ha) hR'
  obtain ⟨t, htM, htc⟩ := hM.elim_nhds_subcover (fun a ↦ ball a (σ' a / 2))
    fun a ha ↦ ball_mem_nhds a (half_pos (hσ'0 a ha))
  refine ⟨t, P, g, G, fun a ha ↦ ⟨htM a ha, hc a (htM a ha)⟩, ?_⟩
  have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ 1 / (k : ℝ) ≤ R' ∧ ∀ a ∈ t, 1 / (k : ℝ) ≤ σ' a / 2 := by
    refine (eventually_ge_atTop 1).and (Eventually.and ?_ ?_)
    · exact tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const hR'
    · exact (Finset.eventually_all t).2 fun a ha ↦
        tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const (half_pos (hσ'0 a (htM a ha)))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  refine ⟨max 1 k₀, le_max_left _ _, fun k hk ↦ ?_⟩
  obtain ⟨-, hkR, hkσ⟩ := hk₀ k ((le_max_right _ _).trans hk)
  refine ⟨hkR, fun z hz ↦ ?_⟩
  obtain ⟨hzV, hzt⟩ := hz
  obtain ⟨_, ⟨x, hxM, rfl⟩, hzx⟩ := mem_thickening_iff.1 hzt
  obtain ⟨a, hat, hxa⟩ : ∃ a ∈ t, x ∈ ball a (σ' a / 2) := by simpa using htc hxM
  have haM := htM a hat
  have hca := hc a haM
  have hxa' : dist (toCn x) (toCn a) = dist x a := by
    simp only [EuclideanSpace.dist_eq]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [show dist (toCn x i) (toCn a i) = dist (x i) (a i) from Complex.isometry_ofReal.dist_eq _ _]
  have hza : dist z (toCn a) < σ' a := by
    have h1 := dist_triangle z (toCn x) (toCn a)
    rw [hxa'] at h1
    linarith [hkσ a hat, mem_ball.1 hxa]
  obtain ⟨w, hwρ, hwz⟩ := hloc a haM ⟨hzV, mem_ball.2 (hza.trans_le (min_le_left _ _))⟩
  have hw : cproj (P a) (z - toCn a) = w := by rw [← hwz, cproj_chart hca hwρ]
  refine ⟨a, hat, w, hwz.symm, fun j ↦ ?_, fun j ↦ ?_⟩
  · refine (norm_apply_le_norm_euclidean w j).trans_lt ?_
    rw [← hw]
    refine (norm_cproj_le hca.norm_le _).trans_lt ?_
    rw [← dist_eq_norm]
    exact hza.trans_le (min_le_right _ _)
  · rw [← hw]
    refine (abs_im_cproj_le hca.norm_le _ j).trans_lt ?_
    have h1 : imV (z - toCn a) = imV (z - toCn x) := by
      ext
      simp [imV, toCn]
    rw [h1]
    exact (norm_imV_le _).trans_lt (by rwa [← dist_eq_norm])

/-- The integral on a Lipschitz image for the Hausdorff measure. -/
private theorem setLIntegral_hausdorff_image_le {G : Cn n → Cn m} {T : Set (Cn n)}
    (hT : MeasurableSet T) (hG : LipschitzOnWith 2 G T) {d : ℝ} (hd : 0 ≤ d) {H : Cn m → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ z in G '' T, H z ∂Measure.hausdorffMeasure d ≤
      (2 : ℝ≥0∞) ^ d * ∫⁻ w in T, H (G w) ∂Measure.hausdorffMeasure d := by
  have hGm : AEMeasurable G ((Measure.hausdorffMeasure d).restrict T) :=
    hG.continuousOn.aemeasurable hT
  have hle : (Measure.hausdorffMeasure d).restrict (G '' T) ≤
      (2 : ℝ≥0∞) ^ d • Measure.map G ((Measure.hausdorffMeasure d).restrict T) := by
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, smul_apply, Measure.map_apply_of_aemeasurable hGm hA,
      Measure.restrict_apply' hT, smul_eq_mul, inter_comm, ← image_inter_preimage, inter_comm T]
    exact (hG.mono inter_subset_right).hausdorffMeasure_image_le hd
  refine (lintegral_mono' hle le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, lintegral_map' hH.aemeasurable hGm, smul_eq_mul]

/-- The Hausdorff measure of dimension `2 n` of `ℂⁿ` is a positive multiple of Lebesgue
measure. -/
private theorem exists_hausdorffMeasure_eq_smul_volume_complex (n : ℕ) :
    ∃ κ : ℝ≥0, 0 < κ ∧ (Measure.hausdorffMeasure (2 * n) : Measure (Cn n)) = κ • volume := by
  have h : (2 * n : ℝ) = Module.finrank ℝ (Cn n) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    push_cast
    rfl
  have : (Measure.hausdorffMeasure (2 * n) : Measure (Cn n)).IsAddHaarMeasure := by
    rw [h]
    infer_instance
  exact ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
    Measure.isAddLeftInvariant_eq_smul _ _⟩

/-- The real polynomials are continuous on `ℂᵐ`. -/
private theorem continuous_cEval (p : MvPolynomial (Fin m) ℝ) : Continuous (cEval (m := m) p) :=
  continuous_iff_continuousAt.2 fun _ ↦ (analyticAt_cEval analyticAt_id p).continuousAt

/-- The tube of a polydisc of a chart. -/
private theorem tube_subset_polydisc {R ρ a : ℝ} (hRρ : R ≤ ρ) (k : ℕ) :
    tube n R a k ⊆ polydisc n ρ := fun z hz j ↦ by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  linarith [(hz j).1, (hz j).2.1]

private theorem measurableSet_tube (r a : ℝ) (k : ℕ) : MeasurableSet (tube n r a k) := by
  have h : tube n r a k = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n ↦
      {z : ℂ | |z.re| < r / 2 ∧ |z.im| < r / 2 ∧ |z.im| < a / k}) := by
    ext z
    simp [tube]
  rw [h]
  exact (MeasurableSet.univ_pi fun _ ↦
    (measurableSet_lt Complex.measurable_re.norm measurable_const).inter
      ((measurableSet_lt Complex.measurable_im.norm measurable_const).inter
        (measurableSet_lt Complex.measurable_im.norm measurable_const))).preimage
    (WithLp.measurable_ofLp _ _)

/-- For a fixed degree, the polynomials are bounded on the tube by their supremum on `M`. -/
private theorem exists_norm_cEval_le_of_degree (hM : IsCompact M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k → ∀ B : ℝ, 0 ≤ B →
      (∀ x, |polyFun M p x| ≤ B) → ∀ z ∈ complexTube M (1 / k), ‖cEval p z‖ ≤ C * B := by
  set V := polySpace M k with hV
  have : Module.Finite ℝ (MvPolynomial.restrictTotalDegree (Fin m) ℝ k) := inferInstance
  have : FiniteDimensional ℝ V := by
    rw [hV, polySpace]
    infer_instance
  -- finitely many points separate the functions of `V`
  obtain ⟨s, hs⟩ : ∃ s : Finset M, ∀ f ∈ V, (∀ x ∈ s, f x = 0) → f = 0 := by
    set K : Finset M → Submodule ℝ V := fun s ↦
      ⨅ x ∈ s, LinearMap.ker ((LinearMap.proj x).comp V.subtype) with hK
    have hKmem : ∀ (s : Finset M) (f : V), f ∈ K s ↔ ∀ x ∈ s, (f : M → ℝ) x = 0 := by
      intro s f
      simp [hK, Submodule.mem_iInf]
    obtain ⟨_, ⟨s, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (range K) ⟨_, mem_range_self ∅⟩
    refine ⟨s, fun f hf h0 ↦ by_contra fun hne ↦ ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := Function.ne_iff.1 hne
    classical
    refine hmin _ (mem_range_self (insert x s)) (lt_of_le_of_ne (fun g hg ↦ ?_) fun heq ↦ ?_)
    · rw [hKmem] at hg ⊢
      exact fun y hy ↦ hg y (Finset.mem_insert_of_mem hy)
    · have h1 : (⟨f, hf⟩ : V) ∈ K s := (hKmem _ _).2 h0
      rw [← heq, hKmem] at h1
      exact hx (h1 x (Finset.mem_insert_self _ _))
  set Φ : V →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun x ↦ (LinearMap.proj (x : M)).comp V.subtype
  have hΦinj : LinearMap.ker Φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun f hf ↦ Subtype.ext ?_
    exact hs f f.property fun x hx ↦ congrFun hf ⟨x, hx⟩
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective hΦinj
  set b := Module.finBasis ℝ V
  set Θ : (s → ℝ) →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    LinearMap.toContinuousLinearMap (b.equivFun.toLinearMap.comp Ψ)
  have hlift : ∀ i, ∃ q : MvPolynomial (Fin m) ℝ, q.totalDegree ≤ k ∧ polyFun M q = b i := by
    intro i
    obtain ⟨q, hq, hqe⟩ := Submodule.mem_map.1 (b i).property
    exact ⟨q, (MvPolynomial.mem_restrictTotalDegree _ _ _).1 hq, hqe⟩
  choose q _ hqb using hlift
  -- the basis is bounded on the tube
  have hbdd : ∀ i, ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ complexTube M (1 / k), ‖cEval (q i) z‖ ≤ D := by
    intro i
    have hb1 : Bornology.IsBounded (thickening (1 / (k : ℝ)) (toCn '' M)) :=
      (hM.image continuous_toCn).isBounded.thickening
    obtain ⟨D, hD⟩ := hb1.isCompact_closure.exists_bound_of_continuousOn
      (continuous_cEval (q i)).continuousOn
    exact ⟨max D 0, le_max_right _ _, fun z hz ↦
      (hD z (subset_closure hz.2)).trans (le_max_left _ _)⟩
  choose D hD0 hD using hbdd
  refine ⟨‖Θ‖ * ∑ i, D i, mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ hD0 i),
    fun p hp B hB0 hB z hz ↦ ?_⟩
  set f : V := ⟨polyFun M p, Submodule.mem_map_of_mem
    ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 hp)⟩
  set c := b.equivFun f
  have hcb : ∀ i, |c i| ≤ ‖Θ‖ * B := by
    intro i
    have h1 : Θ (Φ f) = c := by
      change b.equivFun (Ψ (Φ f)) = c
      rw [← LinearMap.comp_apply Ψ, hΨ, LinearMap.id_apply]
    have h2 : ‖Φ f‖ ≤ B := (pi_norm_le_iff_of_nonneg hB0).2 fun x ↦ by
      rw [Real.norm_eq_abs]
      exact hB x
    rw [← Real.norm_eq_abs, ← h1]
    exact (norm_le_pi_norm _ i).trans (Θ.le_opNorm_of_le h2)
  have hmem : p - ∑ i, c i • q i ∈ idealOf M := by
    intro x hx
    have h1 : polyFun M (p - ∑ i, c i • q i) = 0 := by
      rw [map_sub, map_sum, sub_eq_zero]
      have h2 : ∑ i, c i • b i = f := b.sum_equivFun f
      have h3 := congrArg Subtype.val h2
      rw [Submodule.coe_sum] at h3
      change (∑ i, c i • (b i : M → ℝ)) = polyFun M p at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hqb]
    exact congrFun h1 ⟨x, hx⟩
  have h1 : cEval p z = ∑ i, c i • cEval (q i) z := by
    have h2 := hz.1 _ hmem
    rw [map_sub, map_sum, sub_eq_zero] at h2
    exact h2.trans (Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _)
  rw [h1]
  calc ‖∑ i, c i • cEval (q i) z‖ ≤ ∑ i, ‖Θ‖ * B * D i := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hcb i) (hD i z hz) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hB0)
    _ = (‖Θ‖ * ∑ i, D i) * B := by
      rw [← Finset.mul_sum]
      ring

/-- **Theorem 10**, with the exponents `1 ≤ q < ∞` of the remark that follows it. The volume of
`X` is the Hausdorff measure of dimension `2n`. -/
theorem theorem10 (hM : IsCompact M) (h : IsNonsingularVariety n M) :
    ∃ (C : ℝ≥0) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k → ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k →
      ∀ q : ℝ, 1 ≤ q →
        ∫⁻ z in complexTube M (1 / k), ENNReal.ofReal (‖cEval p z‖ ^ q)
            ∂Measure.hausdorffMeasure (2 * n) ≤
          C ^ q * ((k : ℝ≥0∞) ^ n)⁻¹ * ∫⁻ x, ENNReal.ofReal (|polyFun M p x| ^ q) ∂vol n M := by
  obtain ⟨θ, hθ0, hθ1, H1⟩ :=
    exists_setIntegral_tube_chart_le hM h.isSmoothSubmanifold h.hasAlgebraicDimLE
  obtain ⟨ρ, hρ, hρ1, hcov⟩ := exists_cover hM h
  obtain ⟨C₁, hC₁, Htube⟩ := H1 ρ hρ hρ1 2 two_pos
  have hθρ : θ * ρ ≤ ρ := mul_le_of_le_one_left hρ.le hθ1.le
  obtain ⟨t, P, g, G, hG, k₀, hk₀, hk⟩ := hcov (θ * ρ / 4) (by positivity)
  obtain ⟨κ, -, hκ⟩ := exists_hausdorffMeasure_eq_smul_volume_complex n
  have : IsFiniteMeasure (vol n M) := isFiniteMeasure_vol hM h.isSmoothSubmanifold
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℝ≥0, 1 ≤ N ∧ t.card * 2 ^ (2 * n) * κ ≤ N :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  refine ⟨N * C₁.toNNReal, k₀, fun k hkk p hp q hq ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hkk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  obtain ⟨-, hcover⟩ := hk k hkk
  set H : Cn m → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖cEval p z‖ ^ q)
  have hHm : Measurable H :=
    ((continuous_cEval p).norm.rpow_const fun _ ↦ Or.inr hq0).measurable.ennreal_ofReal
  set T := tube n (θ * ρ) 2 k
  have hTρ : T ⊆ polydisc n ρ := tube_subset_polydisc hθρ k
  have hsub : complexTube M (1 / k) ⊆ ⋃ a : t, G a '' T := by
    intro z hz
    obtain ⟨a, hat, w, hzw, hw, hwim⟩ := hcover z hz
    refine mem_iUnion.2 ⟨⟨a, hat⟩, w, fun j ↦ ?_, hzw.symm⟩
    have h1 := (Complex.abs_re_le_norm (w j)).trans_lt (hw j)
    have h2 := (Complex.abs_im_le_norm (w j)).trans_lt (hw j)
    have h3 : 0 < θ * ρ := mul_pos hθ0 hρ
    refine ⟨by linarith, by linarith, (hwim j).trans ?_⟩
    exact div_lt_div_of_pos_right one_lt_two hk0
  set J := ∫ x, |polyFun M p x| ^ q ∂vol n M
  have hpq : Continuous fun x : M ↦ |polyFun M p x| ^ q :=
    ((contDiff_eval p).continuous.comp continuous_subtypeVal).abs.rpow_const fun _ ↦ Or.inr hq0
  have hJE : ∫⁻ x, ENNReal.ofReal (|polyFun M p x| ^ q) ∂vol n M = ENNReal.ofReal J :=
    (ofReal_integral_eq_lintegral_ofReal
      (hpq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ ↦ by positivity)).symm
  have hone : ∀ a : t, ∫⁻ z in G a '' T, H z ∂Measure.hausdorffMeasure (2 * n) ≤
      (2 : ℝ≥0∞) ^ (2 * n) * κ * ENNReal.ofReal (C₁ ^ q * ((k : ℝ) ^ n)⁻¹ * J) := by
    intro a
    have hc := (hG a a.property).2
    have hlip : LipschitzOnWith 2 (G a) T :=
      (LipschitzOnWith.of_dist_le_mul (K := 2) fun x hx y hy ↦ by
        exact_mod_cast hc.dist_le_complex x hx y hy).mono hTρ
    refine (setLIntegral_hausdorff_image_le (measurableSet_tube _ _ _) hlip (by positivity)
      hHm).trans ?_
    have h2 : (2 : ℝ≥0∞) ^ (2 * (n : ℝ)) = 2 ^ (2 * n) := by
      rw [← ENNReal.rpow_natCast]
      push_cast
      rfl
    rw [h2, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [hκ, Measure.restrict_smul, lintegral_smul_measure]
    refine mul_le_mul_right ?_ _
    have hcont : ContinuousOn (fun w ↦ ‖cEval p (G a w)‖ ^ q) (polydisc n ρ) :=
      ((continuous_cEval p).comp_continuousOn hc.analyticOnNhd.continuousOn).norm.rpow_const
        fun _ _ ↦ Or.inr hq0
    have hint : IntegrableOn (fun w ↦ ‖cEval p (G a w)‖ ^ q) T :=
      (hcont.integrableOn_compact (isCompact_polydisc n ρ)).mono_set hTρ
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (Htube _ _ _ _ hc k hk1 p hp q hq)
  have hsum : ∫⁻ z in complexTube M (1 / k), H z ∂Measure.hausdorffMeasure (2 * n) ≤
      t.card * ((2 : ℝ≥0∞) ^ (2 * n) * κ * ENNReal.ofReal (C₁ ^ q * ((k : ℝ) ^ n)⁻¹ * J)) := by
    refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans ?_)
    rw [tsum_fintype]
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ hone a).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  refine hsum.trans ?_
  have hNq : (t.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 * n) * κ) ≤ (N : ℝ≥0∞) ^ q := by
    have h1 : (t.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 * n) * κ) ≤ N := by
      rw [← mul_assoc]
      exact_mod_cast hN2
    refine h1.trans ?_
    conv_lhs => rw [← ENNReal.rpow_one N]
    exact ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hq
  have hsplit : ENNReal.ofReal (C₁ ^ q * ((k : ℝ) ^ n)⁻¹ * J) =
      (C₁.toNNReal : ℝ≥0∞) ^ q * ((k : ℝ≥0∞) ^ n)⁻¹ * ENNReal.ofReal J := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hC₁0 hq0, ENNReal.ofReal_inv_of_pos (pow_pos hk0 n),
      ENNReal.ofReal_pow hk0.le, ENNReal.ofReal_natCast]
    rfl
  rw [hJE, hsplit, ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hq0]
  refine le_of_eq_of_le (by ring) (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hNq _) _) _)

/-- **Theorem 10**, `q = ∞`. -/
theorem theorem10_sup (hM : IsCompact M) (h : IsNonsingularVariety n M) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k →
      ∀ B : ℝ, (∀ x, |polyFun M p x| ≤ B) → ∀ z ∈ complexTube M (1 / k), ‖cEval p z‖ ≤ C * B := by
  obtain ⟨θ, hθ0, hθ1, H1⟩ :=
    exists_setIntegral_tube_chart_le hM h.isSmoothSubmanifold h.hasAlgebraicDimLE
  obtain ⟨ρ, hρ, hρ1, hcov⟩ := exists_cover hM h
  obtain ⟨C₁, hC₁, Htube⟩ := H1 ρ hρ hρ1 2 two_pos
  have hθρ : θ * ρ ≤ ρ := mul_le_of_le_one_left hρ.le hθ1.le
  have hR : 0 < θ * ρ := mul_pos hθ0 hρ
  obtain ⟨t, P, g, G, hG, k₀, -, hk⟩ := hcov (θ * ρ / 8) (by positivity)
  have : IsFiniteMeasure (vol n M) := isFiniteMeasure_vol hM h.isSmoothSubmanifold
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  choose Cs hCs0 hCs using fun k : ℕ ↦ exists_norm_cEval_le_of_degree (M := M) hM k
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range k₀, Cs j := Finset.sum_nonneg fun j _ ↦ hCs0 j
  refine ⟨(∑ j ∈ Finset.range k₀, Cs j) + C₁, fun k hk1 p hp B hB z hz ↦ ?_⟩
  have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  -- the tube is empty if `M` is
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, -⟩ := mem_thickening_iff.1 hz.2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨x₀, hx₀⟩)
  rcases lt_or_ge k k₀ with hkk | hkk
  · refine (hCs k p hp B hB0 hB z hz).trans (mul_le_mul_of_nonneg_right ?_ hB0)
    exact (Finset.single_le_sum (fun j _ ↦ hCs0 j) (Finset.mem_range.2 hkk)).trans
      (le_add_of_nonneg_right hC₁0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hsum0) hB0)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨hkR, hcover⟩ := hk k hkk
  obtain ⟨a, hat, w, rfl, hw, hwim⟩ := hcover z hz
  have hc := (hG a hat).2
  set F : Cn n → ℂ := fun w ↦ cEval p (G a w)
  change ‖F w‖ ≤ C₁ * B
  have hFa : AnalyticOnNhd ℂ F (polydisc n ρ) := fun u hu ↦
    analyticAt_cEval (hc.analyticOnNhd u hu) p
  set T := tube n (θ * ρ) 2 k
  have hTρ : T ⊆ polydisc n ρ := tube_subset_polydisc hθρ k
  have h2k : (2 : ℝ) / k = 2 * (1 / k) := by ring
  have hpolyT : {u : Cn n | ∀ j, ‖u j - w j‖ ≤ 1 / k} ⊆ T := by
    intro u hu j
    have h1 : ‖u j‖ ≤ θ * ρ / 4 := by
      linarith [norm_le_norm_add_norm_sub' (u j) (w j), hu j, hw j]
    have h2 : |(u j).im| < 2 / k := by
      have h3 := (Complex.abs_im_le_norm (u j - w j)).trans (hu j)
      rw [Complex.sub_im] at h3
      rw [h2k]
      linarith [abs_sub_abs_le_abs_sub (u j).im (w j).im, hwim j]
    exact ⟨by linarith [Complex.abs_re_le_norm (u j)], by linarith [Complex.abs_im_le_norm (u j)],
      h2⟩
  obtain ⟨V, hV1, hVv⟩ : ∃ V : ℝ, 1 ≤ V ∧ (k : ℝ) ^ n * (vol n M).real univ ≤ V :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  -- the estimate in `L^q`
  have hq : ∀ q : ℝ, 1 ≤ q → ‖F w‖ ≤ C₁ * B * V ^ q⁻¹ := by
    intro q hq
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    have h1 := norm_rpow_le_lintegral_openPolydisc (F := F) (c := w) (δ := 1 / k) (q := q)
      (by positivity) hq0.le fun u hu ↦ hFa u (hTρ (hpolyT hu))
    have hint : IntegrableOn (fun u ↦ ‖F u‖ ^ q) T :=
      ((hFa.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hq0.le).integrableOn_compact
        (isCompact_polydisc n ρ)).mono_set hTρ
    have h2 : ∫⁻ u in openPolydisc w (1 / k), ENNReal.ofReal (‖F u‖ ^ q) ≤
        ENNReal.ofReal (∫ u in T, ‖F u‖ ^ q) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
      exact lintegral_mono_set fun u hu ↦ hpolyT fun j ↦ (hu j).le
    have h3 := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity)).1
      (h1.trans h2)
    have hpq : Continuous fun x : M ↦ |polyFun M p x| ^ q :=
      ((contDiff_eval p).continuous.comp continuous_subtypeVal).abs.rpow_const
        fun _ ↦ Or.inr hq0.le
    have h4 : ∫ x, |polyFun M p x| ^ q ∂vol n M ≤ (vol n M).real univ * B ^ q := by
      refine (integral_mono (hpq.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const (B ^ q))
        fun x ↦ Real.rpow_le_rpow (abs_nonneg _) (hB x) hq0.le).trans_eq ?_
      rw [integral_const, smul_eq_mul]
    have h5 : ((k : ℝ) ^ (2 * n))⁻¹ * ‖F w‖ ^ q ≤ (Real.pi * (1 / k) ^ 2) ^ n * ‖F w‖ ^ q := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [pow_mul, ← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ n
      rw [one_div, inv_pow]
      exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
    have h6 : ‖F w‖ ^ q ≤ C₁ ^ q * V * B ^ q := by
      have h7 := h5.trans (h3.trans ((Htube _ _ _ _ hc k hk1 p hp q hq).trans
        (mul_le_mul_of_nonneg_left h4 (by positivity))))
      rw [inv_mul_le_iff₀ (pow_pos hk0 _)] at h7
      refine h7.trans ?_
      have h8 : (k : ℝ) ^ (2 * n) * (C₁ ^ q * ((k : ℝ) ^ n)⁻¹ * ((vol n M).real univ * B ^ q))
          = C₁ ^ q * ((k : ℝ) ^ n * (vol n M).real univ) * B ^ q := by
        rw [two_mul, pow_add]
        field_simp
      rw [h8]
      gcongr
    have h9 := Real.rpow_le_rpow (by positivity) h6 (inv_nonneg.2 hq0.le)
    have hV0 : 0 ≤ V := zero_le_one.trans hV1
    rw [Real.rpow_rpow_inv (norm_nonneg _) hq0.ne', Real.mul_rpow (by positivity)
      (by positivity), Real.mul_rpow (by positivity) hV0, Real.rpow_rpow_inv hC₁0 hq0.ne',
      Real.rpow_rpow_inv hB0 hq0.ne'] at h9
    exact h9.trans_eq (by ring)
  -- `q → ∞`
  have hlim : Tendsto (fun q : ℝ ↦ C₁ * B * V ^ q⁻¹) atTop (𝓝 (C₁ * B * V ^ (0 : ℝ))) :=
    ((Real.continuousAt_const_rpow (zero_lt_one.trans_le hV1).ne').tendsto.comp
      tendsto_inv_atTop_zero).const_mul _
  rw [Real.rpow_zero, mul_one] at hlim
  exact ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hq)

/-- The Hausdorff integral on the image of a chart dominates the integral on the parameters,
because the projection is Lipschitz with constant `1`. -/
private theorem setLIntegral_chart_le_image {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n}
    {g : Rn n → Rn m} {G : Cn n → Cn m} (hc : IsComplexChart M a ρ P g G) {E : Set (Cn n)}
    (hE : MeasurableSet E) (hEρ : E ⊆ polydisc n ρ) {d : ℝ} (hd : 0 ≤ d) (H : Cn m → ℝ≥0∞) :
    ∫⁻ w in E, H (G w) ∂Measure.hausdorffMeasure d ≤
      ∫⁻ z in G '' E, H z ∂Measure.hausdorffMeasure d := by
  set Q : Cn m → Cn n := fun z ↦ cproj P (z - toCn a) with hQ
  have hQG : ∀ w ∈ E, Q (G w) = w := fun w hw ↦ cproj_chart hc (hEρ hw)
  have hQlip : LipschitzWith 1 Q := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hQ]
    dsimp only
    rw [← map_sub, sub_sub_sub_cancel_right]
    exact norm_cproj_le hc.norm_le _
  have hGinj : InjOn G E := fun x hx y hy hxy ↦ by rw [← hQG x hx, ← hQG y hy, hxy]
  have hGcont : ContinuousOn G E := hc.analyticOnNhd.continuousOn.mono hEρ
  have hGE : MeasurableSet (G '' E) := hE.image_of_continuousOn_injOn hGcont hGinj
  have hle : (Measure.hausdorffMeasure d).restrict E ≤
      Measure.map Q ((Measure.hausdorffMeasure d).restrict (G '' E)) := by
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [Measure.map_apply hQlip.continuous.measurable hA, Measure.restrict_apply hA,
      Measure.restrict_apply (hQlip.continuous.measurable hA)]
    have h1 : A ∩ E = Q '' (G '' (A ∩ E)) := by
      rw [image_image]
      have h3 : (A ∩ E).EqOn (fun w ↦ Q (G w)) id := fun w hw ↦ hQG w hw.2
      rw [h3.image_eq, image_id]
    have h2 : G '' (A ∩ E) ⊆ Q ⁻¹' A ∩ G '' E := by
      rintro _ ⟨w, ⟨hwA, hwE⟩, rfl⟩
      exact ⟨by rwa [mem_preimage, hQG w hwE], mem_image_of_mem G hwE⟩
    conv_lhs => rw [h1]
    refine (hQlip.hausdorffMeasure_image_le hd _).trans ?_
    rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul]
    exact measure_mono h2
  refine (lintegral_mono' hle le_rfl).trans
    ((lintegral_map_le _ hQlip.continuous.aemeasurable).trans_eq ?_)
  refine setLIntegral_congr_fun hGE ?_
  rintro _ ⟨w, hw, rfl⟩
  change H (G (Q (G w))) = H (G w)
  rw [hQG w hw]

/-- The value of `p ^ 2` at the points of `M` of a chart is controlled by the mean of `|p| ^ 2` in
the tube: the estimate of Lemma 8 in a chart. -/
private theorem setLIntegral_ball_sq_le {C₃ : ℝ≥0}
    (Hvol : ∀ (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g → ∀ r ≤ ρ, ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ y in {y : M | dist (y : Rn m) a ≤ r}, F y ∂vol n M ≤ C₃ * ∫⁻ u in cube n r, F (g u))
    {κ : ℝ≥0} (hκ0 : 0 < κ)
    (hκ : (Measure.hausdorffMeasure (2 * n) : Measure (Cn n)) = κ • volume)
    {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} {G : Cn n → Cn m}
    (hc : IsComplexChart M a ρ P g G)
    (hGV : G '' polydisc n ρ ⊆ complexification M) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hδ : δ = 1 / (4 * (n + 1) * k)) (hδρ : δ ≤ ρ / 4) (p : MvPolynomial (Fin m) ℝ) :
    ∫⁻ x in {x : M | dist (x : Rn m) a ≤ ρ / 4}, ENNReal.ofReal (polyFun M p x ^ 2) ∂vol n M ≤
      C₃ * ENNReal.ofReal ((4 * (n + 1)) ^ (2 * n)) * (κ : ℝ≥0∞)⁻¹ *
        (k : ℝ≥0∞) ^ n * ∫⁻ z in complexTube M (1 / k), ENNReal.ofReal (‖cEval p z‖ ^ 2)
          ∂Measure.hausdorffMeasure (2 * n) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  set F : Cn n → ℂ := fun z ↦ cEval p (G z) with hF
  have hFa : AnalyticOnNhd ℂ F (polydisc n ρ) := fun z hz ↦
    analyticAt_cEval (hc.analyticOnNhd z hz) p
  set e : Rn m → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p with he
  set H : Cn n → ℝ≥0∞ := polyWeight ρ 2 F with hH
  have hHm : Measurable H := measurable_polyWeight zero_le_two hFa
  set c : ℝ := (Real.pi * δ ^ 2) ^ n with hcdef
  have hc0 : 0 < c := by positivity
  -- the value at a point of the chart
  have hpt : ∀ x ∈ {x : M | dist (x : Rn m) a ≤ ρ / 4},
      ENNReal.ofReal (polyFun M p x ^ 2) ≤ (ENNReal.ofReal c)⁻¹ *
        ∫⁻ w in openPolydisc (toCn (P ((x : Rn m) - a))) δ, H w := by
    intro x hx
    obtain ⟨hu, hgu⟩ := hc.toIsGraphChart.proj_mem_cube x.property
      (show ρ / 4 ≤ ρ by linarith) hx
    set u := P ((x : Rn m) - a)
    have huρ : u ∈ cube n ρ := fun j ↦ (hu j).trans (by linarith)
    have hsub : ∀ z : Cn n, (∀ j, ‖z j - toCn u j‖ ≤ δ) → z ∈ polydisc n ρ := by
      intro z hz j
      have h1 : ‖(toCn u : Cn n) j‖ ≤ ρ / 4 := by simpa [toCn] using hu j
      linarith [norm_le_norm_add_norm_sub' (z j) (toCn u j), hz j]
    have h1 := norm_rpow_le_lintegral_openPolydisc (F := F) (c := toCn u) hδ0 zero_le_two
      fun z hz ↦ hFa z (hsub z hz)
    have h2 : ∫⁻ w in openPolydisc (toCn u) δ, ENNReal.ofReal (‖F w‖ ^ (2 : ℝ)) =
        ∫⁻ w in openPolydisc (toCn u) δ, H w := by
      refine setLIntegral_congr_fun (isOpen_openPolydisc _ _).measurableSet fun z hz ↦ ?_
      simp only [hH, polyWeight, indicator_of_mem (hsub z fun j ↦ (hz j).le)]
    have h3 : ‖F (toCn u)‖ ^ (2 : ℝ) = polyFun M p x ^ 2 := by
      have h4 : F (toCn u) = (e x : ℂ) := by
        simp only [hF, hc.real u huρ, hgu, cEval_toCn, he]
      rw [h4, Complex.norm_real, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rfl
    rw [h2, h3, ← hcdef, ENNReal.ofReal_mul hc0.le] at h1
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hc0).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h1
  refine (setLIntegral_mono' (isClosed_le (continuous_subtypeVal.dist continuous_const)
    continuous_const).measurableSet hpt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc0).ne')]
  refine (mul_le_mul_right (setLIntegral_ball_openPolydisc_le Hvol hc.toIsGraphChart
    (show ρ / 4 ≤ ρ by linarith) hδ0.le hHm) _).trans ?_
  -- the integral on the neighbourhood of the cube
  set E : Set (Cn n) := {w | ∀ j, |(w j).re| < ρ / 4 + δ ∧ |(w j).im| < δ} with hE
  have hEm : MeasurableSet E := by
    have h : E = ⋂ j, {w : Cn n | |(w j).re| < ρ / 4 + δ} ∩ {w : Cn n | |(w j).im| < δ} := by
      ext w
      simp [hE]
    rw [h]
    refine .iInter fun j ↦ .inter ?_ ?_
    · exact (isOpen_lt (Complex.continuous_re.comp (PiLp.continuous_apply 2 _ j)).abs
        continuous_const).measurableSet
    · exact (isOpen_lt (Complex.continuous_im.comp (PiLp.continuous_apply 2 _ j)).abs
        continuous_const).measurableSet
  have hEρ : E ⊆ polydisc n ρ := fun w hw j ↦ by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    linarith [(hw j).1, (hw j).2]
  set T := ∫⁻ z in complexTube M (1 / k), ENNReal.ofReal (‖cEval p z‖ ^ 2)
    ∂Measure.hausdorffMeasure (2 * n)
  have hGE : G '' E ⊆ complexTube M (1 / k) := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hGV (mem_image_of_mem G (hEρ hw)), mem_thickening_iff.2 ?_⟩
    have hre : reV w ∈ cube n ρ := fun j ↦ by
      change |(w j).re| ≤ ρ
      linarith [(hw j).1]
    have hrec : toCn (reV w) ∈ polydisc n ρ := fun j ↦ by simpa [toCn] using hre j
    refine ⟨_, mem_image_of_mem toCn (hc.mem _ hre), ?_⟩
    rw [← hc.real _ hre]
    refine (hc.dist_le_complex w (hEρ hw) _ hrec).trans_lt ?_
    have h1 : ‖w - toCn (reV w)‖ ≤ (n + 1) * δ := by
      refine norm_le_succ_mul hδ0.le fun j ↦ ?_
      have h2 : (w - toCn (reV w)) j = (w j).im * Complex.I := by
        apply Complex.ext <;> simp [toCn, reV]
      rw [h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      exact (hw j).2.le
    have h3 : 2 * ((n + 1) * δ) = 1 / (2 * k) := by
      rw [hδ]
      field_simp
      ring
    rw [dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans_lt (h3 ▸ ?_)
    exact one_div_lt_one_div_of_lt hk0 (by linarith)
  have hint : ∫⁻ w in E, H w ≤ (κ : ℝ≥0∞)⁻¹ * T := by
    have h1 : ∫⁻ w in E, H w ∂Measure.hausdorffMeasure (2 * n) ≤ T := by
      have h2 : ∫⁻ w in E, H w ∂Measure.hausdorffMeasure (2 * n) =
          ∫⁻ w in E, ENNReal.ofReal (‖cEval p (G w)‖ ^ 2)
            ∂Measure.hausdorffMeasure (2 * n) := by
        refine setLIntegral_congr_fun hEm fun w hw ↦ ?_
        simp only [hH, polyWeight, indicator_of_mem (hEρ hw), Real.rpow_two, hF]
      rw [h2]
      exact (setLIntegral_chart_le_image hc hEm hEρ (by positivity)
        fun z ↦ ENNReal.ofReal (‖cEval p z‖ ^ 2)).trans (lintegral_mono_set hGE)
    rw [hκ, Measure.restrict_smul, lintegral_smul_measure] at h1
    have hκ' : (κ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hκ0.ne'
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hκ')
      (Or.inl ENNReal.coe_ne_top), mul_comm]
    exact h1
  -- the constants
  have hconst : (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal ((2 * δ) ^ n) ≤
      ENNReal.ofReal ((4 * (n + 1)) ^ (2 * n)) * (k : ℝ≥0∞) ^ n := by
    rw [← ENNReal.ofReal_inv_of_pos hc0, ← ENNReal.ofReal_mul (inv_nonneg.2 hc0.le),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hk0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hc0]
    have h1 : 2 * δ ≤ Real.pi * δ ^ 2 * ((4 * (n + 1)) ^ 2 * k) := by
      have h2 : Real.pi * δ ^ 2 * ((4 * (n + 1)) ^ 2 * k) = Real.pi * (4 * (n + 1)) * δ := by
        rw [hδ]
        field_simp
      rw [h2]
      refine mul_le_mul_of_nonneg_right ?_ hδ0.le
      nlinarith [Real.pi_gt_three, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine (pow_le_pow_left₀ (by positivity) h1 n).trans_eq ?_
    rw [hcdef, pow_mul, ← mul_pow ((4 * ((n : ℝ) + 1)) ^ 2), ← mul_pow]
  calc (ENNReal.ofReal c)⁻¹ * (C₃ * (ENNReal.ofReal ((2 * δ) ^ n) * ∫⁻ w in E, H w))
      = C₃ * ((ENNReal.ofReal c)⁻¹ * ENNReal.ofReal ((2 * δ) ^ n)) * ∫⁻ w in E, H w := by ring
    _ ≤ C₃ * (ENNReal.ofReal ((4 * (n + 1)) ^ (2 * n)) * (k : ℝ≥0∞) ^ n) *
          ((κ : ℝ≥0∞)⁻¹ * T) := mul_le_mul' (mul_le_mul_right hconst _) hint
    _ = C₃ * ENNReal.ofReal ((4 * (n + 1)) ^ (2 * n)) * (κ : ℝ≥0∞)⁻¹ *
          (k : ℝ≥0∞) ^ n * T := by ring

/-- **Lemma 8**: the integral of `|p|²` on `M` is at most a constant times its mean in the tube of
radius `1 / k`. The degree of `p` plays no role: only the volume of the tube and the subharmonicity
of `|p|²` are used. -/
theorem lemma8 (hM : IsCompact M) (h : IsNonsingularVariety n M) :
    ∃ (C : ℝ≥0) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k → ∀ p : MvPolynomial (Fin m) ℝ,
      Measure.hausdorffMeasure (2 * n) (complexTube M (1 / k)) *
          ∫⁻ x, ENNReal.ofReal (polyFun M p x ^ 2) ∂vol n M ≤
        C * ∫⁻ z in complexTube M (1 / k), ENNReal.ofReal (‖cEval p z‖ ^ 2)
            ∂Measure.hausdorffMeasure (2 * n) := by
  obtain ⟨ρ, hρ, -, hchart⟩ := h.exists_complexTube_subset hM
  obtain ⟨C₃, Hvol⟩ := exists_lintegral_le_chart m n
  obtain ⟨κ, hκ0, hκ⟩ := exists_hausdorffMeasure_eq_smul_volume_complex n
  obtain ⟨Cv, kv, Hv⟩ := theorem10 hM h
  choose! P g G hc hGV _ _ _ using hchart
  have : IsFiniteMeasure (vol n M) := isFiniteMeasure_vol hM h.isSmoothSubmanifold
  obtain ⟨t, htM, htfin, htc⟩ := finite_cover_balls_of_compact hM (e := ρ / 4) (by positivity)
  set s := htfin.toFinset
  set A : ℝ≥0∞ := C₃ * ENNReal.ofReal ((4 * (n + 1)) ^ (2 * n)) * (κ : ℝ≥0∞)⁻¹
  have hAtop : A ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) ?_
    exact ENNReal.inv_ne_top.2 (by exact_mod_cast hκ0.ne')
  set B : ℝ≥0∞ := Cv * vol n M univ * (s.card * A) with hB
  have hBtop : B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hAtop)
  have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ kv ≤ k ∧ 1 / (k : ℝ) ≤ ρ :=
    (eventually_ge_atTop 1).and ((eventually_ge_atTop kv).and
      (tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const hρ))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  refine ⟨B.toNNReal, k₀, fun k hk p ↦ ?_⟩
  obtain ⟨hk1, hkv, hkρ⟩ := hk₀ k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  rw [ENNReal.coe_toNNReal hBtop]
  set T := ∫⁻ z in complexTube M (1 / k), ENNReal.ofReal (‖cEval p z‖ ^ 2)
    ∂Measure.hausdorffMeasure (2 * n)
  -- the volume of the tube
  have hvol : Measure.hausdorffMeasure (2 * n) (complexTube M (1 / k)) ≤
      Cv * ((k : ℝ≥0∞) ^ n)⁻¹ * vol n M univ := by
    have h1 := Hv k hkv 1 (by simp) 1 le_rfl
    have h2 : ∀ z : Cn m, ENNReal.ofReal (‖cEval 1 z‖ ^ (1 : ℝ)) = 1 := fun z ↦ by
      simp [cEval]
    have h3 : ∀ x : M, ENNReal.ofReal (|polyFun M 1 x| ^ (1 : ℝ)) = 1 := fun x ↦ by
      simp [polyFun]
    simpa only [h2, h3, setLIntegral_one, lintegral_one, ENNReal.rpow_one,
      Measure.restrict_apply_univ] using h1
  -- the integral on `M`
  set δ : ℝ := 1 / (4 * (n + 1) * k) with hδ
  have hδρ : δ ≤ ρ / 4 := by
    have h1 : δ ≤ 1 / k / 4 := by
      rw [hδ, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hk0.le]
    linarith
  have hM2 : ∫⁻ x, ENNReal.ofReal (polyFun M p x ^ 2) ∂vol n M ≤
      s.card * A * (k : ℝ≥0∞) ^ n * T := by
    have hcover : (univ : Set M) ⊆ ⋃ a : s, {x : M | dist (x : Rn m) a ≤ ρ / 4} := by
      intro x _
      obtain ⟨a, hat, hxa⟩ : ∃ a ∈ t, (x : Rn m) ∈ ball a (ρ / 4) := by
        simpa using htc x.property
      exact mem_iUnion.2 ⟨⟨a, htfin.mem_toFinset.2 hat⟩, (mem_ball.1 hxa).le⟩
    rw [← setLIntegral_univ]
    refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le _ _).trans ?_)
    rw [tsum_fintype]
    refine (Finset.sum_le_card_nsmul _ _ (A * (k : ℝ≥0∞) ^ n * T) fun a _ ↦ ?_).trans_eq ?_
    · have haM : (a : Rn m) ∈ M := htM (htfin.mem_toFinset.1 a.property)
      exact setLIntegral_ball_sq_le Hvol hκ0 hκ (hc a haM) (hGV a haM) hk1 hδ hδρ p
    · rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring
  have hkn : ((k : ℝ≥0∞) ^ n)⁻¹ * (k : ℝ≥0∞) ^ n = 1 :=
    ENNReal.inv_mul_cancel (pow_ne_zero _ (by exact_mod_cast (zero_lt_one.trans_le hk1).ne'))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  refine (mul_le_mul' hvol hM2).trans_eq ?_
  calc Cv * ((k : ℝ≥0∞) ^ n)⁻¹ * vol n M univ * (s.card * A * (k : ℝ≥0∞) ^ n * T)
      = B * T * (((k : ℝ≥0∞) ^ n)⁻¹ * (k : ℝ≥0∞) ^ n) := by
        rw [hB]
        ring
    _ = B * T := by rw [hkn, mul_one]

end RealSampling
