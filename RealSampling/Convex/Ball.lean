/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Convex.Cube
public import RealSampling.Convex.Sphere

/-!
# Comparison balls

The upper bound for the kernel of a ball, `exists_sq_eval_le_ball`, used for Theorem 4 of Berman and
Ortega-Cerdà. Near the centre it follows from a cube inside the ball; near the boundary from the
one-variable bound along the radii, the bound for the sphere and polar coordinates. See
`blueprint/M12_Convex.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {n : ℕ}

/-! ## The ball -/

/-- The bound near the centre of the unit ball, from a cube inside the ball. -/
private lemma sq_eval_le_of_norm_le_half (hn : 1 ≤ n) {Ci : ℝ} (hCi0 : 0 ≤ Ci) {k : ℕ}
    (hCi : ∀ p : Polynomial ℝ, p.natDegree ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      √(1 - t ^ 2) * p.eval t ^ 2 ≤ Ci * k * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ k) {x : Rn n} (hx : ‖x‖ ≤ 1 / 2) :
    MvPolynomial.eval (fun i ↦ x i) p ^ 2 ≤ (Ci * (1 / (4 * √n))⁻¹) ^ n * (k : ℝ) ^ n *
      ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2 := by
  set h : ℝ := 1 / (4 * √n) with hh
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hh0 : 0 < h := by positivity
  have hint : IntegrableOn (fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) p ^ 2) (ball 0 1) :=
    (((continuous_eval_coord p).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Rn n) 1)).mono_set ball_subset_closedBall
  have hbox := sq_eval_le_box hCi0 hCi hh0 n p hp (fun i ↦ x i)
  set B : Set (Fin n → ℝ) := Set.pi univ (fun i ↦ Icc (x i - h) (x i + h))
  have hsub : ∫ z in B, MvPolynomial.eval z p ^ 2 ≤
      ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2 := by
    have hmp := PiLp.volume_preserving_toLp (Fin n)
    have hme : MeasurableEmbedding (WithLp.toLp 2 : (Fin n → ℝ) → Rn n) :=
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    have hsub' : B ⊆ WithLp.toLp 2 ⁻¹' ball (0 : Rn n) 1 := by
      intro z hz
      rw [mem_preimage, mem_ball_zero_iff]
      have h1 : ‖(WithLp.toLp 2 z : Rn n) - x‖ ≤ 1 / 4 := by
        have h2 : ‖(WithLp.toLp 2 z : Rn n) - x‖ ^ 2 ≤ (1 / 4) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have h3 : ∀ i, ((WithLp.toLp 2 z : Rn n) - x) i ^ 2 ≤ h ^ 2 := by
            intro i
            have h4 := hz i (mem_univ i)
            rw [PiLp.sub_apply]
            exact sq_le_sq' (by simp only; linarith [h4.1]) (by simp only; linarith [h4.2])
          refine (Finset.sum_le_sum fun i _ ↦ h3 i).trans_eq ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hh,
            div_pow, mul_pow, Real.sq_sqrt hn0.le]
          field_simp
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h2
      have := norm_le_norm_sub_add (WithLp.toLp 2 z : Rn n) x
      linarith
    have h5 := hmp.setIntegral_preimage_emb hme
      (fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) p ^ 2) (ball 0 1)
    rw [← h5]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub')
    exact (hmp.integrableOn_comp_preimage hme).2 hint
  refine hbox.trans ?_
  rw [← mul_pow, mul_right_comm Ci]
  exact mul_le_mul_of_nonneg_left hsub (by positivity)

/-- Polar coordinates for the square of a polynomial on the unit ball. -/
private lemma integral_ball_eq_polar (hn : 1 ≤ n) (p : MvPolynomial (Fin n) ℝ) :
    ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2 =
      ∫ ρ in (0 : ℝ)..1, ρ ^ (n - 1) * ∫ u : sphere (0 : Rn n) 1,
        MvPolynomial.eval (fun i ↦ (ρ • (u : Rn n)) i) p ^ 2
          ∂(volume : Measure (Rn n)).toSphere := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hint : IntegrableOn (fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) p ^ 2) (ball 0 1) :=
    (((continuous_eval_coord p).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Rn n) 1)).mono_set ball_subset_closedBall
  set G : Rn n → ℝ := (ball (0 : Rn n) 1).indicator
    fun y ↦ MvPolynomial.eval (fun i ↦ y i) p ^ 2 with hG
  have hGi : Integrable G := hint.integrable_indicator measurableSet_ball
  have h1 := TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := volume) G hGi
  rw [finrank_euclideanSpace_fin] at h1
  rw [← integral_indicator measurableSet_ball, ← hG, h1,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  rw [mem_Ioi] at hρ
  have hmem : ∀ u : sphere (0 : Rn n) 1, ρ • (u : Rn n) ∈ ball (0 : Rn n) 1 ↔ ρ < 1 := by
    intro u
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
      norm_eq_of_mem_sphere u, mul_one]
  by_cases h : ρ < 1
  · rw [indicator_of_mem (mem_Iio.2 h), smul_eq_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    exact indicator_of_mem ((hmem u).2 h) _
  · rw [indicator_of_notMem (by simpa using h), smul_eq_mul]
    refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_))
    exact indicator_of_notMem (mt (hmem u).1 h) _

/-- The two interval bounds on `[1/4, 1]`, at a point `ρ₀ ∈ (1/2, 1)`. -/
private lemma sq_eval_le_radial {Ci : ℝ} {k : ℕ}
    (hCi : ∀ p : Polynomial ℝ, p.natDegree ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      √(1 - t ^ 2) * p.eval t ^ 2 ≤ Ci * k * (∫ s in (-1 : ℝ)..1, p.eval s ^ 2) ∧
        p.eval t ^ 2 ≤ Ci * (k : ℝ) ^ 2 * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2)
    {P : Polynomial ℝ} (hPd : P.natDegree ≤ k) {ρ₀ : ℝ} (hcase : 1 / 2 < ρ₀) (hx : ρ₀ < 1) :
    √(1 - ρ₀) * P.eval ρ₀ ^ 2 ≤ Ci * (8 / 3) * k * (∫ ρ in (1 / 4 : ℝ)..1, P.eval ρ ^ 2) ∧
      P.eval ρ₀ ^ 2 ≤ Ci * (8 / 3) * (k : ℝ) ^ 2 * ∫ ρ in (1 / 4 : ℝ)..1, P.eval ρ ^ 2 := by
  set v := P.eval ρ₀ ^ 2 with hPv
  have hv0 : 0 ≤ v := sq_nonneg _
  set t : ℝ := (ρ₀ - 5 / 8) / (3 / 8) with ht
  have hρt : 5 / 8 + 3 / 8 * t = ρ₀ := by rw [ht]; ring
  have htm : t ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> rw [ht]
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [div_le_one (by norm_num)]; linarith
  have hsqrt : √(1 - ρ₀) ≤ √(1 - t ^ 2) := by
    apply Real.sqrt_le_sqrt
    have : -(1 / 3) ≤ t := by
      rw [ht, le_div_iff₀ (by norm_num)]; linarith
    have h2 : 2 / 3 * (1 - t) ≤ (1 + t) * (1 - t) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [htm.2])
    have : 1 - t = 8 / 3 * (1 - ρ₀) := by linarith
    nlinarith
  set J := ∫ ρ in (1 / 4 : ℝ)..1, P.eval ρ ^ 2 with hJ
  have h38 : (0 : ℝ) < 3 / 8 := by norm_num
  constructor
  · have h1 := sq_eval_le_of_interval (fun q hq s hs ↦ (hCi q hq s hs).1) hPd (5 / 8)
      h38 htm
    rw [hρt, ← hPv, show (5 / 8 : ℝ) - 3 / 8 = 1 / 4 by norm_num,
      show (5 / 8 : ℝ) + 3 / 8 = 1 by norm_num, ← hJ] at h1
    refine (mul_le_mul_of_nonneg_right hsqrt hv0).trans (h1.trans_eq ?_)
    ring
  · set Q : Polynomial ℝ := P.comp (Polynomial.C (5 / 8) + Polynomial.C (3 / 8) *
      Polynomial.X) with hQ
    have hQd : Q.natDegree ≤ k := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have : (Polynomial.C (5 / 8 : ℝ) + Polynomial.C (3 / 8) *
          Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
      exact ((Nat.mul_le_mul_left _ this).trans (mul_one _).le).trans hPd
    have hQe : ∀ s, Q.eval s = P.eval (5 / 8 + 3 / 8 * s) := fun s ↦ by
      simp only [hQ, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
    have h1 := (hCi Q hQd t htm).2
    simp only [hQe] at h1
    rw [intervalIntegral.integral_comp_add_mul (fun s ↦ P.eval s ^ 2) h38.ne', smul_eq_mul,
      hρt, ← hPv, show (5 / 8 : ℝ) + 3 / 8 * -1 = 1 / 4 by norm_num,
      show (5 / 8 : ℝ) + 3 / 8 * 1 = 1 by norm_num, ← hJ] at h1
    exact h1.trans_eq (by ring)

/-- The integral along a radius of the unit ball, over `[1/4, 1]`, in terms of the integral over the
ball, from the bound for the sphere. -/
private lemma integral_radius_le_integral_ball (hn : 1 ≤ n) {Cs : ℝ} (hCs0 : 0 ≤ Cs) {k : ℕ}
    (hCs : ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ k → ∀ ξ : sphere (0 : Rn n) 1,
      MvPolynomial.eval (fun i ↦ (ξ : Rn n) i) p ^ 2 ≤ Cs * (k : ℝ) ^ (n - 1) *
        ∫ η, MvPolynomial.eval (fun i ↦ (η : Rn n) i) p ^ 2 ∂(volume : Measure (Rn n)).toSphere)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ k) (η₀ : sphere (0 : Rn n) 1)
    {P : Polynomial ℝ}
    (hPe : ∀ ρ : ℝ, P.eval ρ = MvPolynomial.eval (fun i ↦ (ρ • (η₀ : Rn n)) i) p) :
    ∫ ρ in (1 / 4 : ℝ)..1, P.eval ρ ^ 2 ≤ 4 ^ (n - 1) * Cs * (k : ℝ) ^ (n - 1) *
      ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2 := by
  set I := ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2
  set J := ∫ ρ in (1 / 4 : ℝ)..1, P.eval ρ ^ 2
  set F : ℝ → ℝ := fun ρ ↦ ∫ u : sphere (0 : Rn n) 1,
    MvPolynomial.eval (fun i ↦ (ρ • (u : Rn n)) i) p ^ 2
      ∂(volume : Measure (Rn n)).toSphere
  have hFc : Continuous F := by
    have h1 : Continuous fun w : ℝ × sphere (0 : Rn n) 1 ↦
        MvPolynomial.eval (fun i ↦ (w.1 • (w.2 : Rn n)) i) p ^ 2 :=
      ((continuous_eval_coord p).comp (by fun_prop)).pow 2
    have := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure (Rn n)).toSphere)
      (f := fun (ρ : ℝ) (u : sphere (0 : Rn n) 1) ↦
        MvPolynomial.eval (fun i ↦ (ρ • (u : Rn n)) i) p ^ 2) h1 isCompact_univ
    simpa only [setIntegral_univ] using this
  have hF0 : ∀ ρ, 0 ≤ F ρ := fun ρ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hpolar : I = ∫ ρ in (0 : ℝ)..1, ρ ^ (n - 1) * F ρ := integral_ball_eq_polar hn p
  have hsph : ∀ ρ : ℝ, P.eval ρ ^ 2 ≤ Cs * (k : ℝ) ^ (n - 1) * F ρ := by
    intro ρ
    set g : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ MvPolynomial.C ρ * MvPolynomial.X i with hg
    have hgd : ∀ i, (g i).totalDegree ≤ 1 := fun i ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have hge : ∀ u : Rn n, MvPolynomial.eval (fun i ↦ u i) (MvPolynomial.aeval g p) =
        MvPolynomial.eval (fun i ↦ (ρ • u) i) p := by
      intro u
      rw [eval_mvPolynomial_aeval]
      congr 2
      funext i
      simp [hg]
    have h1 := hCs (MvPolynomial.aeval g p)
      ((totalDegree_aeval_le hgd p).trans ((one_mul _).le.trans hp)) η₀
    simp only [hge, ← hPe ρ] at h1
    exact h1
  have h1 : J ≤ ∫ ρ in (1 / 4 : ℝ)..1,
      (4 ^ (n - 1) * Cs * (k : ℝ) ^ (n - 1)) * (ρ ^ (n - 1) * F ρ) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun ρ hρ ↦ ?_
    have h2 : 1 ≤ (4 : ℝ) ^ (n - 1) * ρ ^ (n - 1) := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith [hρ.1])
    refine (hsph ρ).trans ?_
    have h3 : 0 ≤ Cs * (k : ℝ) ^ (n - 1) * F ρ := mul_nonneg (by positivity) (hF0 ρ)
    refine (le_mul_of_one_le_left h3 h2).trans_eq ?_
    ring
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, hpolar]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) le_rfl ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun ρ hρ ↦ ?_)
  exact mul_nonneg (pow_nonneg hρ.1.le _) (hF0 ρ)

/-- The bounds for the unit ball. -/
private lemma exists_sq_eval_le_unit_ball (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ k →
      ∀ x ∈ ball (0 : Rn n) 1,
        √(1 - ‖x‖) * MvPolynomial.eval (fun i ↦ x i) p ^ 2 ≤
            C * (k : ℝ) ^ n * ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2 ∧
          MvPolynomial.eval (fun i ↦ x i) p ^ 2 ≤
            C * (k : ℝ) ^ (n + 1) *
              ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2 := by
  obtain ⟨Ci, hCi0, hCi⟩ := exists_sq_eval_le_interval
  obtain ⟨Cs, hCs0, hCs⟩ := exists_sq_le_sphere hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set h : ℝ := 1 / (4 * √n)
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < h := by positivity
  set C1 : ℝ := (Ci * h⁻¹) ^ n
  set C2 : ℝ := Ci * (8 / 3) * 4 ^ (n - 1) * Cs with hC2
  refine ⟨C1 + C2, by positivity, fun k hk p hp x hx ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le one_pos hk1
  rw [mem_ball_zero_iff] at hx
  set I := ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2
  have : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  set v := MvPolynomial.eval (fun i ↦ x i) p ^ 2 with hv
  have hv0 : 0 ≤ v := sq_nonneg _
  have hsqrt1 : √(1 - ‖x‖) ≤ 1 := Real.sqrt_le_one.2 (by linarith [norm_nonneg x])
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hpow : (k : ℝ) ^ n ≤ (k : ℝ) ^ (n + 1) := pow_le_pow_right₀ hk1 (Nat.le_succ n)
  by_cases hcase : ‖x‖ ≤ 1 / 2
  · -- a cube inside the ball
    have hmain : v ≤ C1 * (k : ℝ) ^ n * I :=
      sq_eval_le_of_norm_le_half hn hCi0.le (fun q hq t ht ↦ (hCi k hk q hq t ht).1) p hp hcase
    have h1 : C1 * (k : ℝ) ^ n * I ≤ (C1 + C2) * (k : ℝ) ^ n * I := by
      gcongr
      linarith
    refine ⟨?_, hmain.trans (h1.trans ?_)⟩
    · exact (mul_le_of_le_one_left hv0 hsqrt1).trans (hmain.trans h1)
    · gcongr
  · -- along the radius
    rw [not_le] at hcase
    set ρ₀ := ‖x‖ with hρ₀
    have hρ0 : 0 < ρ₀ := by linarith
    have hη₀m : ρ₀⁻¹ • x ∈ sphere (0 : Rn n) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ0, ← hρ₀,
        inv_mul_cancel₀ hρ0.ne']
    set η₀ : sphere (0 : Rn n) 1 := ⟨ρ₀⁻¹ • x, hη₀m⟩
    set P : Polynomial ℝ := MvPolynomial.aeval
      (fun i ↦ Polynomial.C ((η₀ : Rn n) i) * Polynomial.X) p with hP
    have hPd : P.natDegree ≤ k :=
      (MvPolynomial.aeval_natDegree_le (n := 1) p hp _ fun i ↦
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans_eq (mul_one k)
    have hPe : ∀ ρ : ℝ, P.eval ρ = MvPolynomial.eval (fun i ↦ (ρ • (η₀ : Rn n)) i) p := fun ρ ↦
      by
        rw [hP, eval_polynomial_aeval]
        congr 2
        funext i
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        exact mul_comm _ _
    have hPv : v = P.eval ρ₀ ^ 2 := by
      rw [hv, hPe, show ρ₀ • (η₀ : Rn n) = x from smul_inv_smul₀ hρ0.ne' x]
    set J := ∫ ρ in (1 / 4 : ℝ)..1, P.eval ρ ^ 2
    have hrad : √(1 - ρ₀) * v ≤ Ci * (8 / 3) * k * J ∧ v ≤ Ci * (8 / 3) * (k : ℝ) ^ 2 * J := by
      rw [hPv]
      exact sq_eval_le_radial (hCi k hk) hPd hcase hx
    have hJI : J ≤ 4 ^ (n - 1) * Cs * (k : ℝ) ^ (n - 1) * I :=
      integral_radius_le_integral_ball hn hCs0.le (hCs k hk) p hp η₀ hPe
    have hpn : (k : ℝ) * (k : ℝ) ^ (n - 1) = (k : ℝ) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    constructor
    · calc √(1 - ρ₀) * v ≤ Ci * (8 / 3) * k * J := hrad.1
        _ ≤ Ci * (8 / 3) * k * (4 ^ (n - 1) * Cs * (k : ℝ) ^ (n - 1) * I) := by gcongr
        _ = C2 * ((k : ℝ) * (k : ℝ) ^ (n - 1)) * I := by rw [hC2]; ring
        _ ≤ (C1 + C2) * (k : ℝ) ^ n * I := by
            rw [hpn]
            gcongr
            linarith
    · calc v ≤ Ci * (8 / 3) * (k : ℝ) ^ 2 * J := hrad.2
        _ ≤ Ci * (8 / 3) * (k : ℝ) ^ 2 * (4 ^ (n - 1) * Cs * (k : ℝ) ^ (n - 1) * I) := by gcongr
        _ = C2 * ((k : ℝ) * (k : ℝ) ^ (n - 1) * k) * I := by rw [hC2]; ring
        _ ≤ (C1 + C2) * (k : ℝ) ^ (n + 1) * I := by
            rw [hpn, ← pow_succ]
            gcongr
            linarith

/-- The affine change of variables from the unit ball to the ball of centre `a` and radius `r`. -/
private lemma integral_unit_ball_comp_affine (f : Rn n → ℝ) (a : Rn n) {r : ℝ} (hr : 0 < r) :
    ∫ z in ball (0 : Rn n) 1, f (a + r • z) = (r ^ n)⁻¹ * ∫ z in ball a r, f z := by
  set G : Rn n → ℝ := (ball a r).indicator f with hG
  have h1 : (fun z : Rn n ↦ G (a + r • z)) =
      (ball (0 : Rn n) 1).indicator fun z ↦ f (a + r • z) := by
    funext z
    have hmem : a + r • z ∈ ball a r ↔ z ∈ ball (0 : Rn n) 1 := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, mem_ball_zero_iff, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr, mul_lt_iff_lt_one_right hr]
    by_cases h : z ∈ ball (0 : Rn n) 1
    · rw [indicator_of_mem h, hG, indicator_of_mem (hmem.2 h)]
    · rw [indicator_of_notMem h, hG, indicator_of_notMem (mt hmem.1 h)]
  have h2 := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n))
    (fun z ↦ G (a + z)) r (hR := hr.le)
  rw [h1, integral_indicator measurableSet_ball, integral_add_left_eq_self,
    finrank_euclideanSpace_fin, smul_eq_mul] at h2
  rw [h2, hG, integral_indicator measurableSet_ball]

/-- The upper bound for the ball of centre `a` and radius `r`, at a point at distance `d` from the
sphere. -/
theorem exists_sq_eval_le_ball (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ k →
      ∀ (a : Rn n) (r : ℝ), 0 < r → ∀ x ∈ ball a r,
        √((r - dist x a) / r) * MvPolynomial.eval (fun i ↦ x i) p ^ 2 ≤
            C * (k : ℝ) ^ n * (r ^ n)⁻¹ *
              ∫ y in ball a r, MvPolynomial.eval (fun i ↦ y i) p ^ 2 ∧
          MvPolynomial.eval (fun i ↦ x i) p ^ 2 ≤ C * (k : ℝ) ^ (n + 1) * (r ^ n)⁻¹ *
              ∫ y in ball a r, MvPolynomial.eval (fun i ↦ y i) p ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_sq_eval_le_unit_ball hn
  refine ⟨C, hC0, fun k hk p hp a r hr x hx ↦ ?_⟩
  set g : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦
    MvPolynomial.C (a i) + MvPolynomial.C r * MvPolynomial.X i with hg
  have hgd : ∀ i, (g i).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  set q := MvPolynomial.aeval g p with hq
  have hqd : q.totalDegree ≤ k := (totalDegree_aeval_le hgd p).trans ((one_mul _).le.trans hp)
  have hqe : ∀ y : Rn n, MvPolynomial.eval (fun i ↦ y i) q =
      MvPolynomial.eval (fun i ↦ (a + r • y) i) p := by
    intro y
    rw [hq, eval_mvPolynomial_aeval]
    congr 2
    funext i
    simp [hg]
  set y : Rn n := r⁻¹ • (x - a) with hy
  have hxy : a + r • y = x := by
    rw [hy, smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hny : ‖y‖ = dist x a / r := by
    rw [hy, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, dist_eq_norm, inv_mul_eq_div]
  have hym : y ∈ ball (0 : Rn n) 1 := by
    rw [mem_ball_zero_iff, hny, div_lt_one hr]
    exact hx
  have hint : ∫ z in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ z i) q ^ 2 =
      (r ^ n)⁻¹ * ∫ z in ball a r, MvPolynomial.eval (fun i ↦ z i) p ^ 2 := by
    simp only [hqe]
    exact integral_unit_ball_comp_affine (fun z ↦ MvPolynomial.eval (fun i ↦ z i) p ^ 2) a hr
  have h := hC k hk q hqd y hym
  rw [hint, hqe, hxy, hny] at h
  have h1 : (r - dist x a) / r = 1 - dist x a / r := by
    rw [sub_div, div_self hr.ne']
  rw [h1]
  constructor
  · exact h.1.trans_eq (by ring)
  · exact h.2.trans_eq (by ring)

end RealSampling
