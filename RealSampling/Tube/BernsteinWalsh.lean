/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.OneVariable.Doubling
public import RealSampling.Tube.Polydisc

/-!
# The Bernstein–Walsh inequality

A polynomial of degree `k` on `M` is at most `C ^ k ∫_M |p|` in a fixed neighbourhood of `M` in
its complexification. See `blueprint/M08_Tube.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The one-variable case: a holomorphic function that satisfies a polynomial relation of degree
at most `J k` is bounded by its integral on a real interval. -/
private theorem exists_norm_le_of_relation_one :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ J : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f (closedBall 0 1) → ∀ A : Polynomial (Polynomial ℂ), A ≠ 0 →
      (∀ j, (A.coeff j).natDegree ≤ J * k) →
      (∀ z ∈ closedBall (0 : ℂ) 1, (A.map (Polynomial.evalRingHom z)).eval (f z) = 0) →
      ∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ C ^ k * ∫ t in -r..r, ‖f t‖ := by
  obtain ⟨r₀, hr₀, hr₁, H⟩ := exists_radius_norm_le_mul_integral
  set r := r₀ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  refine ⟨r, hr0, hr1, fun J ↦ ?_⟩
  set D : ℝ := 2 * (1 / r) ^ (3 * J) with hD
  have h1r : 1 ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
  have hD1 : 1 ≤ D := by
    have : 1 ≤ (1 / r) ^ (3 * J) := one_le_pow₀ h1r
    rw [hD]; linarith
  obtain ⟨C, hC1, hC⟩ := H D hD1
  refine ⟨2 * C, by linarith, fun k hk f hf A hA hdeg hrel z hz ↦ ?_⟩
  have hhalf : ∀ w : ℂ, ‖w / 2‖ = ‖w‖ / 2 := fun w ↦ by simp
  set h : ℂ → ℂ := fun w ↦ f (w / 2) with hh
  have hha : AnalyticOnNhd ℂ h (closedBall 0 1) := by
    intro w hw
    have hw' : w / 2 ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff] at hw ⊢
      rw [hhalf]; linarith [norm_nonneg w]
    exact (hf _ hw').comp_of_eq (analyticAt_id.div_const) rfl
  have hdoub : ∀ B : ℝ, (∀ w ∈ closedBall (0 : ℂ) r₀, ‖h w‖ ≤ B) →
      ∀ w ∈ closedBall (0 : ℂ) 1, ‖h w‖ ≤ D ^ k * B := by
    intro B hB w hw
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self hr₀.le))
    have hsmall : ∀ u ∈ closedBall (0 : ℂ) r, ‖f u‖ ≤ B := by
      intro u hu
      have h2 : (2 * u) ∈ closedBall (0 : ℂ) r₀ := by
        rw [mem_closedBall_zero_iff] at hu ⊢
        rw [norm_mul, Complex.norm_ofNat]
        linarith
      simpa [hh] using hB _ h2
    have hw2 : ‖w / 2‖ ≤ 1 / 2 := by
      rw [mem_closedBall_zero_iff] at hw
      rw [hhalf]; linarith
    obtain ⟨S, hS, hSp⟩ :=
      exists_finite_forall_divisor_le one_pos hf hA (p := J * k) hdeg hrel
    have hstep : ∀ ε > 0, ‖h w‖ ≤ 2 * (B + ε) * (1 / r) ^ (3 * (J * k)) := fun ε hε ↦
      norm_le_of_card_zeros_le hr0 hr1 (by linarith) hf
        (fun u hu ↦ (hsmall u hu).trans (by linarith)) hS hSp hw2
    have hlim : ‖h w‖ ≤ 2 * B * (1 / r) ^ (3 * (J * k)) := by
      have ht : Tendsto (fun ε ↦ 2 * (B + ε) * (1 / r) ^ (3 * (J * k))) (𝓝[>] 0)
          (𝓝 (2 * (B + 0) * (1 / r) ^ (3 * (J * k)))) :=
        ((by fun_prop : Continuous fun ε : ℝ ↦ 2 * (B + ε) * (1 / r) ^ (3 * (J * k))).tendsto
          0).mono_left nhdsWithin_le_nhds
      rw [add_zero] at ht
      exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε ↦ hstep ε hε)
    have h2k : (2 : ℝ) ≤ 2 ^ k := le_self_pow₀ one_le_two (by lia)
    calc ‖h w‖ ≤ 2 * (1 / r) ^ (3 * (J * k)) * B := by linarith [hlim]
      _ ≤ D ^ k * B := by
        rw [hD, mul_pow, ← pow_mul, mul_assoc 3]
        gcongr
  have h2z : (2 * z) ∈ closedBall (0 : ℂ) r₀ := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hmain := hC k hk h hha hdoub _ h2z
  have hint : ∫ t in -r₀..r₀, ‖h t‖ = 2 * ∫ t in -r..r, ‖f t‖ := by
    have := intervalIntegral.integral_comp_div (a := -r₀) (b := r₀) (fun t : ℝ ↦ ‖f t‖)
      (two_ne_zero' ℝ)
    simpa [hh, hr, neg_div] using this
  rw [hint] at hmain
  have hz2 : h (2 * z) = f z := by simp [hh]
  rw [hz2] at hmain
  have hI : 0 ≤ ∫ t in -r..r, ‖f t‖ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
  have h2k : (2 : ℝ) ≤ 2 ^ k := le_self_pow₀ one_le_two (by lia)
  calc ‖f z‖ ≤ C ^ k * (2 * ∫ t in -r..r, ‖f t‖) := hmain
    _ = (2 * C ^ k) * ∫ t in -r..r, ‖f t‖ := by ring
    _ ≤ (2 * C) ^ k * ∫ t in -r..r, ‖f t‖ := by
      rw [mul_pow]
      gcongr

/-- The nonvanishing of a polynomial can be obtained at points arbitrarily close to a point of a
polydisc with positive radii, inside the polydisc. -/
private theorem exists_seq_eval_ne_zero {q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0)
    {ρ : Fin n → ℝ} (hρ : ∀ l, 0 < ρ l) {z : Cn n} (hz : ∀ l, ‖z l‖ ≤ ρ l) :
    ∃ w : ℕ → Cn n, (∀ N l, ‖w N l‖ ≤ ρ l) ∧ (∀ N, MvPolynomial.eval (fun l ↦ w N l) q ≠ 0) ∧
      Tendsto w atTop (𝓝 z) := by
  obtain ⟨v, hv, hqv⟩ : ∃ v : Fin n → ℂ, (∀ l, ‖v l‖ ≤ ρ l) ∧ MvPolynomial.eval v q ≠ 0 := by
    by_contra! H
    refine hq (MvPolynomial.funext_set (fun l ↦ closedBall (0 : ℂ) (ρ l))
      (fun l ↦ infinite_of_mem_nhds 0 (closedBall_mem_nhds _ (hρ l))) fun x hx ↦ ?_)
    rw [map_zero]
    exact H x fun l ↦ mem_closedBall_zero_iff.1 (hx l (mem_univ l))
  -- the restriction of `q` to the line from `z` to `v`
  set Q : Polynomial ℂ := MvPolynomial.aeval
    (fun l ↦ Polynomial.C (z l) + Polynomial.X * Polynomial.C (v l - z l)) q with hQ
  have hQe : ∀ s : ℂ, Q.eval s = MvPolynomial.eval (fun l ↦ z l + s * (v l - z l)) q := by
    intro s
    have := MvPolynomial.comp_aeval (R := ℂ)
      (f := fun l ↦ Polynomial.C (z l) + Polynomial.X * Polynomial.C (v l - z l))
      (Polynomial.aeval s)
    have h2 := congr($this q)
    simpa [hQ, MvPolynomial.aeval_eq_eval] using h2
  have hQ0 : Q ≠ 0 := by
    intro h0
    apply hqv
    have := hQe 1
    simpa [h0] using this.symm
  have hfin : {s : ℝ | Q.eval (s : ℂ) = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hQ0).preimage Complex.ofReal_injective.injOn
  have hev : ∀ᶠ N : ℕ in atTop, Q.eval (((1 : ℝ) / (N + 1) : ℝ) : ℂ) ≠ 0 := by
    have hinj : Function.Injective fun N : ℕ ↦ (1 : ℝ) / (N + 1) := fun a b hab ↦ by
      simpa using hab
    rw [← Nat.cofinite_eq_atTop]
    exact (hfin.preimage hinj.injOn).eventually_cofinite_notMem
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  set s : ℕ → ℝ := fun N ↦ 1 / ((N + N₀ : ℕ) + 1) with hs
  refine ⟨fun N ↦ WithLp.toLp 2 fun l ↦ z l + (s N : ℂ) * (v l - z l), fun N l ↦ ?_,
    fun N ↦ ?_, ?_⟩
  · have hs0 : 0 ≤ s N := by positivity
    have hs1 : s N ≤ 1 := by
      rw [hs, div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have := (convex_closedBall (0 : ℂ) (ρ l)).add_smul_sub_mem
      (mem_closedBall_zero_iff.2 (hz l)) (mem_closedBall_zero_iff.2 (hv l)) ⟨hs0, hs1⟩
    simpa [mem_closedBall_zero_iff, Complex.real_smul] using this
  · have h1 := hN₀ (N + N₀) (Nat.le_add_left _ _)
    rw [hQe] at h1
    exact h1
  · have hs0 : Tendsto s atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N₀)
    have hc : Continuous fun t : ℝ ↦
        (WithLp.toLp 2 fun l ↦ z l + (t : ℂ) * (v l - z l) : Cn n) :=
      (PiLp.continuous_toLp 2 _).comp (by fun_prop)
    have h0 : (WithLp.toLp 2 fun l ↦ z l + ((0 : ℝ) : ℂ) * (v l - z l) : Cn n) = z := by
      ext l
      simp
    have := (hc.tendsto 0).comp hs0
    rwa [h0] at this

/-- Iteration of a one-variable bound on slices over all the variables. -/
private theorem le_pow_mul_integral_cube {H : Cn n → ℝ} (hH : Continuous H) (hH0 : ∀ z, 0 ≤ H z)
    {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hsl : ∀ (i : Fin n) (z : Cn n), ‖z i‖ ≤ r → H z ≤ K * ∫ t in -r..r, H (slice z i t))
    {z : Cn n} (hz : z ∈ polydisc n r) : H z ≤ K ^ n * ∫ u in cube n r, H (toCn u) := by
  -- the Lebesgue measure of the real segment, seen in `ℂ`
  set μ : Measure ℂ := (volume.restrict (Icc (-r) r)).map Complex.ofReal with hμ
  have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  set F : (Fin n → ℂ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (H (WithLp.toLp 2 x))
  have hFm : Measurable F :=
    (hH.comp (PiLp.continuous_toLp 2 _)).measurable.ennreal_ofReal
  have hofReal : MeasurableEmbedding Complex.ofReal :=
    Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding
  have hone : ∀ (i : Fin n) (x : Fin n → ℂ), ‖x i‖ ≤ r →
      F x ≤ ENNReal.ofReal K * ∫⁻ t, F (Function.update x i t) ∂μ := by
    intro i x hx
    have h1 := hsl i (WithLp.toLp 2 x) hx
    have hc : Continuous fun t : ℝ ↦ H (slice (WithLp.toLp 2 x) i t) :=
      hH.comp ((continuous_slice i).comp
        (continuous_const.prodMk Complex.continuous_ofReal))
    have h2 : ∫⁻ t, F (Function.update x i t) ∂μ =
        ENNReal.ofReal (∫ t in -r..r, H (slice (WithLp.toLp 2 x) i t)) := by
      rw [hμ, hofReal.lintegral_map, intervalIntegral.integral_of_le (by linarith),
        ← integral_Icc_eq_integral_Ioc,
        ofReal_integral_eq_lintegral_ofReal
          (hc.continuousOn.integrableOn_compact isCompact_Icc)
          (Eventually.of_forall fun _ ↦ hH0 _)]
      rfl
    rw [h2, ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal h1
  have hiter : ∀ (s : Finset (Fin n)) (x : Fin n → ℂ), (∀ l ∈ s, ‖x l‖ ≤ r) →
      F x ≤ ENNReal.ofReal K ^ s.card * (∫⋯∫⁻_s, F ∂fun _ ↦ μ) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x _; simp
    | insert i s hi ih =>
      intro x hx
      refine (ih x fun l hl ↦ hx l (Finset.mem_insert_of_mem hl)).trans ?_
      rw [Finset.card_insert_of_notMem hi, pow_succ, mul_assoc,
        MeasureTheory.lmarginal_insert' _ hFm hi]
      gcongr
      rw [← smul_eq_mul]
      have hle : (∫⋯∫⁻_s, F ∂fun _ ↦ μ) x ≤ (∫⋯∫⁻_s, (ENNReal.ofReal K •
          fun y ↦ ∫⁻ t, F (Function.update y i t) ∂μ) ∂fun _ ↦ μ) x := by
        refine lintegral_mono fun y ↦ hone i _ ?_
        rw [Function.updateFinset_def]
        simp only [hi, dite_false]
        exact hx i (Finset.mem_insert_self _ _)
      refine hle.trans (le_of_eq ?_)
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have h1 := hiter Finset.univ (fun l ↦ z l) fun l _ ↦ hz l
  rw [MeasureTheory.lmarginal_univ, Finset.card_univ, Fintype.card_fin] at h1
  -- the integral on the cube
  have hcube : IsCompact (cube n r) := by
    have h : cube n r = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n ↦ Icc (-r) r) := by
      ext u
      simp [cube, abs_le, Pi.le_def, forall_and]
    rw [h]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have htoCn : Continuous (toCn (m := n)) :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
      Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)
  have h2 : ∫⁻ x, F x ∂Measure.pi (fun _ : Fin n ↦ μ) =
      ENNReal.ofReal (∫ u in cube n r, H (toCn u)) := by
    have hmap : Measure.pi (fun _ : Fin n ↦ μ) =
        (Measure.pi fun _ : Fin n ↦ volume.restrict (Icc (-r) r)).map
          fun u i ↦ (u i : ℂ) :=
      (Measure.pi_map_pi fun _ ↦ Complex.measurable_ofReal.aemeasurable).symm
    have hcube' : cube n r = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n ↦ Icc (-r) r) := by
      ext u
      simp [cube, abs_le, Pi.le_def, forall_and]
    have hi : IntegrableOn (fun u ↦ H (toCn u)) (cube n r) :=
      (hH.comp htoCn).continuousOn.integrableOn_compact hcube
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ hH0 _),
      hmap, lintegral_map hFm (by fun_prop), ← Measure.restrict_pi_pi, ← volume_pi, hcube',
      ← (PiLp.volume_preserving_toLp (Fin n)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
    rfl
  rw [h2, ← ENNReal.ofReal_pow hK, ← ENNReal.ofReal_mul (pow_nonneg hK n)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hK n)
    (integral_nonneg fun _ ↦ hH0 _))).1 h1

/-- A holomorphic function in the unit polydisc that satisfies a polynomial relation of degree at
most `J k` in the variables is bounded, in a smaller polydisc, by its integral on the real cube.
-/
theorem exists_norm_le_of_relation (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ J : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ F : Cn n → ℂ,
      AnalyticOnNhd ℂ F (polydisc n 1) →
      (∃ A : Polynomial (MvPolynomial (Fin n) ℂ), A ≠ 0 ∧ (∀ j, (A.coeff j).totalDegree ≤ J * k) ∧
        ∀ z ∈ polydisc n 1, (A.map (MvPolynomial.eval fun i ↦ z i)).eval (F z) = 0) →
      ∀ z ∈ polydisc n r, ‖F z‖ ≤ C ^ k * ∫ u in cube n r, ‖F (toCn u)‖ := by
  obtain ⟨r, hr0, hr1, H1⟩ := exists_norm_le_of_relation_one
  refine ⟨r, hr0, hr1, fun J ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := H1 J
  refine ⟨C ^ n, one_le_pow₀ hC1, fun k hk F hF hrel z hz ↦ ?_⟩
  obtain ⟨A, hA, hdeg, hArel⟩ := hrel
  obtain ⟨j, hj⟩ : ∃ j, A.coeff j ≠ 0 := ⟨_, Polynomial.leadingCoeff_ne_zero.2 hA⟩
  set H : Cn n → ℝ := fun z ↦ ‖F (clampCn z)‖ with hHdef
  have hHc : Continuous H :=
    (hF.continuousOn.comp_continuous continuous_clampCn clampCn_mem).norm
  have hHF : ∀ w ∈ polydisc n 1, H w = ‖F w‖ := fun w hw ↦ by rw [hHdef]; simp [clampCn_of_mem hw]
  have hreal : ∀ t ∈ uIcc (-r) r, ‖(t : ℂ)‖ ≤ r := fun t ht ↦ by
    rw [uIcc_of_le (by linarith)] at ht
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ht
  -- the bound on a slice, where the leading polynomial does not vanish
  have hgood : ∀ (i : Fin n) (w : Cn n), (∀ l ≠ i, ‖w l‖ ≤ 1) → ‖w i‖ ≤ r →
      MvPolynomial.eval (fun l ↦ w l) (A.coeff j) ≠ 0 →
      H w ≤ C ^ k * ∫ t in -r..r, H (slice w i t) := by
    intro i w hw1 hwi hne
    set σ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval (Function.update (fun l ↦ Polynomial.C (w l)) i Polynomial.X) with hσ
    have hσe : ∀ (t : ℂ) (q : MvPolynomial (Fin n) ℂ),
        (σ q).eval t = MvPolynomial.eval (fun l ↦ slice w i t l) q := by
      intro t q
      have h2 := congr($(MvPolynomial.comp_aeval (R := ℂ)
        (f := Function.update (fun l ↦ Polynomial.C (w l)) i Polynomial.X)
        (Polynomial.aeval t)) q)
      have h3 : (fun l ↦ Polynomial.aeval t
          (Function.update (fun l ↦ Polynomial.C (w l)) i Polynomial.X l)) =
          fun l ↦ slice w i t l := by
        funext l
        rcases eq_or_ne l i with rfl | hl <;> simp [slice_apply, *]
      rw [h3] at h2
      simpa [hσ, MvPolynomial.aeval_eq_eval] using h2
    have hσdeg : ∀ q : MvPolynomial (Fin n) ℂ, (σ q).natDegree ≤ q.totalDegree := by
      intro q
      conv_lhs => rw [q.as_sum]
      rw [map_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
      rw [hσ, MvPolynomial.aeval_monomial]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun l _ ↦ ?_) (MvPolynomial.le_totalDegree hd)
      refine Polynomial.natDegree_pow_le.trans ?_
      have h1 : (Function.update (fun l ↦ Polynomial.C (w l)) i Polynomial.X l).natDegree ≤ 1 := by
        rcases eq_or_ne l i with rfl | hl <;> simp [*]
      exact (Nat.mul_le_mul_left _ h1).trans (mul_one _).le
    have hslice : ∀ t ∈ closedBall (0 : ℂ) 1, slice w i t ∈ polydisc n 1 := fun t ht ↦
      slice_mem_polydisc hw1 (mem_closedBall_zero_iff.1 ht)
    set B : Polynomial (Polynomial ℂ) := A.map σ.toRingHom with hB
    have hB0 : B ≠ 0 := by
      intro h0
      apply hne
      have h1 : σ (A.coeff j) = 0 := by
        have := congrArg (fun P : Polynomial (Polynomial ℂ) ↦ P.coeff j) h0
        simpa [hB] using this
      have h2 := hσe (w i) (A.coeff j)
      rw [h1, Polynomial.eval_zero, slice_self] at h2
      exact h2.symm
    have hf : AnalyticOnNhd ℂ (fun t ↦ F (slice w i t)) (closedBall 0 1) := fun t ht ↦
      (hF _ (hslice t ht)).comp (analyticAt_coordSlice w i t)
    have hBrel : ∀ t ∈ closedBall (0 : ℂ) 1,
        (B.map (Polynomial.evalRingHom t)).eval (F (slice w i t)) = 0 := by
      intro t ht
      have h1 : B.map (Polynomial.evalRingHom t) =
          A.map (MvPolynomial.eval fun l ↦ slice w i t l) := by
        rw [hB, Polynomial.map_map]
        congr 1
        exact RingHom.ext fun q ↦ hσe t q
      rw [h1]
      exact hArel _ (hslice t ht)
    have hBdeg : ∀ j, (B.coeff j).natDegree ≤ J * k := fun j ↦ by
      rw [hB, Polynomial.coeff_map]
      exact (hσdeg _).trans (hdeg j)
    have h1 := hC k hk _ hf B hB0 hBdeg hBrel (w i) (mem_closedBall_zero_iff.2 hwi)
    rw [slice_self] at h1
    have hw : w ∈ polydisc n 1 := by
      intro l
      rcases eq_or_ne l i with rfl | hl
      exacts [hwi.trans hr1.le, hw1 l hl]
    have h2 : ∫ t in -r..r, H (slice w i t) = ∫ t in -r..r, ‖F (slice w i t)‖ :=
      intervalIntegral.integral_congr fun t ht ↦ hHF _ <|
        slice_mem_polydisc hw1 ((hreal t ht).trans hr1.le)
    rwa [hHF w hw, h2]
  -- the bound on every slice, by density and continuity
  have hsl : ∀ (i : Fin n) (w : Cn n), ‖w i‖ ≤ r →
      H w ≤ C ^ k * ∫ t in -r..r, H (slice w i t) := by
    intro i w hwi
    set w' : Cn n := slice (clampCn w) i (w i) with hw'
    have hw'1 : ∀ l ≠ i, ‖w' l‖ ≤ 1 := fun l hl ↦ by
      simp only [hw', slice_apply, Function.update_of_ne hl]
      exact norm_clampC_le _
    have hw'i : w' i = w i := by simp [hw', slice_apply]
    have hHw : H w = H w' := by
      have h1 : clampCn w' = clampCn w := by
        refine clampCn_of_mem (z := w') (fun l ↦ ?_) |>.trans ?_
        · rcases eq_or_ne l i with rfl | hl
          exacts [hw'i ▸ hwi.trans hr1.le, hw'1 l hl]
        · ext l
          rcases eq_or_ne l i with rfl | hl
          · rw [hw'i]
            exact (clampC_of_norm_le (hwi.trans hr1.le)).symm
          · simp only [hw', slice_apply, Function.update_of_ne hl]
      simp only [hHdef, h1]
    have hHs : ∀ t : ℂ, ‖t‖ ≤ r → H (slice w i t) = H (slice w' i t) := by
      intro t ht
      have h1 : clampCn (slice w i t) = clampCn (slice w' i t) := by
        have h2 : clampCn (slice w' i t) = slice w' i t :=
          clampCn_of_mem (slice_mem_polydisc hw'1 (ht.trans hr1.le))
        rw [h2]
        ext l
        rcases eq_or_ne l i with rfl | hl
        · simp [clampCn, slice_apply, clampC_of_norm_le (ht.trans hr1.le)]
        · simp only [clampCn, hw', slice_apply, Function.update_of_ne hl]
      simp only [hHdef, h1, clampCn_of_mem (slice_mem_polydisc hw'1 (ht.trans hr1.le))]
    have hint : ∫ t in -r..r, H (slice w i t) = ∫ t in -r..r, H (slice w' i t) :=
      intervalIntegral.integral_congr fun t ht ↦ hHs _ (hreal t ht)
    rw [hHw, hint]
    obtain ⟨v, hv, hvne, hvt⟩ := exists_seq_eval_ne_zero hj
      (ρ := Function.update (fun _ ↦ 1) i r)
      (fun l ↦ by rcases eq_or_ne l i with rfl | hl <;> simp [*])
      (z := w') (fun l ↦ by
        rcases eq_or_ne l i with rfl | hl
        · simpa [hw'i] using hwi
        · simpa [hl] using hw'1 l hl)
    have hu : Continuous (Function.uncurry fun (x : Cn n) (t : ℝ) ↦ H (slice x i t)) :=
      hHc.comp ((continuous_slice i).comp
        (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)))
    have hcont : Continuous fun x : Cn n ↦ ∫ t in -r..r, H (slice x i t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hu _ _
    refine le_of_tendsto_of_tendsto' ((hHc.tendsto w').comp hvt)
      (((hcont.tendsto w').comp hvt).const_mul (C ^ k)) fun N ↦ ?_
    refine hgood i (v N) (fun l hl ↦ ?_) ?_ (hvne N)
    · simpa [hl] using hv N l
    · simpa using hv N i
  have hz1 : z ∈ polydisc n 1 := fun i ↦ (hz i).trans hr1.le
  have h1 := le_pow_mul_integral_cube hHc (fun _ ↦ norm_nonneg _) hr0.le
    (pow_nonneg (zero_le_one.trans hC1) k) hsl hz
  have h2 : ∫ u in cube n r, H (toCn u) = ∫ u in cube n r, ‖F (toCn u)‖ := by
    have hm : MeasurableSet (cube n r) := by
      have h : cube n r = ⋂ i, {u : Rn n | |u i| ≤ r} := by
        ext u
        simp [cube]
      rw [h]
      exact .iInter fun i ↦
        (isClosed_le (PiLp.continuous_apply 2 _ i).abs continuous_const).measurableSet
    refine setIntegral_congr_fun hm fun u hu ↦ hHF _ fun i ↦ ?_
    simpa [toCn] using (hu i).trans hr1.le
  rwa [h2, hHF z hz1, ← pow_mul, mul_comm k, pow_mul] at h1

/-- The rescaling of the variables of a polynomial. -/
private def rescale (ρ : ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.C ρ * MvPolynomial.X i

private theorem eval_rescale (ρ : ℂ) (w : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval w (rescale ρ q) = MvPolynomial.eval (fun i ↦ ρ * w i) q := by
  have h := congr($(MvPolynomial.comp_aeval (R := ℂ)
    (f := fun i : Fin n ↦ MvPolynomial.C ρ * MvPolynomial.X i)
    (MvPolynomial.aeval w)) q)
  simpa [rescale, MvPolynomial.aeval_eq_eval] using h

private theorem totalDegree_rescale_le (ρ : ℂ) (q : MvPolynomial (Fin n) ℂ) :
    (rescale ρ q).totalDegree ≤ q.totalDegree := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [rescale, MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun l _ ↦ ?_) (MvPolynomial.le_totalDegree hd)
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have h1 : (MvPolynomial.C ρ * MvPolynomial.X l : MvPolynomial (Fin n) ℂ).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  exact (Nat.mul_le_mul_left _ h1).trans (mul_one _).le

private theorem rescale_ne_zero {ρ : ℂ} (hρ : ρ ≠ 0) {q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0) :
    rescale ρ q ≠ 0 := by
  intro h
  refine hq (MvPolynomial.funext fun w ↦ ?_)
  have h1 := eval_rescale ρ (fun i ↦ ρ⁻¹ * w i) q
  rw [h] at h1
  simpa [hρ] using h1.symm

/-- The integral of a polynomial on the real points of a rescaled chart is at most a multiple
of its integral on `M`. -/
private theorem setIntegral_chart_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (h : IsGraphChart M a ρ P g)
    {C : ℝ≥0} (hC : ∀ S ⊆ cube n ρ, MeasurableSet S → ∀ F : Rn m → ℝ≥0∞, Measurable F →
      ∫⁻ u in S, F (g u) ≤ C * ∫⁻ y in {y : M | (y : Rn m) ∈ g '' S}, F y ∂vol n M)
    (hρ : 0 < ρ) {θ : ℝ} (hθ : θ ≤ 1) (p : MvPolynomial (Fin m) ℝ) {F : Cn n → ℂ}
    (hF : ∀ u ∈ cube n θ, ‖F (toCn u)‖ = |MvPolynomial.eval (fun i ↦ g (ρ • u) i) p|) :
    ∫ u in cube n θ, ‖F (toCn u)‖ ≤ (ρ ^ n)⁻¹ * C * ∫ x, |polyFun M p x| ∂vol n M := by
  have : IsFiniteMeasure (vol n M) := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have hm : ∀ r : ℝ, MeasurableSet (cube n r) := fun r ↦ by
    have h : cube n r = ⋂ i, {u : Rn n | |u i| ≤ r} := by
      ext u
      simp [cube]
    rw [h]
    exact .iInter fun i ↦
      (isClosed_le (PiLp.continuous_apply 2 _ i).abs continuous_const).measurableSet
  set q : Rn m → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |MvPolynomial.eval (fun i ↦ y i) p| with hq
  have hqc : Continuous fun y : Rn m ↦ |MvPolynomial.eval (fun i ↦ y i) p| :=
    (contDiff_eval p).continuous.abs
  have hqm : Measurable q := hqc.measurable.ennreal_ofReal
  have hpc : Continuous fun x : M ↦ |polyFun M p x| := hqc.comp continuous_subtypeVal
  have hsub : cube n (ρ * θ) ⊆ cube n ρ := fun u hu i ↦
    (hu i).trans (mul_le_of_le_one_right hρ.le hθ)
  -- the change of variables `v = ρ u`
  have h1 : ∫⁻ u in cube n θ, q (g (ρ • u)) =
      ENNReal.ofReal ((ρ ^ n)⁻¹) * ∫⁻ v in cube n (ρ * θ), q (g v) := by
    have hemb : MeasurableEmbedding fun u : Rn n ↦ ρ • u :=
      (Homeomorph.smulOfNeZero ρ hρ.ne').measurableEmbedding
    have hpre : (fun u : Rn n ↦ ρ • u) ⁻¹' cube n (ρ * θ) = cube n θ := by
      ext u
      simp [cube, abs_of_pos hρ, mul_le_mul_iff_right₀ hρ]
    have hmap : (volume : Measure (Rn n)).map (fun u ↦ ρ • u) =
        ENNReal.ofReal ((ρ ^ n)⁻¹) • volume := by
      rw [Measure.map_addHaar_smul volume hρ.ne', finrank_euclideanSpace_fin,
        abs_of_pos (by positivity)]
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← Measure.restrict_smul, ← hmap,
      hemb.restrict_map, hpre,
      hemb.lintegral_map]
  have h2 : ∫⁻ v in cube n (ρ * θ), q (g v) ≤ C * ∫⁻ x, q x ∂vol n M :=
    (hC _ hsub (hm _) q hqm).trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
  have h3 : ∫⁻ x : M, q x ∂vol n M = ENNReal.ofReal (∫ x, |polyFun M p x| ∂vol n M) :=
    (ofReal_integral_eq_lintegral_ofReal
      (hpc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
  have h4 : ∫⁻ u in cube n θ, q (g (ρ • u)) ≤
      ENNReal.ofReal ((ρ ^ n)⁻¹ * C * ∫ x, |polyFun M p x| ∂vol n M) := by
    rw [h1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_coe_nnreal, mul_assoc, ← h3]
    exact mul_le_mul_right h2 _
  have h5 : ∫ u in cube n θ, ‖F (toCn u)‖ = ∫ u in cube n θ, (q (g (ρ • u))).toReal :=
    setIntegral_congr_fun (hm θ) fun u hu ↦ by
      rw [hF u hu, hq, ENNReal.toReal_ofReal (abs_nonneg _)]
  have h6 : ContinuousOn (fun u ↦ g (ρ • u)) (cube n θ) := by
    obtain ⟨V, -, hVc, hV⟩ := h.contDiffOn
    refine hV.continuousOn.comp (continuous_const_smul ρ).continuousOn fun u hu ↦ hVc fun i ↦ ?_
    have : |(ρ • u) i| = ρ * |u i| := by simp [abs_of_pos hρ]
    rw [this]
    exact mul_le_of_le_one_right hρ.le ((hu i).trans hθ)
  have h7 : AEMeasurable (fun u ↦ q (g (ρ • u))) (volume.restrict (cube n θ)) :=
    hqm.comp_aemeasurable (h6.aemeasurable (hm θ))
  rw [h5, integral_toReal h7 (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h4).trans_eq (ENNReal.toReal_ofReal ?_)
  positivity

/-- **The Bernstein–Walsh inequality** with the norm of `L¹(M)`, in every complex chart. -/
theorem exists_norm_chart_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a : Rn m) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
        IsComplexChart M a ρ P g G → ∀ k : ℕ, 1 ≤ k →
          ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k →
          ∀ z ∈ polydisc n (θ * ρ), ‖cEval p (G z)‖ ≤ C ^ k * ∫ x, |polyFun M p x| ∂vol n M := by
  obtain ⟨θ, hθ0, hθ1, H1⟩ := exists_norm_le_of_relation n
  obtain ⟨J, -, Hrel⟩ := ha.exists_relation
  obtain ⟨C₁, hC₁, H⟩ := H1 J
  obtain ⟨C₂, H2⟩ := exists_lintegral_chart_le m n
  refine ⟨θ, hθ0, hθ1, fun ρ hρ _ ↦ ?_⟩
  set D : ℝ := max 1 ((ρ ^ n)⁻¹ * C₂)
  refine ⟨C₁ * D, one_le_mul_of_one_le_of_one_le hC₁ (le_max_left _ _),
    fun a P g G h k hk p hp z hz ↦ ?_⟩
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  -- the relation between the coordinates of the chart and the polynomial
  set ℓ : Fin n → MvPolynomial (Fin m) ℝ := fun i ↦ ∑ j,
    MvPolynomial.C (P (EuclideanSpace.single j 1) i) * (MvPolynomial.X j - MvPolynomial.C (a j))
  have hℓdeg : ∀ i, (ℓ i).totalDegree ≤ 1 := fun i ↦
    MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
      simp
  have hℓe : ∀ (y : Rn m) i, MvPolynomial.eval (fun j ↦ y j) (ℓ i) = P (y - a) i := by
    intro y i
    have h1 : y - a = ∑ j, (y j - a j) • EuclideanSpace.single j (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (y - a)]
      simp
    rw [h1, map_sum]
    simp [mul_comm]
  obtain ⟨A, hA, -, hAdeg, hArel⟩ := Hrel ℓ hℓdeg k hk p hp
  set B : Polynomial (MvPolynomial (Fin n) ℂ) :=
    A.map ((rescale (ρ : ℂ)).toRingHom.comp (MvPolynomial.map Complex.ofRealHom)) with hB
  have hB0 : B ≠ 0 := by
    refine (Polynomial.map_ne_zero_iff ?_).2 hA
    refine (injective_iff_map_eq_zero _).2 fun q hq ↦ by_contra fun h0 ↦ ?_
    refine rescale_ne_zero hρc (fun h1 ↦ h0 ?_) hq
    exact MvPolynomial.map_injective _ Complex.ofReal_injective (by rw [h1, map_zero])
  have hBdeg : ∀ j, (B.coeff j).totalDegree ≤ J * k := fun j ↦ by
    rw [hB, Polynomial.coeff_map]
    exact (totalDegree_rescale_le _ _).trans
      ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans (hAdeg j))
  -- the function on the unit polydisc
  set L : Cn n → Cn n := fun w ↦ (ρ : ℂ) • w with hL
  have hLmem : ∀ w ∈ polydisc n 1, L w ∈ polydisc n ρ := fun w hw i ↦ by
    have h1 : ‖L w i‖ = ρ * ‖w i‖ := by simp [hL, abs_of_pos hρ]
    rw [h1]
    exact mul_le_of_le_one_right hρ.le (hw i)
  set F : Cn n → ℂ := fun w ↦ cEval p (G (L w)) with hF
  have hFa : AnalyticOnNhd ℂ F (polydisc n 1) := fun w hw ↦
    analyticAt_cEval ((h.analyticOnNhd _ (hLmem w hw)).comp_of_eq
      (analyticAt_id.const_smul (c := (ρ : ℂ))) rfl) p
  -- its values at the real points
  have hreal : ∀ u ∈ cube n 1, ρ • u ∈ cube n ρ ∧
      F (toCn u) = (MvPolynomial.eval (fun i ↦ g (ρ • u) i) p : ℂ) := by
    intro u hu
    have h1 : ρ • u ∈ cube n ρ := fun i ↦ by
      have h2 : |(ρ • u) i| = ρ * |u i| := by simp [abs_of_pos hρ]
      rw [h2]
      exact mul_le_of_le_one_right hρ.le (hu i)
    have h3 : L (toCn u) = toCn (ρ • u) := by
      ext i
      simp [hL, toCn]
    refine ⟨h1, ?_⟩
    simp only [hF, h3, h.real _ h1, cEval_toCn]
  have hrel : ∀ u ∈ cube n 1,
      (B.map (MvPolynomial.eval fun i ↦ toCn u i)).eval (F (toCn u)) = 0 := by
    intro u hu
    obtain ⟨h1, h2⟩ := hreal u hu
    have h3 := hArel ⟨g (ρ • u), h.mem _ h1⟩
    have h4 : (fun i ↦ polyFun M (ℓ i) ⟨g (ρ • u), h.mem _ h1⟩) = fun i ↦ ρ * u i := by
      funext i
      change MvPolynomial.eval (fun j ↦ g (ρ • u) j) (ℓ i) = _
      rw [hℓe, h.proj _ h1]
      simp
    rw [h4] at h3
    have h5 : B.map (MvPolynomial.eval fun i ↦ toCn u i) =
        (A.map (MvPolynomial.eval fun i ↦ ρ * u i)).map Complex.ofRealHom := by
      rw [hB, Polynomial.map_map, Polynomial.map_map]
      congr 1
      refine RingHom.ext fun q ↦ ?_
      change MvPolynomial.eval (fun i ↦ toCn u i) (rescale (ρ : ℂ) (MvPolynomial.map _ q)) = _
      rw [eval_rescale, RingHom.comp_apply, MvPolynomial.map_eval]
      congr 2
      funext i
      simp [toCn]
    rw [h5, h2]
    change (Polynomial.map Complex.ofRealHom _).eval (Complex.ofRealHom _) = 0
    rw [Polynomial.eval_map_apply]
    change Complex.ofRealHom ((A.map _).eval (polyFun M p ⟨g (ρ • u), h.mem _ h1⟩)) = 0
    rw [h3, map_zero]
  -- the relation holds in the whole polydisc
  have hBrel : ∀ w ∈ polydisc n 1, (B.map (MvPolynomial.eval fun i ↦ w i)).eval (F w) = 0 := by
    set R : Cn n → ℂ := fun w ↦ (B.map (MvPolynomial.eval fun i ↦ w i)).eval (F w) with hR
    have hRa : AnalyticOnNhd ℂ R (polydisc n 1) := by
      intro w hw
      have h1 : R = fun w ↦ ∑ j ∈ Finset.range (B.natDegree + 1),
          MvPolynomial.eval (fun i ↦ w i) (B.coeff j) * F w ^ j := by
        funext w
        rw [hR]
        dsimp only
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      rw [h1]
      refine Finset.analyticAt_fun_sum _ fun j _ ↦ AnalyticAt.mul ?_ ((hFa w hw).pow j)
      exact AnalyticAt.aeval_mvPolynomial (fun i ↦
        (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin n ↦ ℂ) i).analyticAt w) (B.coeff j)
    exact eqOn_zero_polydisc_of_real one_pos hRa hrel
  -- conclusion
  have hw : (ρ : ℂ)⁻¹ • z ∈ polydisc n θ := fun i ↦ by
    have h1 : ‖((ρ : ℂ)⁻¹ • z) i‖ = ρ⁻¹ * ‖z i‖ := by simp [abs_of_pos hρ]
    rw [h1, inv_mul_le_iff₀ hρ, mul_comm]
    exact hz i
  have h1 := H k hk F hFa ⟨B, hB0, hBdeg, hBrel⟩ _ hw
  have h2 : F ((ρ : ℂ)⁻¹ • z) = cEval p (G z) := by
    simp only [hF, hL, smul_inv_smul₀ hρc]
  rw [h2] at h1
  have h3 := setIntegral_chart_le hM hs h.toIsGraphChart (H2 M a ρ P g h.toIsGraphChart)
    hρ hθ1.le p (F := F) fun u hu ↦ by
      have hu1 : u ∈ cube n 1 := fun i ↦ (hu i).trans hθ1.le
      rw [(hreal u hu1).2, Complex.norm_real, Real.norm_eq_abs]
  have hDk : (ρ ^ n)⁻¹ * C₂ ≤ D ^ k :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by lia))
  calc ‖cEval p (G z)‖ ≤ C₁ ^ k * ∫ u in cube n θ, ‖F (toCn u)‖ := h1
    _ ≤ C₁ ^ k * ((ρ ^ n)⁻¹ * C₂ * ∫ x, |polyFun M p x| ∂vol n M) := by gcongr
    _ ≤ C₁ ^ k * (D ^ k * ∫ x, |polyFun M p x| ∂vol n M) := by gcongr
    _ = (C₁ * D) ^ k * ∫ x, |polyFun M p x| ∂vol n M := by ring

end RealSampling
