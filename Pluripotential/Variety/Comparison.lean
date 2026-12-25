/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Comparison
public import Pluripotential.Variety.Bergman
public import Pluripotential.Variety.Envelope

/-!
# Comparison of Bergman measures on a variety

The Monge–Ampère measures of an increasing sequence do not see, in the limit, the difference with
the envelope (`IsCover.tendsto_integral_envelope_sub`); and the Bergman measures of `(μ, φ)` are
compared with those of the auxiliary measures for smooth weights
(`IsCover.eventually_integral_sub_le`). See `blueprint/M18_Varieties.md`, sections 7 and 9.

Write `L_ρ(w)` for `logGramOn X ρ w k`, `V` for the envelope and `ρ` for the auxiliary measure.

For an increasing sequence `v j`, the difference `L_ρ(v l) - L_ρ(v j)`, `j ≤ l`, is for large `k` at
least a multiple of `∫ (v l - v j) MA(v j)`, up to a small error: (G2) at the weight
`(v j + v l) / 2`. As `L_ρ(v j) - L_ρ(v 0)` is bounded, there are only finitely many large steps.

For the comparison, up to terms that tend to `0` as `k → ∞`:

* (S1) `L_μ(φ + t h) - L_μ(φ) ≤ t J_μ`, with `J_μ` the integral of `h` for `(μ, φ)`;
* (S2) `L_ρ(v + t h) ≤ L_μ(φ + t h) + ε`;
* (S3) `L_μ(φ) ≤ L_ρ(V) + ε`, by the Bernstein–Markov property;
* (S4) `L_ρ(V) - L_ρ(v)` is at most the integral of `V - v` for `(ρ, v)`, and
  `t J_ρ ≤ L_ρ(v + t h) - L_ρ(v)`, with `J_ρ` the integral of `h` for `(ρ, v + t h)`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

variable {K : Set (Cn m)} {φ : Cn m → ℝ} {μ lam ν : Measure (Cn m)}

/-! ### Increasing sequences -/

/-- A covering is not empty. -/
private theorem IsCover.nonempty (hX : IsCover X π D d) : X.Nonempty := by
  obtain ⟨z, hz⟩ : ∃ z, polyEval D z ≠ 0 := by
    by_contra! h
    exact hX.ne_zero (MvPolynomial.funext fun x ↦ by simpa [polyEval] using h (WithLp.toLp 2 x))
  obtain ⟨r, σ, h⟩ := hX.exists_isSheets z hz
  exact ⟨_, h.mem ⟨0, hX.one_le⟩ z (mem_ball_self h.pos)⟩

/-- The auxiliary measure is carried by the good part and `K`. -/
private theorem ae_mem_refMeasure (hl : IsLift X π D d lam) (hμ : IsNondegenerateOn X K μ)
    (c : ℝ) : ∀ᵐ y ∂refMeasure π lam μ c, y ∈ goodPart X π D ∪ K := by
  change refMeasure π lam μ c (goodPart X π D ∪ K)ᶜ = 0
  have h1 : lam (goodPart X π D ∪ K)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 subset_union_left) hl.compl_eq_zero
  have h2 : μ (goodPart X π D ∪ K)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 subset_union_right) hμ.compl_eq_zero
  rw [refMeasure, add_apply, smul_apply, h2, smul_zero, add_zero]
  exact withDensity_absolutelyContinuous _ _ h1

/-- The set that carries the auxiliary measures is a part of `X`. -/
private theorem goodPart_union_subset (hμ : IsNondegenerateOn X K μ) :
    goodPart X π D ∪ K ⊆ X :=
  union_subset (fun _ hy ↦ hy.1) hμ.subset

/-- The difference of the envelope and a function of the class is bounded on the set that carries
the auxiliary measures. -/
private theorem IsCover.exists_envelope_sub_le (hX : IsCover X π D d)
    (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ)
    {v : Cn m → ℝ} (hv : v ∈ smoothClass K φ) :
    ∃ C : ℝ, ∀ y ∈ goodPart X π D ∪ K, envelope K φ y - v y ≤ C := by
  obtain ⟨C₁, hC₁⟩ := hX.exists_envelope_le hμ.isCompact hφ hb
  obtain ⟨C₂, hC₂⟩ := hv.2.2.1
  obtain ⟨C₃, hC₃⟩ := hμ.isCompact.bddAbove_image
    (hφ.sub hv.1.contDiff.continuous).continuousOn
  refine ⟨max (C₁ + C₂) C₃, fun y hy ↦ ?_⟩
  rcases hy with hy | hy
  · exact le_max_of_le_left (by linarith [hC₁ y hy, hC₂ y])
  · refine le_max_of_le_right (le_trans ?_ (hC₃ (mem_image_of_mem _ hy)))
    exact sub_le_sub_right (envelope_le_of_mem hμ.isCompact hφ hy) _

/-- Admissibility of the weights of the class. -/
private theorem IsCover.isAdmissibleOn_smoothClass (hX : IsCover X π D d)
    (hl : IsLift X π D d lam) (hμ : IsNondegenerateOn X K μ) {v : Cn m → ℝ}
    (hv : v ∈ smoothClass K φ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IsAdmissibleOn X (refMeasure π lam μ c) v k := by
  obtain ⟨C, hC⟩ := hv.2.2.1
  have hvc := hv.1.contDiff.continuous
  exact hX.isAdmissibleOn_refMeasure hl hμ hvc.aestronglyMeasurable hvc.aestronglyMeasurable
    (fun y _ ↦ hC y) hc k

/-- (G1) for one measure and two weights with `ψ' ≤ ψ + C`. -/
private theorem logGramOn_le_add_const {ρ : Measure (Cn m)} {ψ ψ' : Cn m → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hX : X.Nonempty) (h : IsAdmissibleOn X ρ ψ k) (h' : IsAdmissibleOn X ρ ψ' k)
    {C : ℝ} (hC : ∀ᵐ y ∂ρ, ψ' y ≤ ψ y + C) :
    logGramOn X ρ ψ' k ≤ logGramOn X ρ ψ k + C := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have key := logGramOn_le_add hk hX h h' (Real.exp_pos (k * C)) fun p hp ↦ by
    rw [← integral_const_mul]
    refine integral_mono_ae (h.integrable p hp) ((h'.integrable p hp).const_mul _) ?_
    filter_upwards [hC] with y hy
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    nlinarith
  rwa [Real.log_exp, inv_mul_cancel_left₀ hk0.ne'] at key

/-- The density of half the sum of two functions. -/
private theorem IsCover.liftDensity_half_add_ge (hX : IsCover X π D d) {v w : Cn m → ℝ}
    (hv : IsSmoothPsh v) (hw : IsSmoothPsh w) {y : Cn m} (hy : y ∈ goodPart X π D) :
    (2 : ℝ)⁻¹ ^ n * liftDensity X π v y ≤
      liftDensity X π (fun x ↦ 2⁻¹ * v x + 2⁻¹ * w x) y := by
  have half : ∀ {u : Cn m → ℝ}, IsSmoothPsh u → IsSmoothPsh fun x ↦ 2⁻¹ * u x := fun hu ↦ by
    simpa using hu.combo hu (a := 2⁻¹) (b := 0) (by norm_num) le_rfl
  refine le_of_eq_of_le ?_ (hX.liftDensity_le_add (half hv) (half hw) hy)
  rw [liftDensity, liftDensity, maDensity, maDensity, complexHessian_const_mul, Matrix.det_smul,
    Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  ring

/-- Integrability of `f |p|² e^{-kψ}` for a function `f` that is bounded almost everywhere. -/
private theorem IsAdmissibleOn.integrable_mul {ρ : Measure (Cn m)} {ψ f : Cn m → ℝ} {k : ℕ}
    (h : IsAdmissibleOn X ρ ψ k) (hf : AEStronglyMeasurable f ρ) {C : ℝ}
    (hC : ∀ᵐ y ∂ρ, |f y| ≤ C) {p : MvPolynomial (Fin m) ℂ} (hp : p.totalDegree ≤ k) :
    Integrable (fun y ↦ f y * (‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)))) ρ :=
  (h.integrable p hp).bdd_mul hf hC

/-- One step in the increasing sequence: the change of the logarithm of the Gram determinant from
`v` to `w ≥ v` is at least a multiple of `∫ (w - v) MA(v)`. -/
private theorem IsCover.eventually_mul_integral_sub_le (hX : IsCover X π D d)
    (hl : IsLift X π D d lam) (hμ : IsNondegenerateOn X K μ) {v w : Cn m → ℝ}
    (hv : v ∈ smoothClass K φ) (hw : w ∈ smoothClass K φ) (hvw : ∀ y, v y ≤ w y) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      2⁻¹ * ((d : ℝ)⁻¹ * (2⁻¹ ^ n * ∫ y, (w y - v y) * liftDensity X π v y ∂lam)) - δ ≤
        logGramOn X (refMeasure π lam μ (Real.exp (-(1 * k)))) w k -
          logGramOn X (refMeasure π lam μ (Real.exp (-(1 * k)))) v k := by
  obtain ⟨hvs, -, ⟨C₁, hC₁⟩, -⟩ := id hv
  obtain ⟨hws, ⟨C₂, hC₂⟩, -, -⟩ := id hw
  have hu : (fun y ↦ 2⁻¹ * v y + 2⁻¹ * w y) ∈ smoothClass K φ :=
    smoothClass_combo hv hw (by norm_num) (by norm_num) (by norm_num)
  set u : Cn m → ℝ := fun y ↦ 2⁻¹ * v y + 2⁻¹ * w y with hudef
  have hfc : Continuous fun y ↦ w y - v y := hws.contDiff.continuous.sub hvs.contDiff.continuous
  have hf0 : ∀ y, 0 ≤ w y - v y := fun y ↦ sub_nonneg.2 (hvw y)
  have hfB : ∀ y, w y - v y ≤ C₂ + C₁ := fun y ↦ by linarith [hC₁ y, hC₂ y]
  have hae : ∀ᵐ y ∂lam, y ∈ goodPart X π D := mem_ae_iff.2 hl.compl_eq_zero
  have hint : ∀ {x : Cn m → ℝ}, x ∈ smoothClass K φ →
      Integrable (fun y ↦ (w y - v y) * liftDensity X π x y) lam := fun hx ↦
    (hX.integral_liftDensity_le hl hx.1 zero_le_one hx.2.1).1.bdd_mul hfc.aestronglyMeasurable
      (c := C₂ + C₁) (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hf0 y)]; exact hfB y)
  have hMA : 2⁻¹ ^ n * ∫ y, (w y - v y) * liftDensity X π v y ∂lam ≤
      ∫ y, (w y - v y) * liftDensity X π u y ∂lam := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((hint hv).const_mul _) (hint hu) ?_
    filter_upwards [hae] with y hy
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hX.liftDensity_half_add_ge hvs hws hy) (hf0 y)
  filter_upwards [hX.eventually_le_integral_bergmanOn hl hμ hu.1 hu.2.2.1 zero_le_one hu.2.1
    one_pos (c := fun k ↦ Real.exp (-(1 * k))) (fun k ↦ Real.exp_pos _) (fun k ↦ le_rfl)
    hfc.aestronglyMeasurable hfc.aestronglyMeasurable (fun y _ ↦ hf0 y) (fun y _ ↦ hfB y)
    (mul_pos two_pos hδ), eventually_ge_atTop 1] with k hk hk1
  have hc := Real.exp_pos (-(1 * k : ℝ))
  have av := hX.isAdmissibleOn_smoothClass hl hμ hv hc k
  have aw := hX.isAdmissibleOn_smoothClass hl hμ hw hc k
  have au := hX.isAdmissibleOn_smoothClass hl hμ hu hc k
  obtain ⟨e, he⟩ := au.exists_isONBOn
  have h1 := hk e he
  rw [one_pow, sub_self, mul_zero, sub_zero] at h1
  have h2 := logGramOn_le_add_const hk1 hX.nonempty aw au (C := 0)
    (.of_forall fun y ↦ by rw [hudef]; linarith [hvw y])
  have e1 : ∀ y, v y - u y = -2⁻¹ * (w y - v y) := fun y ↦ by rw [hudef]; ring
  have h3 := logGramOn_sub_le hk1 hX.nonempty au av he fun p hp ↦ by
    simp only [e1]
    refine au.integrable_mul (C := C₂ + C₁)
      (hfc.const_mul (-2⁻¹)).aestronglyMeasurable (.of_forall fun y ↦ ?_) hp
    rw [abs_mul, abs_of_nonneg (hf0 y), abs_neg, abs_of_pos (by norm_num)]
    linarith [hfB y, hf0 y]
  simp only [e1, mul_assoc, integral_const_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left hMA (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) d))
  linarith

/-- An increasing chain cannot have infinitely many large steps, if it is bounded. -/
private theorem tendsto_zero_of_eventually_le {F I : ℕ → ℕ → ℝ} {J : ℕ → ℝ} {κ C : ℝ} (hκ : 0 < κ)
    (hJ : ∀ j, 0 ≤ J j) (hI : ∀ j, Tendsto (I j) atTop (𝓝 (J j)))
    (h0 : ∀ j, ∀ᶠ k in atTop, F 0 k ≤ F j k) (hC : ∀ j, ∀ᶠ k in atTop, F j k - F 0 k ≤ C)
    (h : ∀ j l, j ≤ l → ∀ δ > 0, ∀ᶠ k in atTop, κ * I j l - δ ≤ F l k - F j k) :
    Tendsto J atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun j ↦ ha.trans_le (hJ j), fun a ha ↦ ?_⟩
  by_contra hcon
  have hfr : ∃ᶠ j in atTop, a / 2 < J j := fun hev ↦ hcon (hev.mono fun j hj ↦ by linarith)
  have chain : ∀ M : ℕ, ∃ j, a / 2 < J j ∧
      ∀ᶠ k in atTop, M * (κ * (a / 4)) ≤ F j k - F 0 k := by
    intro M
    induction M with
    | zero =>
      obtain ⟨j, hj⟩ := hfr.exists
      refine ⟨j, hj, (h0 j).mono fun k hk ↦ ?_⟩
      simpa using hk
    | succ M ih =>
      obtain ⟨j, hj, hjk⟩ := ih
      obtain ⟨l, hl, hIl, hjl⟩ := (hfr.and_eventually
        (((hI j).eventually_const_lt hj).and (eventually_ge_atTop j))).exists
      refine ⟨l, hl, ?_⟩
      filter_upwards [hjk, h j l hjl (κ * (a / 4)) (by positivity)] with k h1 h2
      have h3 := mul_lt_mul_of_pos_left hIl hκ
      push_cast
      linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (C / (κ * (a / 4)))
  obtain ⟨j, -, hj⟩ := chain M
  obtain ⟨k, h1, h2⟩ := (hj.and (hC j)).exists
  rw [div_lt_iff₀ (by positivity)] at hM
  linarith

/-- **Increasing sequences.** The Monge–Ampère measures of an increasing sequence that converges to
the envelope almost everywhere do not see the difference with the envelope in the limit. -/
theorem IsCover.tendsto_integral_envelope_sub (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ)
    {v : ℕ → Cn m → ℝ} (hv : ∀ j, v j ∈ smoothClass K φ) (hvm : ∀ y, Monotone fun j ↦ v j y)
    (hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y))) :
    Tendsto (fun j ↦ ∫ y, (envelope K φ y - v j y) * liftDensity X π (v j) y ∂lam)
      atTop (𝓝 0) := by
  have hae : ∀ᵐ y ∂lam, y ∈ goodPart X π D := mem_ae_iff.2 hl.compl_eq_zero
  have hsub := goodPart_union_subset (π := π) (D := D) hμ
  have hd : (0 : ℝ) < d := by exact_mod_cast hX.one_le
  have adm := fun j (k : ℕ) ↦ hX.isAdmissibleOn_smoothClass hl hμ (hv j)
    (Real.exp_pos (-(1 * k : ℝ))) k
  obtain ⟨C, hC⟩ := hX.exists_envelope_sub_le hμ hφ hb (hv 0)
  refine tendsto_zero_of_eventually_le
    (F := fun j k ↦ logGramOn X (refMeasure π lam μ (Real.exp (-(1 * k)))) (v j) k)
    (I := fun j l ↦ ∫ y, (v l y - v j y) * liftDensity X π (v j) y ∂lam)
    (κ := 2⁻¹ * (d : ℝ)⁻¹ * 2⁻¹ ^ n) (C := C) (by positivity) (fun j ↦ ?_) (fun j ↦ ?_)
    (fun j ↦ ?_) (fun j ↦ ?_) fun j l hjl δ hδ ↦ ?_
  · refine integral_nonneg_of_ae (hae.mono fun y hy ↦ mul_nonneg (sub_nonneg.2 ?_)
      (hX.liftDensity_nonneg (hv j).1 hy))
    exact hb.le_envelope (hv j) hy.1
  · obtain ⟨C', hC'⟩ := hX.exists_envelope_sub_le hμ hφ hb (hv j)
    have hi := (hX.integral_liftDensity_le hl (hv j).1 zero_le_one (hv j).2.1).1
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ C' * liftDensity X π (v j) y) (.of_forall fun l ↦ ?_) ?_ (hi.const_mul _) ?_
    · exact ((hv l).1.contDiff.continuous.sub
        (hv j).1.contDiff.continuous).aestronglyMeasurable.mul hi.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop j] with l hjl
      filter_upwards [hae] with y hy
      have h1 := sub_nonneg.2 (hvm y hjl)
      have h2 := hX.liftDensity_nonneg (hv j).1 hy
      rw [Real.norm_of_nonneg (mul_nonneg h1 h2)]
      refine mul_le_mul_of_nonneg_right ?_ h2
      linarith [hC' y (.inl hy), hb.le_envelope (hv l) hy.1]
    · filter_upwards [hlim] with y hy using (hy.sub_const _).mul_const _
  · filter_upwards [eventually_ge_atTop 1] with k hk
    simpa using logGramOn_le_add_const hk hX.nonempty (adm j k) (adm 0 k) (C := 0)
      (.of_forall fun y ↦ by simpa using hvm y (Nat.zero_le j))
  · filter_upwards [eventually_ge_atTop 1] with k hk
    rw [sub_le_iff_le_add']
    refine logGramOn_le_add_const hk hX.nonempty (adm 0 k) (adm j k) ?_
    filter_upwards [ae_mem_refMeasure hl hμ _] with y hy
    linarith [hC y hy, hb.le_envelope (hv j) (hsub hy)]
  · simpa only [mul_assoc] using
      hX.eventually_mul_integral_sub_le hl hμ (hv j) (hv l) (fun y ↦ hvm y hjl) hδ

/-! ### The comparison -/

/-- The regularized logarithm of a polynomial has logarithmic growth. -/
private theorem hasLogGrowth_log_sq_norm_add {p : MvPolynomial (Fin m) ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hp : p.totalDegree ≤ k) {τ : ℝ} (hτ : 0 < τ) :
    HasLogGrowth 1 fun z ↦ (k : ℝ)⁻¹ * Real.log (‖polyEval p z‖ ^ 2 + τ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Cn m) 1).exists_bound_of_continuousOn
    (continuous_polyEval p).continuousOn
  set B := Real.log (max M 1 ^ 2)
  have hB0 : 0 ≤ B := Real.log_nonneg (one_le_pow₀ (le_max_right _ _))
  have h1 := sq_norm_polyEval_le hp (a := 0) (B := B) one_pos fun z hz ↦ by
    calc ‖polyEval p z‖ ^ 2 ≤ max M 1 ^ 2 := by gcongr; exact (hM z hz).trans (le_max_left _ _)
      _ = Real.exp B := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (k * B) := Real.exp_le_exp.2 (le_mul_of_one_le_left hB0 hk1)
  refine ⟨B + (k : ℝ)⁻¹ * Real.log (1 + τ), fun z ↦ ?_⟩
  have h2 : 2 * Real.log (max 1 (‖z - 0‖ / 1)) ≤ logWeight z := by
    rw [sub_zero, div_one, logWeight,
      show 2 * Real.log (max 1 ‖z‖) = Real.log (max 1 ‖z‖ ^ 2) by rw [Real.log_pow]; norm_cast]
    refine Real.log_le_log (by positivity) ?_
    rcases le_total ‖z‖ 1 with h | h
    · rw [max_eq_left h]; nlinarith [sq_nonneg ‖z‖]
    · rw [max_eq_right h]; linarith
  have h3 : ‖polyEval p z‖ ^ 2 + τ ≤ Real.exp (k * (B + logWeight z)) * (1 + τ) := by
    have h4 : ‖polyEval p z‖ ^ 2 ≤ Real.exp (k * (B + logWeight z)) :=
      (h1 z).trans (Real.exp_le_exp.2 (by gcongr))
    have h5 : 1 ≤ Real.exp (k * (B + logWeight z)) :=
      Real.one_le_exp (mul_nonneg hk0.le (add_nonneg hB0 (logWeight_nonneg z)))
    nlinarith
  have h6 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp] at h6
  calc (k : ℝ)⁻¹ * Real.log (‖polyEval p z‖ ^ 2 + τ)
      ≤ (k : ℝ)⁻¹ * (k * (B + logWeight z) + Real.log (1 + τ)) := by gcongr
    _ = 1 * logWeight z + (B + (k : ℝ)⁻¹ * Real.log (1 + τ)) := by field_simp; ring

/-- A bound of a polynomial on `K` by `M e^{kφ}` gives the bound `M e^{kV}` on `X`, where `V` is the
envelope. -/
private theorem IsLocallyBoundedOn.sq_norm_polyEval_le (hb : IsLocallyBoundedOn X K φ)
    (hK : IsCompact K) (hφ : Continuous φ) {k : ℕ} (hk : 1 ≤ k) {p : MvPolynomial (Fin m) ℂ}
    (hp : p.totalDegree ≤ k) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ x ∈ K, ‖polyEval p x‖ ^ 2 ≤ M * Real.exp (k * φ x)) {y : Cn m} (hy : y ∈ X) :
    ‖polyEval p y‖ ^ 2 ≤ M * Real.exp (k * envelope K φ y) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨c, hc0, hc⟩ : ∃ c > (0 : ℝ), ∀ x ∈ K, 1 < c * Real.exp (k * φ x) := by
    obtain ⟨b, hb⟩ := (hK.image hφ).bddBelow
    refine ⟨Real.exp (-(k * b) + 1), Real.exp_pos _, fun x hx ↦ ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hb (mem_image_of_mem φ hx)) hk0.le
    rw [← Real.exp_add]
    exact Real.one_lt_exp_iff.2 (by linarith)
  have key : ∀ τ : ℝ, 0 < τ →
      ‖polyEval p y‖ ^ 2 ≤ (M + τ * c) * Real.exp (k * envelope K φ y) := fun τ hτ ↦ by
    have hMc : 0 < M + τ * c := by positivity
    have hs : IsSmoothPsh fun z ↦ (k : ℝ)⁻¹ * Real.log (‖polyEval p z‖ ^ 2 + τ) := by
      simpa using (isSmoothPsh_log_sq_norm_add p hτ).combo (isSmoothPsh_log_sq_norm_add p hτ)
        (inv_nonneg.2 hk0.le) le_rfl
    obtain ⟨B, hB⟩ := hasLogGrowth_log_sq_norm_add hk hp hτ
    have h1 := hb.le_envelope_of_lt hK hφ (hs.add_const (-((k : ℝ)⁻¹ * Real.log (M + τ * c))))
      ⟨B + -((k : ℝ)⁻¹ * Real.log (M + τ * c)), fun z ↦ by linarith [hB z]⟩ (fun x hx ↦ ?_) hy
    · rw [← sub_eq_add_neg, ← mul_sub, inv_mul_le_iff₀ hk0, sub_le_iff_le_add,
        Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log hMc, mul_comm] at h1
      linarith
    · rw [← sub_eq_add_neg, ← mul_sub, inv_mul_lt_iff₀ hk0, sub_lt_iff_lt_add,
        Real.log_lt_iff_lt_exp (by positivity), Real.exp_add, Real.exp_log hMc, mul_comm]
      have h2 := mul_lt_mul_of_pos_left (hc x hx) hτ
      linarith [hS x hx]
  have hlim : Tendsto (fun τ : ℝ ↦ (M + τ * c) * Real.exp (k * envelope K φ y)) (𝓝[>] 0)
      (𝓝 ((M + 0 * c) * Real.exp (k * envelope K φ y))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun τ hτ ↦ key τ hτ)

/-- (S1): (G2) for the measure `μ`. -/
private theorem logGramOn_add_mul_sub_le (hX : X.Nonempty) (hμ : IsNondegenerateOn X K μ)
    (hφ : Continuous φ) {h : Cn m → ℝ} (hh : Continuous h) {k : ℕ} (hk : 1 ≤ k)
    {e : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ} (he : IsONBOn X μ φ k e) (t : ℝ) :
    logGramOn X μ (fun y ↦ φ y + t * h y) k - logGramOn X μ φ k ≤
      t * ((polyDim X k : ℝ)⁻¹ * ∫ y, h y * bergmanOn φ k e y ∂μ) := by
  have := hμ.isFiniteMeasure
  have hψ : Continuous fun y ↦ φ y + t * h y := hφ.add (continuous_const.mul hh)
  refine (logGramOn_sub_le hk hX (hμ.isAdmissibleOn hφ k) (hμ.isAdmissibleOn hψ k) he
    fun p _ ↦ ?_).trans_eq ?_
  · exact integrable_of_compl_null hμ.isCompact hμ.compl_eq_zero
      ((hψ.sub hφ).mul (continuous_weighted p hφ k))
  · simp only [add_sub_cancel_left, mul_assoc, integral_const_mul]
    ring

/-- (S2): a weight `w` of `μ` against a weight `ψ ≤ w` on `K` of the auxiliary measure. -/
private theorem logGramOn_refMeasure_le (hX : X.Nonempty) (hμ : IsNondegenerateOn X K μ)
    {ψ w : Cn m → ℝ} {ε : ℝ} {k : ℕ} (hk : 1 ≤ k) (hw : IsAdmissibleOn X μ w k)
    (hψ : IsAdmissibleOn X (refMeasure π lam μ (Real.exp (-(ε * k)))) ψ k)
    (h : ∀ y ∈ K, ψ y ≤ w y) :
    logGramOn X (refMeasure π lam μ (Real.exp (-(ε * k)))) ψ k ≤ logGramOn X μ w k + ε := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have key := logGramOn_le_add hk hX hw hψ (Real.exp_pos (k * ε)) fun p hp ↦ by
    set c := Real.exp (-(ε * k)) with hc
    have hc0 : 0 < c := Real.exp_pos _
    have hi := hψ.integrable p hp
    rw [refMeasure, integrable_add_measure] at hi
    have hi2 : Integrable (fun y ↦ ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) μ :=
      (integrable_smul_measure (by simpa using hc0) ENNReal.ofReal_ne_top).1 hi.2
    have h1 : c * ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂μ ≤
        ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂refMeasure π lam μ c := by
      rw [refMeasure, integral_add_measure hi.1 hi.2, integral_smul_measure,
        ENNReal.toReal_ofReal hc0.le, smul_eq_mul]
      exact le_add_of_nonneg_left (integral_nonneg fun y ↦ by positivity)
    have h2 : ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * w y)) ∂μ ≤
        ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂μ := by
      refine integral_mono_ae (hw.integrable p hp) hi2 ?_
      filter_upwards [mem_ae_iff.2 hμ.compl_eq_zero] with y hy
      have := h y hy
      gcongr
    have h3 : Real.exp (k * ε) * c = 1 := by
      rw [hc, ← Real.exp_add, mul_comm ε, add_neg_cancel, Real.exp_zero]
    calc _ ≤ _ := h2
      _ = Real.exp (k * ε) * (c * ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂μ) := by
          rw [← mul_assoc, h3, one_mul]
      _ ≤ _ := by gcongr
  rwa [Real.log_exp, inv_mul_cancel_left₀ hk0.ne'] at key

/-- (S3): the Bernstein–Markov property and the envelope. -/
private theorem logGramOn_le_envelope (hX : X.Nonempty) (hb : IsLocallyBoundedOn X K φ)
    (hK : IsCompact K) (hφ : Continuous φ) {ρ : Measure (Cn m)} [IsFiniteMeasure ρ] {A : ℝ}
    (hA : ρ.real univ ≤ A) {ε C : ℝ} {k : ℕ} (hk : 1 ≤ k) (hμ : IsAdmissibleOn X μ φ k)
    (hV : IsAdmissibleOn X ρ (envelope K φ) k)
    (hBM : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → ∀ z ∈ K,
      ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
        C * Real.exp (ε * k) * ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ∂μ) :
    logGramOn X μ φ k ≤ logGramOn X ρ (envelope K φ) k + ε +
      (k : ℝ)⁻¹ * Real.log ((max C 0 + 1) * (A + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hA0 : 0 ≤ A := measureReal_nonneg.trans hA
  have hc : 0 < (max C 0 + 1) * (A + 1) := by positivity
  have key := logGramOn_le_add hk hX hV hμ (c := (max C 0 + 1) * (A + 1) * Real.exp (k * ε))
    (mul_pos hc (Real.exp_pos _)) fun p hp ↦ by
      set J := ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ∂μ
      have : 0 ≤ J := integral_nonneg fun x ↦ by positivity
      set S := (max C 0 + 1) * Real.exp (k * ε) * J with hS
      have hS0 : 0 ≤ S := by positivity
      have hK' : ∀ w ∈ K, ‖polyEval p w‖ ^ 2 ≤ S * Real.exp (k * φ w) := fun w hw ↦ by
        have h1 := hBM p hp w hw
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
        refine h1.trans ?_
        rw [hS, mul_comm ε]
        gcongr
        linarith [le_max_left C 0]
      have hpt : ∀ᵐ y ∂ρ, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * envelope K φ y)) ≤ S := by
        filter_upwards [mem_ae_iff.2 hV.compl_eq_zero] with y hy
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        exact hb.sq_norm_polyEval_le hK hφ hk hp hS0 hK' hy
      refine (integral_mono_ae (hV.integrable p hp) (integrable_const _) hpt).trans ?_
      rw [integral_const, smul_eq_mul]
      calc ρ.real univ * S ≤ (A + 1) * S := by gcongr; linarith
        _ = _ := by rw [hS]; ring
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp, mul_add,
    inv_mul_cancel_left₀ hk0.ne'] at key
  linarith

/-- Integrability of `h |p|² e^{-kψ}` when `ψ - t h` is also admissible and `h` is bounded below. -/
private theorem integrable_mul_weightedOn {ρ : Measure (Cn m)} {v h : Cn m → ℝ} {t R : ℝ} {k : ℕ}
    (ht : 0 < t) (hk : 1 ≤ k) (hv : Continuous v) (hh : Continuous h) (hR : ∀ y, -R ≤ h y)
    (hadm : IsAdmissibleOn X ρ (fun y ↦ v y + t * h y) k) (hadm' : IsAdmissibleOn X ρ v k)
    {p : MvPolynomial (Fin m) ℂ} (hp : p.totalDegree ≤ k) :
    Integrable (fun y ↦ h y *
      (‖polyEval p y‖ ^ 2 * Real.exp (-(k * (v y + t * h y))))) ρ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkt : (0 : ℝ) < k * t := mul_pos hk0 ht
  have hψ : Continuous fun y ↦ v y + t * h y := hv.add (continuous_const.mul hh)
  refine Integrable.mono' (((hadm'.integrable p hp).const_mul (k * t)⁻¹).add
    ((hadm.integrable p hp).const_mul |R|))
    (hh.mul (continuous_weighted p hψ k)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have habs : |h z| ≤ (k * t)⁻¹ * Real.exp (k * t * h z) + |R| := by
    have h1 : h z ≤ (k * t)⁻¹ * Real.exp (k * t * h z) := by
      rw [inv_mul_eq_div, le_div_iff₀ hkt, mul_comm]
      linarith [Real.add_one_le_exp (k * t * h z)]
    have h2 : 0 ≤ (k * t)⁻¹ * Real.exp (k * t * h z) := by positivity
    rw [abs_le]
    constructor
    · linarith [hR z, le_abs_self R]
    · linarith [abs_nonneg R]
  have hexp : Real.exp (k * t * h z) * Real.exp (-(k * (v z + t * h z))) =
      Real.exp (-(k * v z)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hW : 0 ≤ ‖polyEval p z‖ ^ 2 * Real.exp (-(k * (v z + t * h z))) := by positivity
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hW]
  refine (mul_le_mul_of_nonneg_right habs hW).trans_eq ?_
  rw [Pi.add_apply, ← hexp]
  ring

/-- (S4): (G2) at the weight `v + t h`. -/
private theorem mul_integral_le_logGramOn_sub (hX : X.Nonempty) {ρ : Measure (Cn m)}
    {v h : Cn m → ℝ} {t R : ℝ} {k : ℕ} (ht : 0 < t) (hk : 1 ≤ k) (hv : Continuous v)
    (hh : Continuous h) (hR : ∀ y, -R ≤ h y)
    (hadm : IsAdmissibleOn X ρ (fun y ↦ v y + t * h y) k) (hadm' : IsAdmissibleOn X ρ v k)
    {e : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : IsONBOn X ρ (fun y ↦ v y + t * h y) k e) :
    t * ((polyDim X k : ℝ)⁻¹ * ∫ y, h y * bergmanOn (fun y ↦ v y + t * h y) k e y ∂ρ) ≤
      logGramOn X ρ (fun y ↦ v y + t * h y) k - logGramOn X ρ v k := by
  have key := logGramOn_sub_le (ψ' := v) hk hX hadm hadm' he fun p hp ↦ by
    refine ((integrable_mul_weightedOn ht hk hv hh hR hadm hadm' hp).const_mul (-t)).congr
      (.of_forall fun z ↦ ?_)
    ring
  have h1 : ∀ y, (v y - (v y + t * h y)) * bergmanOn (fun y ↦ v y + t * h y) k e y =
      -t * (h y * bergmanOn (fun y ↦ v y + t * h y) k e y) := fun y ↦ by ring
  simp only [h1, integral_const_mul] at key
  linear_combination key

/-- (S4): (G2) at `v`, for the change of the weight to the envelope. -/
private theorem IsCover.logGramOn_envelope_sub_le (hX : IsCover X π D d)
    (hl : IsLift X π D d lam) (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {v : Cn m → ℝ} (hv : v ∈ smoothClass K φ) {c : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hadm : IsAdmissibleOn X (refMeasure π lam μ c) v k)
    (hV : IsAdmissibleOn X (refMeasure π lam μ c) (envelope K φ) k)
    {e : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : IsONBOn X (refMeasure π lam μ c) v k e) :
    logGramOn X (refMeasure π lam μ c) (envelope K φ) k -
        logGramOn X (refMeasure π lam μ c) v k ≤
      (polyDim X k : ℝ)⁻¹ *
        ∫ y, (envelope K φ y - v y) * bergmanOn v k e y ∂refMeasure π lam μ c := by
  obtain ⟨C, hC⟩ := hX.exists_envelope_sub_le hμ hφ hb hv
  refine logGramOn_sub_le hk hX.nonempty hadm hV he fun p hp ↦
    hadm.integrable_mul (C := C) ((hb.aestronglyMeasurable_envelope hX.isClosed hμ.isCompact hφ
      hadm.compl_eq_zero).sub hv.1.contDiff.continuous.aestronglyMeasurable) ?_ hp
  filter_upwards [ae_mem_refMeasure hl hμ c] with y hy
  change |envelope K φ y - v y| ≤ C
  rw [abs_of_nonneg (sub_nonneg.2 (hb.le_envelope hv (goodPart_union_subset hμ hy)))]
  exact hC y hy

/-- Admissibility of the envelope. -/
private theorem IsCover.isAdmissibleOn_envelope (hX : IsCover X π D d)
    (hl : IsLift X π D d lam) (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {v : Cn m → ℝ} (hv : v ∈ smoothClass K φ) {c : ℝ}
    (hc : 0 < c) (k : ℕ) :
    IsAdmissibleOn X (refMeasure π lam μ c) (envelope K φ) k := by
  obtain ⟨C, hC⟩ := hv.2.2.1
  exact hX.isAdmissibleOn_refMeasure hl hμ
    (hb.aestronglyMeasurable_envelope hX.isClosed hμ.isCompact hφ
      (measure_mono_null (compl_subset_compl.2 fun y (hy : y ∈ goodPart X π D) ↦ hy.1)
        hl.compl_eq_zero))
    (hb.aestronglyMeasurable_envelope hX.isClosed hμ.isCompact hφ
      (measure_mono_null (compl_subset_compl.2 hμ.subset) hμ.compl_eq_zero))
    (fun y hy ↦ (hC y).trans (hb.le_envelope hv hy)) hc k

/-- **The comparison** (S1)-(S4): the Bergman measures of `(μ, φ)` are compared with those of the
auxiliary measures for the smooth weights `v` and `v + t h`. -/
theorem IsCover.eventually_integral_sub_le (hX : IsCover X π D d)
    (hl : IsLift X π D d lam) (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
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
        (polyDim X k : ℝ)⁻¹ * ∫ y, h y * bergmanOn φ k (e k) y ∂μ := by
  have _ := hhB -- the comparison is true without a bound of the growth of `h`
  have hvc := hv.1.contDiff.continuous
  have hhc := hh.contDiff.continuous
  obtain ⟨A, hA⟩ := hX.exists_refMeasure_le hl hμ
  obtain ⟨C, hC⟩ := hBM ε hε
  obtain ⟨C₁, hC₁⟩ := hv.2.2.1
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * Real.log ((max C 0 + 1) * (A + 1))) atTop
      (𝓝 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const (Real.log ((max C 0 + 1) * (A + 1)))
  filter_upwards [hlim.eventually_lt_const (mul_pos ht hη), eventually_ge_atTop 1]
    with k hsmall hk e₁ he₁ e₂ he₂
  have hc : 0 < Real.exp (-(ε * k)) := Real.exp_pos _
  obtain ⟨hfin, hAk⟩ := hA (Real.exp (-(ε * k))) hc.le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have av := hX.isAdmissibleOn_smoothClass hl hμ hv hc k
  have aV := hX.isAdmissibleOn_envelope hl hμ hφ hb hv hc k
  have hψc : Continuous fun y ↦ v y + t * h y := hvc.add (hhc.const_mul t)
  have aψ : IsAdmissibleOn X (refMeasure π lam μ (Real.exp (-(ε * k))))
      (fun y ↦ v y + t * h y) k :=
    hX.isAdmissibleOn_refMeasure hl hμ hψc.aestronglyMeasurable hψc.aestronglyMeasurable
      (C := C₁ + t * R) (fun y _ ↦ by
        linarith [hC₁ y, mul_le_mul_of_nonneg_left (hR y) ht.le]) hc k
  have S1 := logGramOn_add_mul_sub_le hX.nonempty hμ hφ hhc hk (he k hk) t
  have S2 := logGramOn_refMeasure_le (w := fun y ↦ φ y + t * h y) hX.nonempty hμ hk
    (hμ.isAdmissibleOn (hφ.add (hhc.const_mul t)) k) aψ
    fun y hy ↦ add_le_add_left (hv.2.2.2 y hy).le _
  have S3 := logGramOn_le_envelope hX.nonempty hb hμ.isCompact hφ hAk hk
    (hμ.isAdmissibleOn hφ k) aV (hC k hk)
  have S4 := hX.logGramOn_envelope_sub_le hl hμ hφ hb hv hk av aV he₁
  have S5 := mul_integral_le_logGramOn_sub hX.nonempty ht hk hvc hhc hR aψ av he₂
  refine le_of_mul_le_mul_left ?_ ht
  have h2 : ∀ x y : ℝ, t * (x - t⁻¹ * y - 2 * ε / t - η) = t * x - y - 2 * ε - t * η := by
    intro x y
    field_simp
  rw [h2]
  linarith

end Pluripotential
