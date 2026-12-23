/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Geometry.Volume
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic

/-!
# A submanifold with a Bernstein inequality is algebraic

Theorem 11 of the paper (Berman and Ortega-Cerdà, MR3805019). The manifold is covered by charts
and the cubes of the charts are divided into cells of side comparable to `1 / k`. By the Poincaré
inequality on the cells and the Bernstein inequality, a polynomial of degree at most `k` with mean
zero in all the cells vanishes, so that the dimension of the space of polynomials is `O(kⁿ)`.
See `blueprint/M10_Converse.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)} {ρ : ℝ} {a : Rn m} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m}

/-- The closed box of `ℝⁿ` with corners `a` and `b`. -/
private def box (a b : Fin n → ℝ) : Set (Rn n) := {u | ∀ i, u i ∈ Icc (a i) (b i)}

private lemma box_eq_preimage (a b : Fin n → ℝ) :
    box a b = WithLp.ofLp ⁻¹' univ.pi fun i ↦ Icc (a i) (b i) := by
  ext u; simp [box, Pi.le_def, forall_and]

private lemma isClosed_box (a b : Fin n → ℝ) : IsClosed (box a b) := by
  rw [box_eq_preimage]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage (PiLp.continuous_ofLp _ _)

private lemma convex_box (a b : Fin n → ℝ) : Convex ℝ (box a b) := by
  intro u hu v hv s t hs ht hst i
  exact convex_Icc (a i) (b i) (hu i) (hv i) hs ht hst

private lemma volume_box (a b : Fin n → ℝ) :
    volume (box a b) = ∏ i, ENNReal.ofReal (b i - a i) := by
  rw [box_eq_preimage, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc]

private lemma dist_le_of_mem_box {a : Fin n → ℝ} {s : ℝ} (hs : 0 ≤ s) {u v : Rn n}
    (hu : u ∈ box a fun i ↦ a i + 2 * s) (hv : v ∈ box a fun i ↦ a i + 2 * s) :
    dist u v ≤ 2 * √n * s := by
  have h : ∀ i, dist (u i) (v i) ^ 2 ≤ (2 * s) ^ 2 := fun i ↦ by
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have := Real.dist_le_of_mem_Icc (hu i) (hv i)
    linarith
  rw [EuclideanSpace.dist_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ h i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  ring

private lemma isBounded_box (a : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Bornology.IsBounded (box a fun i ↦ a i + 2 * s) :=
  Metric.isBounded_iff.2 ⟨_, fun _ hu _ hv ↦ dist_le_of_mem_box hs hu hv⟩

private lemma isCompact_box (a : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    IsCompact (box a fun i ↦ a i + 2 * s) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_box _ _) (isBounded_box a hs)

private lemma volume_real_box (a : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (box a fun i ↦ a i + 2 * s) = (2 * s) ^ n := by
  rw [measureReal_def, volume_box]
  simp only [add_sub_cancel_left]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity)]

/-- The Poincaré inequality on a box, for a function of mean zero. -/
private lemma lintegral_box_le {a : Fin n → ℝ} {s : ℝ} (hs : 0 < s) {F : Rn n → ℝ}
    (hF : ContDiffOn ℝ 1 F (box a fun i ↦ a i + 2 * s))
    (h0 : ∫ u in box a (fun i ↦ a i + 2 * s), F u = 0) {r : ℝ} (hr : 1 ≤ r) {A : ℝ}
    (hA : 2 * volume.real (ball (0 : Rn n) 1) * √n ^ (n + 1) * s ≤ A) :
    ∫⁻ u in box a (fun i ↦ a i + 2 * s), ‖F u‖ₑ ^ r ≤
      ENNReal.ofReal (A ^ r) *
        ∫⁻ u in box a (fun i ↦ a i + 2 * s), ‖fderiv ℝ F u‖ₑ ^ r := by
  set Q := box a fun i ↦ a i + 2 * s
  have hvol : volume.real Q = (2 * s) ^ n := volume_real_box a hs.le
  have hQ0 : volume Q ≠ 0 := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at hvol
    exact (pow_pos (by positivity : (0 : ℝ) < 2 * s) n).ne hvol
  have h := TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex (μ := volume) (S := Q)
    (convex_box _ _) (isBounded_box a hs.le) hF subset_rfl hQ0 hr
  have hav : ⨍ u in Q, F u = 0 := by rw [setAverage_eq, h0, smul_zero]
  simp only [hav, sub_zero] at h
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  refine Real.rpow_le_rpow (by positivity) (le_trans ?_ hA) (by linarith)
  have hdiam : diam Q ≤ 2 * √n * s :=
    diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ dist_le_of_mem_box hs.le hu hv
  rw [finrank_euclideanSpace_fin, hvol, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ diam_nonneg hdiam (n + 1))
    measureReal_nonneg).trans_eq ?_
  rw [show 2 * √n * s = √n * (2 * s) by ring, mul_pow, pow_succ (2 * s)]
  ring

/-- The corners of the subdivision of the cube of half side `N s` into boxes of half side `s`. -/
private def corner (N : ℕ) (s : ℝ) (j : Fin n → Fin N) : Fin n → ℝ :=
  fun i ↦ -(N * s) + 2 * s * (j i : ℕ)

private def cell (N : ℕ) (s : ℝ) (j : Fin n → Fin N) : Set (Rn n) :=
  box (corner N s j) fun i ↦ corner N s j i + 2 * s

private lemma cell_subset_cube {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (j : Fin n → Fin N) :
    cell N s j ⊆ cube n (N * s) := by
  intro u hu i
  obtain ⟨h1, h2⟩ := hu i
  simp only [corner] at h1 h2
  have hj : ((j i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (j i).isLt
  have hj0 : (0 : ℝ) ≤ (j i : ℕ) := Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_left hj (mul_nonneg zero_le_two hs)
  have h4 := mul_nonneg (mul_nonneg zero_le_two hs) hj0
  rw [abs_le]
  constructor <;> linarith

private lemma cube_subset_iUnion_cell {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s) :
    cube n (N * s) ⊆ ⋃ j : Fin n → Fin N, cell N s j := by
  intro u hu
  set t : Fin n → ℝ := fun i ↦ (u i + N * s) / (2 * s)
  have ht0 : ∀ i, 0 ≤ t i := fun i ↦ by
    have := (abs_le.1 (hu i)).1
    exact div_nonneg (by linarith) (by positivity)
  have htN : ∀ i, t i ≤ N := fun i ↦ by
    have := (abs_le.1 (hu i)).2
    rw [div_le_iff₀ (by positivity)]; linarith
  refine mem_iUnion.2 ⟨fun i ↦ ⟨min ⌊t i⌋₊ (N - 1), by omega⟩, fun i ↦ ?_⟩
  have hut : u i = -(N * s) + 2 * s * t i := by
    simp only [t]; field_simp; ring
  have hlow : ((min ⌊t i⌋₊ (N - 1) : ℕ) : ℝ) ≤ t i :=
    (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (ht0 i))
  have hup : t i ≤ (min ⌊t i⌋₊ (N - 1) : ℕ) + 1 := by
    rcases le_total ⌊t i⌋₊ (N - 1) with h | h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right h, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_add_cancel]
      exact htN i
  simp only [corner, mem_Icc]
  have h1 := mul_le_mul_of_nonneg_left hlow (mul_nonneg zero_le_two hs.le)
  have h2 := mul_le_mul_of_nonneg_left hup (mul_nonneg zero_le_two hs.le)
  constructor <;> linarith

private lemma aedisjoint_cell {N : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Pairwise (Function.onFun (AEDisjoint volume) fun j : Fin n → Fin N ↦ cell N s j) := by
  intro j j' hjj
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hjj
  have hinter : cell N s j ∩ cell N s j' =
      box (fun i ↦ max (corner N s j i) (corner N s j' i))
        (fun i ↦ min (corner N s j i + 2 * s) (corner N s j' i + 2 * s)) := by
    ext u
    simp only [cell, box, mem_inter_iff, mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff]
    exact ⟨fun h i ↦ ⟨⟨(h.1 i).1, (h.2 i).1⟩, (h.1 i).2, (h.2 i).2⟩,
      fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩⟩
  change volume (cell N s j ∩ cell N s j') = 0
  rw [hinter, volume_box]
  refine Finset.prod_eq_zero (Finset.mem_univ i) (ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 ?_))
  have key : ∀ x y : Fin N, x < y → -((N : ℝ) * s) + 2 * s * (x : ℕ) + 2 * s ≤
      -(N * s) + 2 * s * (y : ℕ) := fun x y hxy ↦ by
    have h : ((x : ℕ) : ℝ) + 1 ≤ (y : ℕ) := by exact_mod_cast hxy
    have := mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two hs)
    linarith
  simp only [corner]
  rcases lt_or_gt_of_ne hi with h | h
  · exact (min_le_left _ _).trans ((key _ _ h).trans (le_max_right _ _))
  · exact (min_le_right _ _).trans ((key _ _ h).trans (le_max_left _ _))

/-- In the case `q = ∞` the Bernstein inequality bounds the tangential gradient everywhere. -/
private lemma norm_tangentialGradient_le_of_top (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (p : MvPolynomial (Fin m) ℝ) {k : ℕ} (hdeg : (p.totalDegree : ℝ) ≤ k) {C₀ : ℝ≥0} {B : ℝ}
    (hB0 : 0 ≤ B) (hfB : ∀ x, |polyFun M p x| ≤ B)
    (hB : eLpNorm (tangentialGradient M p) ⊤ (vol n M) ≤
      C₀ * p.totalDegree * eLpNorm (polyFun M p) ⊤ (vol n M)) :
    ∀ x, ‖tangentialGradient M p x‖ ≤ C₀ * k * B := by
  have := isOpenPosMeasure_vol hM hs
  have hfc : Continuous (polyFun M p) := (MvPolynomial.continuous_eval p).comp (by fun_prop)
  have hgc := continuous_tangentialGradient hM hs p
  rw [eLpNorm_exponent_top hgc.aestronglyMeasurable,
    eLpNorm_exponent_top hfc.aestronglyMeasurable] at hB
  have h1 : eLpNormEssSup (polyFun M p) (vol n M) ≤ ENNReal.ofReal B :=
    eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hfB)
  have h2 : ∀ᵐ x ∂vol n M, ‖tangentialGradient M p x‖ ≤ C₀ * k * B := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (tangentialGradient M p) (vol n M)] with x hx
    have h3 : ‖tangentialGradient M p x‖ₑ ≤ ENNReal.ofReal (C₀ * k * B) := by
      refine hx.trans (hB.trans ?_)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul C₀.coe_nonneg,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
      gcongr
      exact_mod_cast hdeg
    rw [← ofReal_norm] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  intro x
  have hcl : IsClosed {x : M | ‖tangentialGradient M p x‖ ≤ C₀ * k * B} :=
    isClosed_le hgc.norm continuous_const
  have : {x : M | ‖tangentialGradient M p x‖ ≤ C₀ * k * B} = univ := by
    rw [← hcl.closure_eq]
    exact (Measure.dense_of_ae h2).closure_eq
  exact this.ge (mem_univ x)

/-- A function of mean zero on a box is bounded by the bound of its gradient times the diameter. -/
private lemma norm_le_of_mean_zero (hρ : 0 < ρ) (hg : IsGraphChart M a ρ P g)
    (p : MvPolynomial (Fin m) ℝ) {c : Fin n → ℝ} {s : ℝ} (hs0 : 0 < s)
    (hcell : box c (fun i ↦ c i + 2 * s) ⊆ cube n (ρ / 2)) {L : ℝ} (hL : 0 ≤ L)
    (h4 : ∀ x, ‖tangentialGradient M p x‖ ≤ L)
    (hmean : ∫ u in box c (fun i ↦ c i + 2 * s), MvPolynomial.eval (fun i ↦ g u i) p = 0)
    {u : Rn n} (huj : u ∈ box c fun i ↦ c i + 2 * s) :
    ‖MvPolynomial.eval (fun i ↦ g u i) p‖ ≤ 2 * L * (2 * √n * s) := by
  set F : Rn n → ℝ := fun u ↦ MvPolynomial.eval (fun i ↦ g u i) p
  set Q := box c fun i ↦ c i + 2 * s
  change ‖F u‖ ≤ _
  change ∫ u in Q, F u = 0 at hmean
  have hcube : cube n (ρ / 2) ⊆ cube n ρ := fun u hu i ↦ (hu i).trans (by linarith)
  obtain ⟨V, hV, hsub, hgV⟩ := hg.contDiffOn
  have hFV : ContDiffOn ℝ ∞ F V := (contDiff_eval p).comp_contDiffOn hgV
  have hlip : ∀ v ∈ Q, ‖F u - F v‖ ≤ 2 * L * (2 * √n * s) := by
    intro v hv
    have hd : ∀ w ∈ Q, DifferentiableAt ℝ F w := by
      intro w hw
      exact (hFV.contDiffAt (hV.mem_nhds (hsub (hcube (hcell hw))))).differentiableAt
        (by simp)
    have hbd : ∀ w ∈ Q, ‖fderiv ℝ F w‖ ≤ 2 * L := by
      intro w hw
      have hm := hg.mem w (hcube (hcell hw))
      have hlt : ∀ i, |w i| < ρ := fun i ↦ (hcell hw i).trans_lt (by linarith)
      exact (hg.norm_fderiv_le p hlt (x := ⟨_, hm⟩) rfl).trans
        (mul_le_mul_of_nonneg_left (h4 _) zero_le_two)
    refine ((convex_box _ _).norm_image_sub_le_of_norm_fderiv_le hd hbd hv huj).trans ?_
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (dist_le_of_mem_box hs0.le huj hv) (by positivity)
  have hvol : volume.real Q = (2 * s) ^ n := volume_real_box _ hs0.le
  have hfin : volume Q < ⊤ := (isCompact_box _ hs0.le).measure_lt_top
  have h5 := norm_setIntegral_le_of_norm_le_const (μ := volume) hfin hlip
  rw [integral_sub (integrableOn_const (C := F u) hfin.ne)
    (show IntegrableOn F Q from
      (hFV.continuousOn.mono ((hcell.trans hcube).trans hsub)).integrableOn_compact
        (isCompact_box _ hs0.le)).integrable,
    hmean, sub_zero, setIntegral_const, norm_smul, Real.norm_of_nonneg measureReal_nonneg,
    mul_comm, hvol] at h5
  exact le_of_mul_le_mul_right h5 (pow_pos (by positivity) n)

/-- The Bernstein inequality in `L^q`, `q < ∞`, in terms of integrals. -/
private lemma gradient_lintegral_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (p : MvPolynomial (Fin m) ℝ) {k : ℕ} (hdeg : (p.totalDegree : ℝ) ≤ k) {C₀ : ℝ≥0}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤)
    (hB : eLpNorm (tangentialGradient M p) q (vol n M) ≤
      C₀ * p.totalDegree * eLpNorm (polyFun M p) q (vol n M)) :
    ∫⁻ x, ‖polyFun M p x‖ₑ ^ q.toReal ∂vol n M ≠ ⊤ ∧
      ∫⁻ x, ‖tangentialGradient M p x‖ₑ ^ q.toReal ∂vol n M ≤
        ENNReal.ofReal ((C₀ * k) ^ q.toReal) *
          ∫⁻ x, ‖polyFun M p x‖ₑ ^ q.toReal ∂vol n M := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := isFiniteMeasure_vol hM hs
  have hfc : Continuous (polyFun M p) := (MvPolynomial.continuous_eval p).comp (by fun_prop)
  set r := q.toReal with hrdef
  have hr0 : 0 < r := by
    have := ENNReal.toReal_mono hqt hq
    rw [ENNReal.toReal_one] at this
    linarith
  have hr0' : 0 ≤ r := hr0.le
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  set I := ∫⁻ x, ‖polyFun M p x‖ₑ ^ r ∂vol n M with hI
  set J := ∫⁻ x, ‖tangentialGradient M p x‖ₑ ^ r ∂vol n M with hJ
  refine ⟨?_, ?_⟩
  · have h1 := (hfc.memLp_of_hasCompactSupport (p := q) (μ := vol n M)
      (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hfc.aestronglyMeasurable, ← hrdef,
      ← hI] at h1
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at h1
    exact lt_irrefl _ h1
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
        (continuous_tangentialGradient hM hs p).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hfc.aestronglyMeasurable, ← hrdef,
      ← hI, ← hJ] at hB
    have h1 := ENNReal.rpow_le_rpow hB hr0'
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0', one_div, ENNReal.rpow_inv_rpow hr0.ne',
      ENNReal.rpow_inv_rpow hr0.ne'] at h1
    refine h1.trans (mul_le_mul_left ?_ _)
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0',
      ENNReal.ofReal_mul C₀.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
    exact ENNReal.rpow_le_rpow (by gcongr; exact_mod_cast hdeg) hr0'

/-- The derivative of `p` in a chart is controlled by the tangential gradient of `p`. -/
private lemma lintegral_fderiv_chart_le (hρ : 0 < ρ) {a : M} (hg : IsGraphChart M a ρ P g)
    {C₂ : ℝ≥0}
    (hlow : ∀ S ⊆ cube n ρ, MeasurableSet S → ∀ G : Rn m → ℝ≥0∞, Measurable G →
      ∫⁻ u in S, G (g u) ≤ C₂ * ∫⁻ y in {y : M | (y : Rn m) ∈ g '' S}, G y ∂vol n M)
    (p : MvPolynomial (Fin m) ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ u in cube n (ρ / 2), ‖fderiv ℝ (fun u ↦ MvPolynomial.eval (fun l ↦ g u l) p) u‖ₑ ^ r ≤
      C₂ * (ENNReal.ofReal (2 ^ r) * ∫⁻ x, ‖tangentialGradient M p x‖ₑ ^ r ∂vol n M) := by
  set F : Rn n → ℝ := fun u ↦ MvPolynomial.eval (fun l ↦ g u l) p
  set J := ∫⁻ x, ‖tangentialGradient M p x‖ₑ ^ r ∂vol n M with hJ
  have hr0' := hr
  have hcube : cube n (ρ / 2) ⊆ cube n ρ := fun u hu i ↦ (hu i).trans (by linarith)
  have hgrad : ∀ u ∈ cube n (ρ / 2), ∀ x : M, g u = x →
      ‖fderiv ℝ F u‖ ≤ 2 * ‖tangentialGradient M p x‖ := fun u hu x hx ↦
    hg.norm_fderiv_le p (fun l ↦ (hu l).trans_lt (by linarith)) hx
  set G : Rn m → ℝ≥0∞ := fun y ↦ ‖fderiv ℝ F (P (y - a))‖ₑ ^ r
  have hG : Measurable G :=
    ((measurable_fderiv ℝ F).comp
      (by fun_prop : Measurable fun y : Rn m ↦ P (y - a))).eNorm.pow_const r
  have hGu : ∀ u ∈ cube n (ρ / 2), G (g u) = ‖fderiv ℝ F u‖ₑ ^ r := fun u hu ↦ by
    simp only [G, hg.proj u (hcube hu)]
  have hclosed : IsClosed (cube n (ρ / 2)) := by
    have : cube n (ρ / 2) = ⋂ i, {u : Rn n | |u i| ≤ ρ / 2} := by
      ext u; simp [cube]
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  have hcpt : IsCompact (cube n (ρ / 2)) :=
    (isCompact_box (fun _ ↦ -(ρ / 2)) (half_pos hρ).le).of_isClosed_subset hclosed
      fun u hu i ↦ by
        have := abs_le.1 (hu i)
        exact ⟨this.1, by linarith [this.2]⟩
  have himg : IsCompact (g '' cube n (ρ / 2)) := by
    obtain ⟨V, -, hsub, hgV⟩ := hg.contDiffOn
    exact hcpt.image_of_continuousOn (hgV.continuousOn.mono (hcube.trans hsub))
  have hmeas : MeasurableSet {y : M | (y : Rn m) ∈ g '' cube n (ρ / 2)} :=
    (himg.isClosed.preimage continuous_subtypeVal).measurableSet
  rw [← setLIntegral_congr_fun hclosed.measurableSet hGu]
  refine (hlow _ hcube hclosed.measurableSet G hG).trans
    (mul_le_mul_right ?_ _)
  rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' hmeas fun y hy ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  obtain ⟨u, hu, hgu⟩ := hy
  rw [← hgu, hGu u hu, ← ofReal_norm, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0',
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0',
    ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow zero_le_two (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hgrad u hu y hgu) hr0')

/-- The integral of `|p| ^ r` is controlled by the gradient if `p` has mean zero in all boxes. -/
private lemma lintegral_le_of_mean_zero (hρ : 0 < ρ) {ι : Type*} [Fintype ι] (a : ι → M)
    (P : ι → Rn m →L[ℝ] Rn n) (g : ι → Rn n → Rn m)
    (hg : ∀ i, IsGraphChart M (a i) ρ (P i) (g i))
    (ht : ∀ x : M, ∃ i, x ∈ ball (a i) (ρ / 2)) {C₁ C₂ : ℝ≥0}
    (hup : ∀ (b : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M b ρ P g → ∀ r ≤ ρ, ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ y in {y : M | dist (y : Rn m) b ≤ r}, F y ∂vol n M ≤ C₁ * ∫⁻ u in cube n r, F (g u))
    (hlow : ∀ (b : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M b ρ P g → ∀ S ⊆ cube n ρ, MeasurableSet S → ∀ F : Rn m → ℝ≥0∞,
        Measurable F → ∫⁻ u in S, F (g u) ≤
          C₂ * ∫⁻ y in {y : M | (y : Rn m) ∈ g '' S}, F y ∂vol n M)
    (p : MvPolynomial (Fin m) ℝ) {N : ℕ} (hN : 0 < N) {s : ℝ} (hs0 : 0 < s)
    (hNs : (N : ℝ) * s = ρ / 2) {A : ℝ}
    (hA : 2 * volume.real (ball (0 : Rn n) 1) * √n ^ (n + 1) * s ≤ A) {r : ℝ} (hr1 : 1 ≤ r)
    (hmean : ∀ i (j : Fin n → Fin N),
      ∫ u in cell N s j, MvPolynomial.eval (fun l ↦ g i u l) p = 0) :
    ∫⁻ x, ‖polyFun M p x‖ₑ ^ r ∂vol n M ≤ Fintype.card ι *
      (C₁ * (ENNReal.ofReal (A ^ r) * (C₂ * (ENNReal.ofReal (2 ^ r) *
        ∫⁻ x, ‖tangentialGradient M p x‖ₑ ^ r ∂vol n M)))) := by
  set F : ι → Rn n → ℝ := fun i u ↦ MvPolynomial.eval (fun l ↦ g i u l) p
  set I := ∫⁻ x, ‖polyFun M p x‖ₑ ^ r ∂vol n M with hI
  set J := ∫⁻ x, ‖tangentialGradient M p x‖ₑ ^ r ∂vol n M
  have hr0' : 0 ≤ r := zero_le_one.trans hr1
  have hcube : cube n (ρ / 2) ⊆ cube n ρ := fun u hu i ↦ (hu i).trans (by linarith)
  have hcell : ∀ j : Fin n → Fin N, cell N s j ⊆ cube n (ρ / 2) := fun j ↦
    hNs ▸ cell_subset_cube hs0.le j
  have hcover : cube n (ρ / 2) ⊆ ⋃ j : Fin n → Fin N, cell N s j :=
    hNs ▸ cube_subset_iUnion_cell hN hs0
  have : 0 ≤ A := le_trans (by positivity) hA
  have hC1 : ∀ i j, ContDiffOn ℝ 1 (F i) (cell N s j) := by
    intro i j
    obtain ⟨V, -, hsub, hgV⟩ := (hg i).contDiffOn
    exact (((contDiff_eval p).comp_contDiffOn hgV).of_le (by exact_mod_cast le_top)).mono
      (((hcell j).trans hcube).trans hsub)
  have hdF : ∀ i, ∫⁻ u in cube n (ρ / 2), ‖fderiv ℝ (F i) u‖ₑ ^ r ≤
      C₂ * (ENNReal.ofReal (2 ^ r) * J) := fun i ↦
    lintegral_fderiv_chart_le hρ (hg i) (hlow _ ρ (P i) (g i) (hg i)) p hr0'
  have hchart : ∀ i : ι,
      ∫⁻ x in ball (a i) (ρ / 2), ‖polyFun M p x‖ₑ ^ r ∂vol n M ≤
        C₁ * (ENNReal.ofReal (A ^ r) * (C₂ * (ENNReal.ofReal (2 ^ r) * J))) := by
    intro i
    set G : Rn m → ℝ≥0∞ := fun y ↦ ‖MvPolynomial.eval (fun i ↦ y i) p‖ₑ ^ r
    have hG : Measurable G :=
      (contDiff_eval p).continuous.measurable.eNorm.pow_const r
    have h1 : ∫⁻ x in ball (a i) (ρ / 2), ‖polyFun M p x‖ₑ ^ r ∂vol n M ≤
        C₁ * ∫⁻ u in cube n (ρ / 2), G (g i u) :=
      (lintegral_mono_set fun y hy ↦ (mem_ball.1 hy).le).trans
        (hup _ ρ (P i) (g i) (hg i) (ρ / 2) (by linarith) G hG)
    refine h1.trans (mul_le_mul_right ?_ _)
    calc ∫⁻ u in cube n (ρ / 2), G (g i u)
        ≤ ∫⁻ u in ⋃ j : Fin n → Fin N, cell N s j, G (g i u) := lintegral_mono_set hcover
      _ ≤ ∑ j : Fin n → Fin N, ∫⁻ u in cell N s j, G (g i u) :=
          (lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)
      _ ≤ ∑ j : Fin n → Fin N,
            ENNReal.ofReal (A ^ r) * ∫⁻ u in cell N s j, ‖fderiv ℝ (F i) u‖ₑ ^ r :=
          Finset.sum_le_sum fun j _ ↦ lintegral_box_le hs0 (hC1 i j) (hmean i j) hr1
            hA
      _ = ENNReal.ofReal (A ^ r) *
            ∫⁻ u in ⋃ j : Fin n → Fin N, cell N s j, ‖fderiv ℝ (F i) u‖ₑ ^ r := by
          rw [← Finset.mul_sum, lintegral_iUnion₀
            (fun j ↦ (show MeasurableSet (cell N s j) from
              (isClosed_box _ _).measurableSet).nullMeasurableSet)
            (aedisjoint_cell hs0.le), tsum_fintype]
      _ ≤ ENNReal.ofReal (A ^ r) * (C₂ * (ENNReal.ofReal (2 ^ r) * J)) :=
          mul_le_mul_right ((lintegral_mono_set (iUnion_subset hcell)).trans (hdF i)) _
  have hsub : (univ : Set M) ⊆ ⋃ i : ι, ball (a i) (ρ / 2) := fun x _ ↦ mem_iUnion.2 (ht x)
  rw [hI, ← setLIntegral_univ]
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ ↦ hchart i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A point of `M` near the centre of a chart has its coordinates in the cube of half size. -/
private lemma exists_mem_cube_half (hρ : 0 < ρ) (hg : IsGraphChart M a ρ P g) {x : Rn m}
    (hx : x ∈ M) (hd : dist x a ≤ ρ / 2) : ∃ u ∈ cube n (ρ / 2), g u = x := by
  obtain ⟨u, hu, hgu⟩ := hg.exists_eq x hx (hd.trans (by linarith))
  refine ⟨u, fun i ↦ ?_, hgu⟩
  have h1 : ‖u‖ ≤ ρ / 2 := by
    rw [← hg.proj u hu, hgu]
    refine (P.le_opNorm _).trans ?_
    rw [dist_eq_norm] at hd
    exact (mul_le_of_le_one_left (norm_nonneg _) hg.norm_le).trans hd
  have h2 := PiLp.norm_apply_le u i
  rw [Real.norm_eq_abs] at h2
  exact h2.trans h1

/-- The case `q = ∞` of Theorem 11: a polynomial of degree at most `k` that has mean zero in all
the cells vanishes on `M` if the cells are small. -/
private lemma polyFun_eq_zero_of_mean_zero_top (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (hρ : 0 < ρ) {ι : Type*} (a : ι → M) (P : ι → Rn m →L[ℝ] Rn n) (g : ι → Rn n → Rn m)
    (hg : ∀ i, IsGraphChart M (a i) ρ (P i) (g i)) (ht : ∀ x : M, ∃ i, x ∈ ball (a i) (ρ / 2))
    (p : MvPolynomial (Fin m) ℝ) {k : ℕ} (hdeg : (p.totalDegree : ℝ) ≤ k) {C₀ : ℝ≥0}
    (hB : eLpNorm (tangentialGradient M p) ⊤ (vol n M) ≤
      C₀ * p.totalDegree * eLpNorm (polyFun M p) ⊤ (vol n M))
    {N : ℕ} (hN : 0 < N) {s : ℝ} (hs0 : 0 < s) (hNs : (N : ℝ) * s = ρ / 2) {A : ℝ}
    (hA : 2 * √n * s ≤ A) (hθ : 2 * A * C₀ * k < 1)
    (hmean : ∀ i (j : Fin n → Fin N),
      ∫ u in cell N s j, MvPolynomial.eval (fun l ↦ g i u l) p = 0) :
    polyFun M p = 0 := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := isFiniteMeasure_vol hM hs
  have hfc : Continuous (polyFun M p) := (MvPolynomial.continuous_eval p).comp (by fun_prop)
  have hcell : ∀ j : Fin n → Fin N, cell N s j ⊆ cube n (ρ / 2) := fun j ↦
    hNs ▸ cell_subset_cube hs0.le j
  have hcover : cube n (ρ / 2) ⊆ ⋃ j : Fin n → Fin N, cell N s j :=
    hNs ▸ cube_subset_iUnion_cell hN hs0
  rcases isEmpty_or_nonempty M with hMe | hMe
  · exact Subsingleton.elim _ _
  obtain ⟨x₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hfc.abs.continuousOn
  set B := |polyFun M p x₀| with hBdef
  have hB0 : 0 ≤ B := abs_nonneg _
  have hfB : ∀ x, |polyFun M p x| ≤ B := fun x ↦ hmax (mem_univ x)
  have h4 := norm_tangentialGradient_le_of_top hM hs p hdeg hB0 hfB hB
  obtain ⟨i, hx₀⟩ := ht x₀
  obtain ⟨u, hu, hgu⟩ := exists_mem_cube_half hρ (hg i) x₀.property (mem_ball.1 hx₀).le
  obtain ⟨j, huj⟩ := mem_iUnion.1 (hcover hu)
  have hFu : ‖MvPolynomial.eval (fun l ↦ g i u l) p‖ ≤ 2 * (C₀ * k * B) * (2 * √n * s) :=
    norm_le_of_mean_zero hρ (hg i) p hs0 (hcell j) (by positivity) h4 (hmean i j) huj
  have hBθ : B ≤ 2 * A * C₀ * k * B := by
    have h5 : B = ‖MvPolynomial.eval (fun l ↦ g i u l) p‖ := by
      rw [hBdef, Real.norm_eq_abs]
      simp only [hgu, polyFun, LinearMap.coe_mk, AddHom.coe_mk]
    calc B ≤ 2 * (C₀ * k * B) * (2 * √n * s) := h5.le.trans hFu
      _ ≤ 2 * (C₀ * k * B) * A := by gcongr
      _ = 2 * A * C₀ * k * B := by ring
  have hB00 : B = 0 := by
    by_contra hne
    have := mul_lt_mul_of_pos_right hθ (lt_of_le_of_ne hB0 (Ne.symm hne))
    linarith
  funext x
  exact abs_nonpos_iff.1 ((hfB x).trans hB00.le)

/-- The case `q < ∞` of Theorem 11: a polynomial of degree at most `k` that has mean zero in all
the cells vanishes almost everywhere on `M` if the cells are small. -/
private lemma polyFun_ae_eq_zero_of_mean_zero (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (hρ : 0 < ρ) {ι : Type*} [Fintype ι] (a : ι → M) (P : ι → Rn m →L[ℝ] Rn n)
    (g : ι → Rn n → Rn m) (hg : ∀ i, IsGraphChart M (a i) ρ (P i) (g i))
    (ht : ∀ x : M, ∃ i, x ∈ ball (a i) (ρ / 2)) {C₁ C₂ : ℝ≥0}
    (hup : ∀ (b : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M b ρ P g → ∀ r ≤ ρ, ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ y in {y : M | dist (y : Rn m) b ≤ r}, F y ∂vol n M ≤ C₁ * ∫⁻ u in cube n r, F (g u))
    (hlow : ∀ (b : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M b ρ P g → ∀ S ⊆ cube n ρ, MeasurableSet S → ∀ F : Rn m → ℝ≥0∞,
        Measurable F → ∫⁻ u in S, F (g u) ≤
          C₂ * ∫⁻ y in {y : M | (y : Rn m) ∈ g '' S}, F y ∂vol n M)
    (p : MvPolynomial (Fin m) ℝ) {k : ℕ} (hdeg : (p.totalDegree : ℝ) ≤ k) {C₀ : ℝ≥0}
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤)
    (hB : eLpNorm (tangentialGradient M p) q (vol n M) ≤
      C₀ * p.totalDegree * eLpNorm (polyFun M p) q (vol n M))
    {N : ℕ} (hN : 0 < N) {s : ℝ} (hs0 : 0 < s) (hNs : (N : ℝ) * s = ρ / 2) {A D : ℝ}
    (hA : 2 * volume.real (ball (0 : Rn n) 1) * √n ^ (n + 1) * s ≤ A) (hD1 : 1 ≤ D)
    (hD : (Fintype.card ι * C₁ * C₂ : ℝ) ≤ D) (hθ : D * (2 * A * C₀ * k) < 1)
    (hmean : ∀ i (j : Fin n → Fin N),
      ∫ u in cell N s j, MvPolynomial.eval (fun l ↦ g i u l) p = 0) :
    polyFun M p =ᵐ[vol n M] 0 := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := isFiniteMeasure_vol hM hs
  have hfc : Continuous (polyFun M p) := (MvPolynomial.continuous_eval p).comp (by fun_prop)
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  set θ : ℝ := D * (2 * A * C₀ * k)
  have hθ0 : 0 ≤ θ := by positivity
  set r := q.toReal with hrdef
  have hr1 : 1 ≤ r := by
    have := ENNReal.toReal_mono hqt hq
    simpa using this
  have hr0 : 0 < r := by linarith
  set I := ∫⁻ x, ‖polyFun M p x‖ₑ ^ r ∂vol n M with hI
  set J := ∫⁻ x, ‖tangentialGradient M p x‖ₑ ^ r ∂vol n M with hJ
  obtain ⟨hIfin, hJI⟩ := gradient_lintegral_le hM hs p hdeg hq hqt hB
  rw [← hrdef, ← hI] at hIfin hJI
  rw [← hJ] at hJI
  have hsum : I ≤ Fintype.card ι *
      (C₁ * (ENNReal.ofReal (A ^ r) * (C₂ * (ENNReal.ofReal (2 ^ r) * J)))) :=
    lintegral_le_of_mean_zero hρ a P g hg ht hup hlow p hN hs0 hNs hA hr1 hmean
  have hIθ : I ≤ ENNReal.ofReal θ * I := by
    have hconst : (Fintype.card ι * C₁ * C₂ : ℝ) * (A ^ r * 2 ^ r * (C₀ * k) ^ r) ≤ θ := by
      have h1 : (Fintype.card ι * C₁ * C₂ : ℝ) ≤ D ^ r :=
        hD.trans (Real.self_le_rpow_of_one_le hD1 hr1)
      have h2 : A ^ r * 2 ^ r * (C₀ * k) ^ r = (2 * A * C₀ * k) ^ r := by
        rw [← Real.mul_rpow hA0 zero_le_two, ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring
      rw [h2]
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_self_of_le_one hθ0 hθ.le hr1
    refine hsum.trans ?_
    have h3 : (Fintype.card ι : ℝ≥0∞) *
          (C₁ * (ENNReal.ofReal (A ^ r) * (C₂ * (ENNReal.ofReal (2 ^ r) *
            (ENNReal.ofReal ((C₀ * k) ^ r) * I))))) =
        ENNReal.ofReal ((Fintype.card ι * C₁ * C₂ : ℝ) *
          (A ^ r * 2 ^ r * (C₀ * k) ^ r)) * I := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
      ring
    calc _ ≤ (Fintype.card ι : ℝ≥0∞) *
          (C₁ * (ENNReal.ofReal (A ^ r) * (C₂ * (ENNReal.ofReal (2 ^ r) *
            (ENNReal.ofReal ((C₀ * k) ^ r) * I))))) := by gcongr
      _ = _ := h3
      _ ≤ ENNReal.ofReal θ * I := mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst) _
  have hI0 : I = 0 := by
    by_contra hne
    have h1 : ENNReal.ofReal θ < 1 := ENNReal.ofReal_lt_one.2 hθ
    have h2 := ENNReal.mul_lt_mul_left hne hIfin h1
    rw [one_mul] at h2
    exact lt_irrefl _ (hIθ.trans_lt h2)
  rw [hI, lintegral_eq_zero_iff (hfc.measurable.eNorm.pow_const r)] at hI0
  filter_upwards [hI0] with x hx
  simpa [hr0, not_lt_of_gt hr0] using hx

/-- If a polynomial of degree at most `k` with mean zero in all the cells of all the charts
vanishes on `M`, then `dimPoly M k` is at most the number of cells. -/
private lemma dimPoly_le_card_mul_pow (hρ : 0 < ρ) {ι : Type*} [Fintype ι] (a : ι → M)
    (P : ι → Rn m →L[ℝ] Rn n) (g : ι → Rn n → Rn m)
    (hg : ∀ i, IsGraphChart M (a i) ρ (P i) (g i)) {N : ℕ} {s : ℝ} (hs0 : 0 < s)
    (hNs : (N : ℝ) * s = ρ / 2) (k : ℕ)
    (hzero : ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin m) ℝ k,
      (∀ i (j : Fin n → Fin N),
        ∫ u in cell N s j, MvPolynomial.eval (fun l ↦ g i u l) p = 0) → polyFun M p = 0) :
    dimPoly M k ≤ Fintype.card ι * N ^ n := by
  -- the functions in the charts
  set F : MvPolynomial (Fin m) ℝ → ι → Rn n → ℝ :=
    fun p a u ↦ MvPolynomial.eval (fun i ↦ g a u i) p
  have hcube : cube n (ρ / 2) ⊆ cube n ρ := fun u hu i ↦ (hu i).trans (by linarith)
  have hcell : ∀ j : Fin n → Fin N, cell N s j ⊆ cube n (ρ / 2) := fun j ↦
    hNs ▸ cell_subset_cube hs0.le j
  have hsmooth : ∀ p a, ∃ V : Set (Rn n), IsOpen V ∧ cube n ρ ⊆ V ∧ ContDiffOn ℝ ∞ (F p a) V := by
    intro p a
    obtain ⟨V, hV, hsub, hgV⟩ := (hg a).contDiffOn
    exact ⟨V, hV, hsub, (contDiff_eval p).comp_contDiffOn hgV⟩
  have hFcont : ∀ p a, ∀ j : Fin n → Fin N, ContinuousOn (F p a) (cell N s j) := by
    intro p a j
    obtain ⟨V, -, hsub, hFV⟩ := hsmooth p a
    exact hFV.continuousOn.mono (((hcell j).trans hcube).trans hsub)
  have hext : ∀ p a, ∀ j : Fin n → Fin N,
      EqOn (fun u ↦ Function.extend Subtype.val (polyFun M p) 0 (g a u)) (F p a) (cell N s j) := by
    intro p a j u hu
    have hm := (hg a).mem u (hcube (hcell j hu))
    exact Subtype.val_injective.extend_apply (polyFun M p) 0 ⟨_, hm⟩
  have hint : ∀ f ∈ polySpace M k, ∀ a : ι, ∀ j : Fin n → Fin N,
      IntegrableOn (fun u ↦ Function.extend Subtype.val f 0 (g a u)) (cell N s j) := by
    intro f hf a j
    obtain ⟨p, -, rfl⟩ := Submodule.mem_map.1 hf
    exact ((hFcont p a j).integrableOn_compact (isCompact_box _ hs0.le)).congr_fun
      (hext p a j).symm (isClosed_box _ _).measurableSet
  -- the averages on the cells
  let Φ : polySpace M k →ₗ[ℝ] (ι × (Fin n → Fin N) → ℝ) :=
    { toFun := fun f b ↦ ∫ u in cell N s b.2, Function.extend Subtype.val f.val 0 (g b.1 u)
      map_add' := fun f f' ↦ by
        funext b
        rw [Pi.add_apply, ← integral_add (hint _ f.property _ _) (hint _ f'.property _ _)]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        have e := congrFun (Function.extend_add Subtype.val f.val f'.val (0 : Rn m → ℝ) 0) (g b.1 u)
        rw [add_zero] at e
        exact e
      map_smul' := fun c f ↦ by
        funext b
        rw [RingHom.id_apply, Pi.smul_apply, ← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        have e := congrFun (Function.extend_smul c Subtype.val f.val (0 : Rn m → ℝ)) (g b.1 u)
        rw [smul_zero] at e
        exact e }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ h0
    obtain ⟨p, hp, hpf⟩ := Submodule.mem_map.1 hf
    subst hpf
    refine Subtype.ext (hzero p hp fun a j ↦ ?_)
    have : ∫ u in cell N s j, Function.extend Subtype.val (polyFun M p) 0 (g a u) = 0 :=
      congrFun h0 (a, j)
    exact (setIntegral_congr_fun (μ := volume) (s := cell N s j)
      (isClosed_box _ _).measurableSet (hext p a j)).symm.trans this
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at hdim

/-- **Theorem 11**: a compact submanifold with a Bernstein inequality in some `L^q`, `1 ≤ q ≤ ∞`,
is algebraic. -/
theorem theorem11 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (h : BernsteinInequality n M q) : HasAlgebraicDimLE n M := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := isFiniteMeasure_vol hM hs
  obtain ⟨C₀, hbern⟩ := h
  obtain ⟨ρ, hρ, -, hch⟩ := exists_graphChart hM hs
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x : M ↦ ball x (ρ / 2))
    fun x _ ↦ ball_mem_nhds x (half_pos hρ)
  choose P g hg using fun a : t ↦ hch ((a : M) : Rn m) (a : M).property
  obtain ⟨C₁, hup⟩ := exists_lintegral_le_chart m n
  obtain ⟨C₂, hlow⟩ := exists_lintegral_chart_le m n
  set Cm : ℝ := max (2 * volume.real (ball (0 : Rn n) 1) * √n ^ (n + 1)) (2 * √n)
  have : 0 ≤ Cm := le_max_of_le_right (by positivity)
  set D : ℝ := max 1 (Fintype.card t * C₁ * C₂)
  have hD1 : 1 ≤ D := le_max_left _ _
  set X : ℝ := 2 * D * C₀ * Cm * ρ
  have : 0 ≤ X := by positivity
  rw [hasAlgebraicDimLE_iff]
  refine ⟨Fintype.card t * (X + 1) ^ n, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set N : ℕ := ⌊X * k⌋₊ + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos _
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set s : ℝ := ρ / (2 * N) with hsdef
  have hs0 : 0 < s := by positivity
  have hNs : (N : ℝ) * s = ρ / 2 := by rw [hsdef]; field_simp
  set A : ℝ := Cm * s
  set θ : ℝ := D * (2 * A * C₀ * k)
  have hθ : θ < 1 := by
    have h1 : X * k < N := by
      rw [hNdef, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    have h2 : θ = X * k / (2 * N) := by
      simp only [θ, A, X, hsdef]; ring
    rw [h2, div_lt_one (by positivity)]
    linarith
  have hdim : dimPoly M k ≤ Fintype.card t * N ^ n := by
    refine dimPoly_le_card_mul_pow hρ (fun a : t ↦ (a : M)) P g hg hs0 hNs k fun p hp hmean ↦ ?_
    have hf : polyFun M p ∈ polySpace M k := Submodule.mem_map_of_mem hp
    rw [MvPolynomial.mem_restrictTotalDegree] at hp
    have hB := hbern p
    have hdeg : (p.totalDegree : ℝ) ≤ k := by exact_mod_cast hp
    have hcov : ∀ x : M, ∃ i : t, x ∈ ball (i : M) (ρ / 2) := fun x ↦ by
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (ht.2 (mem_univ x))
      exact ⟨⟨a, ha⟩, hxa⟩
    by_cases hqt : q = ⊤
    · subst hqt
      refine polyFun_eq_zero_of_mean_zero_top hM hs hρ (fun a : t ↦ (a : M)) P g hg hcov p hdeg hB
        hN hs0 hNs (mul_le_mul_of_nonneg_right (show 2 * √n ≤ Cm from le_max_right _ _)
          hs0.le) ?_ hmean
      exact (le_mul_of_one_le_left (by positivity) hD1).trans_lt hθ
    · exact (isL2Space_vol hM hs k).eq_zero _ hf (polyFun_ae_eq_zero_of_mean_zero hM hs hρ
        (fun a : t ↦ (a : M)) P g hg hcov (hup M) (hlow M) p hdeg hq hqt hB hN hs0 hNs
        (mul_le_mul_of_nonneg_right
          (show 2 * volume.real (ball (0 : Rn n) 1) * √n ^ (n + 1) ≤ Cm from le_max_left _ _)
          hs0.le) hD1 (le_max_right _ _) hθ hmean)
  have hNk : (N : ℝ) ≤ (X + 1) * k := by
    rw [hNdef, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add (Nat.floor_le (by positivity)) hk1
  calc (dimPoly M k : ℝ) ≤ (Fintype.card t * N ^ n : ℕ) := by exact_mod_cast hdim
    _ ≤ Fintype.card t * ((X + 1) * k) ^ n := by
        rw [Nat.cast_mul, Nat.cast_pow]; gcongr
    _ = Fintype.card t * (X + 1) ^ n * (k : ℝ) ^ n := by rw [mul_pow, mul_assoc]

end RealSampling
