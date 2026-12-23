/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Extremal.SiciakDbar

/-!
# Siciak's theorem

If every polynomial satisfies a Bernstein–Walsh inequality at the point `z` with respect to the
compact set `M`, then the functions of the Lelong class that are nonpositive on `M` are bounded at
`z` (`IsLelong.le_of_bernsteinWalsh`). The function of the Lelong class is smoothed, the
`∂̄`-problem of `exists_entire_of_weight` gives entire functions that are large at `z`, and their
truncated Taylor series are polynomials to which the inequality is applied. This is the step of the
proof of (2.3) of M. Berman and J. Ortega-Cerdà (MR3805019) that goes through Siciak's description
of the extremal function. See `blueprint/M13_Extremal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ} {M : Set (Rn m)}

private theorem continuous_toCn : Continuous (toCn : Rn m → Cn m) := by
  unfold toCn
  fun_prop

open Hormander in
/-- The choice of the smoothing of `u` and of the radii near `M` and near `z`. -/
private theorem exists_siciak_smoothing (hM : IsCompact M) (hMne : M.Nonempty) {u : Cn m → ℝ}
    (hu : IsLelong u) (h0 : ∀ x ∈ M, u (toCn x) ≤ 0) {z : Cn m} (hzM : z ∉ toCn '' M) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (w : Cn m → ℝ) (t s Cu : ℝ), ContDiff ℝ ∞ w ∧ (∀ y v, 0 ≤ levi w y v) ∧
      0 < t ∧ t ≤ infDist z (toCn '' M) / 2 ∧ t ≤ 1 ∧
      0 < s ∧ s ≤ infDist z (toCn '' M) / 4 ∧ s ≤ 1 ∧
      (∀ x ∈ toCn '' M, ∀ y ∈ ball x t, w y ≤ δ) ∧
      (∀ y ∈ closedBall z (2 * s), u z - δ ≤ w y) ∧
      ∀ y : Cn m, w y ≤ Real.log (1 + (‖y‖ + 1) ^ 2) + Cu := by
  set L : Set (Cn m) := toCn '' M
  have hLc : IsCompact L := hM.image continuous_toCn
  have hd : 0 < infDist z L := (hLc.isClosed.notMem_iff_infDist_pos (hMne.image _)).1 hzM
  set d := infDist z L
  -- the smoothing
  have hLδ : L ⊆ u ⁻¹' Iio δ := by
    rintro _ ⟨x, hx, rfl⟩
    exact (h0 x hx).trans_lt hδ
  obtain ⟨r, hr, hrδ⟩ := hLc.exists_thickening_subset_open
    (hu.upperSemicontinuous.isOpen_preimage δ) hLδ
  set τ : ℝ := min (r / 4) 1
  have hτ : 0 < τ := lt_min (by positivity) one_pos
  set t : ℝ := min (r / 4) (min (d / 2) 1)
  have ht : 0 < t := lt_min (by positivity) (lt_min (half_pos hd) one_pos)
  have htd : t ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨w, hw, hlevi, huw, hwB⟩ := hu.exists_smoothing hτ
  -- `w ≤ δ` near `M`
  have hwM : ∀ x ∈ L, ∀ y ∈ ball x t, w y ≤ δ := by
    intro x hx y hy
    refine hwB y δ fun y' hy' ↦ le_of_lt (hrδ ?_ : y' ∈ u ⁻¹' Iio δ)
    refine mem_thickening_iff.2 ⟨x, hx, ?_⟩
    have h1 := dist_triangle y' y x
    rw [mem_closedBall] at hy'
    rw [mem_ball] at hy
    have h2 : τ ≤ r / 4 := min_le_left _ _
    have h3 : t ≤ r / 4 := min_le_left _ _
    linarith
  -- `w ≥ u z - δ` near `z`
  obtain ⟨s, hs, hsd, hs1, hsw⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ d / 4 ∧ s ≤ 1 ∧
      ∀ y ∈ closedBall z (2 * s), u z - δ ≤ w y := by
    have h1 : ∀ᶠ y in 𝓝 z, u z - δ < w y := by
      refine hw.continuous.continuousAt.eventually_const_lt ?_
      linarith [huw z]
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (ρ / 3) (min (d / 4) 1), lt_min (by positivity) (lt_min (by positivity) one_pos),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun y hy ↦ (hρs ?_).le⟩
    rw [mem_closedBall] at hy
    have := min_le_left (ρ / 3) (min (d / 4) 1)
    linarith
  -- growth of `w`
  obtain ⟨Cu, hCu⟩ := hu.growth
  have hwg : ∀ y : Cn m, w y ≤ Real.log (1 + (‖y‖ + 1) ^ 2) + Cu := by
    intro y
    refine hwB y _ fun y' hy' ↦ (hCu y').trans (add_le_add (Real.log_le_log (by positivity) ?_)
      le_rfl)
    rw [mem_closedBall, dist_eq_norm] at hy'
    have h1 := norm_le_norm_add_norm_sub' y' y
    have h2 : τ ≤ 1 := min_le_right _ _
    have h3 := pow_le_pow_left₀ (norm_nonneg y') (show ‖y'‖ ≤ ‖y‖ + 1 by linarith) 2
    linarith
  exact ⟨w, t, s, Cu, hw, hlevi, ht, htd, ht1, hs, hsd, hs1, hwM, hsw, hwg⟩

/-- The choice of the large radius in the proof of Siciak's theorem. -/
private theorem exists_large_radius (R₀ A : ℝ) {C η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 2 * R₀ ≤ R ∧ R₀ + 4 ≤ R ∧ C * R₀ ^ (1 + η) * R ^ (-η) ≤ Real.exp A := by
  have h1 : Tendsto (fun R : ℝ ↦ C * R₀ ^ (1 + η) * R ^ (-η)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hη).const_mul (C * R₀ ^ (1 + η))
  exact ((eventually_ge_atTop (2 * R₀)).and ((eventually_ge_atTop (R₀ + 4)).and
    (h1.eventually_le_const (Real.exp_pos _)))).exists

/-- An entire function with the growth `C₃ (C₄ R)^k` on the sphere of radius `R` is exponentially
close, on a fixed ball, to a polynomial of degree about `(1 + η) k`. -/
private theorem exists_mvPolynomial_near {f : Cn m → ℂ} (hf : Differentiable ℂ f)
    {R R₀ C₃ C₄ η A : ℝ} (hR₀ : 0 < R₀) (hR : 2 * R₀ ≤ R) (hC₃ : 0 ≤ C₃) (hC₄ : 0 < C₄)
    (hRη : C₄ * R₀ ^ (1 + η) * R ^ (-η) ≤ Real.exp (-A)) {k : ℕ}
    (hfR : ∀ x : Cn m, ‖x‖ = R → ‖f x‖ ≤ C₃ * (C₄ * R) ^ k) :
    ∃ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ ⌈(1 + η) * k⌉₊ ∧ ∀ y : Cn m, ‖y‖ ≤ R₀ →
      ‖f y - MvPolynomial.eval (fun i ↦ y i) p‖ ≤ 2 * C₃ * Real.exp (-(k * A)) := by
  have hR0 : 0 < R := by linarith
  set N := ⌈(1 + η) * k⌉₊
  have hN1 : (1 + η) * k ≤ N := Nat.le_ceil _
  obtain ⟨p, hpN, hp⟩ := exists_mvPolynomial_approx hf hR0 (S := C₃ * (C₄ * R) ^ k)
    (by positivity) hfR N
  set q : ℝ := R₀ / R with hq
  have hq0 : 0 < q := div_pos hR₀ hR0
  have hq2 : q ≤ 1 / 2 := by
    rw [hq, div_le_iff₀ hR0]
    linarith
  refine ⟨p, hpN, fun y hy ↦ (hp y q (by rwa [hq, div_mul_cancel₀ _ hR0.ne']) hq0 hq2).trans ?_⟩
  have h1 : q ^ (N + 1) ≤ (q ^ (1 + η)) ^ k := by
    rw [← Real.rpow_natCast (q ^ (1 + η)), ← Real.rpow_mul hq0.le, ← Real.rpow_natCast q]
    refine Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith) ?_
    push_cast
    linarith
  have h2 : q ^ (1 + η) * (C₄ * R) = C₄ * R₀ ^ (1 + η) * R ^ (-η) := by
    rw [hq, Real.div_rpow hR₀.le hR0.le, Real.rpow_add hR0, Real.rpow_one, Real.rpow_neg hR0.le]
    have := (Real.rpow_pos_of_pos hR0 η).ne'
    field_simp
  have h3 : (q ^ (1 + η) * (C₄ * R)) ^ k ≤ Real.exp (-(k * A)) := by
    rw [h2, ← mul_neg, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) hRη k
  calc 2 * q ^ (N + 1) * (C₃ * (C₄ * R) ^ k)
      ≤ 2 * (q ^ (1 + η)) ^ k * (C₃ * (C₄ * R) ^ k) := by gcongr
    _ = 2 * C₃ * (q ^ (1 + η) * (C₄ * R)) ^ k := by rw [mul_pow (q ^ (1 + η))]; ring
    _ ≤ 2 * C₃ * Real.exp (-(k * A)) := by gcongr

/-- The bound on the sphere of radius `R` of the entire function of the `∂̄`-problem, for a weight
of logarithmic growth. -/
private theorem norm_le_on_sphere {f : Cn m → ℂ} {w : Cn m → ℝ} {z : Cn m} {t s C ε a Cu R : ℝ}
    {k : ℕ} {x : Cn m} (hC : 0 ≤ C)
    (hfb : ∀ U Y : ℝ, (∀ y ∈ ball x t, 2 * s < dist y z) → (∀ y ∈ ball x t, w y ≤ U) →
      (∀ y ∈ ball x t, ‖y‖ ≤ Y) →
      ‖f x‖ ^ 2 ≤ C * ((Y + ‖z‖) ^ 2 + 1) ^ m * Real.exp (ε * Y ^ 2) * Real.exp (k * (U - a)))
    (hwg : ∀ y : Cn m, w y ≤ Real.log (1 + (‖y‖ + 1) ^ 2) + Cu) (ht1 : t ≤ 1)
    (hs1 : s ≤ 1) (hR : ‖z‖ + 4 ≤ R) (hx : ‖x‖ = R) :
    ‖f x‖ ≤ √(C * ((R + 1 + ‖z‖) ^ 2 + 1) ^ m * Real.exp (ε * (R + 1) ^ 2)) *
      (√(5 * Real.exp Cu * Real.exp (-a)) * R) ^ k := by
  have hR4 : 4 ≤ R := le_trans (le_add_of_nonneg_left (norm_nonneg z)) hR
  have hy1 : ∀ y' ∈ ball x t, ‖y'‖ ≤ R + 1 ∧ R - 1 ≤ ‖y'‖ := by
    intro y' hy'
    rw [mem_ball, dist_eq_norm] at hy'
    have h2 := norm_le_norm_add_norm_sub' y' x
    have h3 := norm_le_norm_add_norm_sub y' x
    constructor <;> linarith
  set U : ℝ := Real.log (5 * R ^ 2) + Cu with hU
  have h1 := hfb U (R + 1) (fun y' hy' ↦ ?_) (fun y' hy' ↦ ?_) (fun y' hy' ↦ (hy1 y' hy').1)
  · set C₄ : ℝ := √(5 * Real.exp Cu * Real.exp (-a)) with hC₄
    have h2 : Real.exp (k * (U - a)) = ((C₄ * R) ^ k) ^ 2 := by
      have h3 : (C₄ * R) ^ 2 = Real.exp (U - a) := by
        rw [mul_pow, hC₄, Real.sq_sqrt (by positivity), hU, sub_eq_add_neg _ a,
          Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
        ring
      rw [← pow_mul, mul_comm k 2, pow_mul, h3, ← Real.exp_natCast_mul]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ← h2]
    exact h1
  · have h2 := (hy1 y' hy').2
    have h3 := norm_le_norm_add_norm_sub' y' z
    rw [← dist_eq_norm] at h3
    linarith
  · refine (hwg y').trans (add_le_add (Real.log_le_log (by positivity) ?_) le_rfl)
    have h2 := (hy1 y' hy').1
    have h3 := pow_le_pow_left₀ (by positivity) (show ‖y'‖ + 1 ≤ 2 * R by linarith) 2
    have h4 : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ (by linarith)
    linarith

/-- The inequality of Siciak's theorem up to `η` and `δ`. -/
private theorem IsLelong.le_add_of_bernsteinWalsh {u : Cn m → ℝ} (hu : IsLelong u)
    (hM : IsCompact M) (hMne : M.Nonempty) (hm : 1 ≤ m) {D : ℝ} (hD : 1 ≤ D) {z : Cn m}
    (hzM : z ∉ toCn '' M)
    (hz : ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → ∀ B : ℝ,
      (∀ x ∈ M, ‖MvPolynomial.eval (fun i ↦ (x i : ℂ)) p‖ ≤ B) →
        ‖MvPolynomial.eval (fun i ↦ z i) p‖ ≤ D ^ k * B)
    (h0 : ∀ x ∈ M, u (toCn x) ≤ 0) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    u z ≤ 2 * (1 + η) * Real.log D + 2 * δ := by
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  obtain ⟨x₀, hx₀⟩ := hMne
  set L : Set (Cn m) := toCn '' M
  obtain ⟨w, t, s, Cu, hw, hlevi, ht, htd, ht1, hs, hsd, hs1, hwM, hsw, hwg⟩ :=
    exists_siciak_smoothing hM ⟨x₀, hx₀⟩ hu h0 hzM hδ
  have hLc : IsCompact L := hM.image continuous_toCn
  have hLne : L.Nonempty := ⟨_, x₀, hx₀, rfl⟩
  have hd : 0 < infDist z L := (hLc.isClosed.notMem_iff_infDist_pos hLne).1 hzM
  set d := infDist z L
  obtain ⟨R₁, hR₁⟩ := hLc.isBounded.exists_norm_le
  set R₀ : ℝ := max 1 (max ‖z‖ R₁)
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  have hzR₀ : ‖z‖ ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hLR₀ : ∀ y ∈ L, ‖y‖ ≤ R₀ := fun y hy ↦
    (hR₁ y hy).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- the choice of the radius `R`
  set C₄ : ℝ := √(5 * Real.exp Cu * Real.exp (-(u z - δ)))
  have hC₄ : 0 < C₄ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨R, hR2, hR4, hRη⟩ := exists_large_radius R₀ (-(|u z| + 1)) (C := C₄) hη
  have hR0 : 0 < R := by linarith
  set ε : ℝ := (R ^ 2)⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC, hent⟩ := exists_entire_of_weight hm hw hlevi z hs hε hsw ht
  -- the constants on `M` and on the sphere of radius `R`
  set C₂ : ℝ := C * ((R₀ + 1 + ‖z‖) ^ 2 + 1) ^ m * Real.exp (ε * (R₀ + 1) ^ 2)
  set C₃ : ℝ := √(C * ((R + 1 + ‖z‖) ^ 2 + 1) ^ m * Real.exp (ε * (R + 1) ^ 2))
  have : 0 ≤ C₃ := Real.sqrt_nonneg _
  set C₅ : ℝ := √C₂ + 2 * C₃ + 1 with hC₅def
  have hC₅ : 0 < C₅ := by positivity
  -- the inequality for large `k`
  have key : ∀ᶠ k : ℕ in atTop,
      k * (u z / 2 - δ - (1 + η) * Real.log D) ≤ Real.log D + Real.log C₅ + Real.log 4 := by
    have hsmall : ∀ᶠ k : ℕ in atTop, 2 * C₃ * Real.exp (-(k * (|u z| + 1))) ≤ 1 / 4 := by
      have h1 : Tendsto (fun k : ℕ ↦ 2 * C₃ * Real.exp (-(k * (|u z| + 1)))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (|u z| + 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (2 * C₃)
      exact h1.eventually_le_const (by norm_num)
    filter_upwards [hsmall, eventually_ge_atTop 1] with k hk hk1
    obtain ⟨f, hf, hfz, hfb⟩ := hent k
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    set e₀ : ℝ := Real.exp (k * (δ - u z / 2))
    have he₀ : e₀ ^ 2 = Real.exp (k * (δ - (u z - δ))) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    -- on `M`
    have hfM : ∀ y ∈ L, ‖f y‖ ≤ √C₂ * e₀ := by
      intro y hy
      have h1 := hfb y δ (R₀ + 1) (fun y' hy' ↦ ?_) (hwM y hy) (fun y' hy' ↦ ?_)
      · have h2 : ‖f y‖ ^ 2 ≤ (√C₂ * e₀) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), he₀]
          exact h1
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2
      · rw [mem_ball] at hy'
        have h2 : d ≤ dist z y := infDist_le_dist_of_mem hy
        have h3 := dist_triangle z y' y
        rw [dist_comm z y'] at h3
        linarith
      · rw [mem_ball, dist_eq_norm] at hy'
        have h2 := norm_le_norm_add_norm_sub' y' y
        have h3 := hLR₀ y hy
        linarith
    -- on the sphere
    have hfR : ∀ x : Cn m, ‖x‖ = R → ‖f x‖ ≤ C₃ * (C₄ * R) ^ k :=
      fun x hx ↦ norm_le_on_sphere hC (hfb x) hwg ht1 hs1 (by linarith) hx
    -- truncation
    set N := ⌈(1 + η) * k⌉₊ with hNdef
    have hN2 : (N : ℝ) < (1 + η) * k + 1 := Nat.ceil_lt_add_one (by positivity)
    have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
    obtain ⟨p, hpN, htail⟩ := exists_mvPolynomial_near hf (by linarith) hR2 (by positivity) hC₄
      hRη hfR
    rw [← hNdef] at hpN
    -- the Bernstein–Walsh inequality
    have hpM : ∀ x ∈ M, ‖MvPolynomial.eval (fun i ↦ (x i : ℂ)) p‖ ≤ C₅ * e₀ := by
      intro x hx
      have hy : toCn x ∈ L := ⟨x, hx, rfl⟩
      have h1 := htail (toCn x) (hLR₀ _ hy)
      have h2 := hfM _ hy
      have h3 := norm_le_norm_add_norm_sub (f (toCn x))
        (MvPolynomial.eval (fun i ↦ toCn x i) p)
      have h4 : Real.exp (-(k * (|u z| + 1))) ≤ e₀ := by
        refine Real.exp_le_exp.2 ?_
        have h5 : -(|u z| + 1) ≤ δ - u z / 2 := by
          linarith [le_abs_self (u z), abs_nonneg (u z)]
        have := mul_le_mul_of_nonneg_left h5 hk0.le
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * C₃ by positivity)
      have h6 : 0 ≤ e₀ := Real.exp_nonneg _
      change ‖MvPolynomial.eval (fun i ↦ toCn x i) p‖ ≤ _
      rw [hC₅def]
      linarith
    have hBW := hz N hNpos p hpN _ hpM
    have hpz : 1 / 4 ≤ ‖MvPolynomial.eval (fun i ↦ z i) p‖ := by
      have h1 := htail z hzR₀
      have h2 := norm_le_norm_add_norm_sub' (f z) (MvPolynomial.eval (fun i ↦ z i) p)
      linarith
    have h1 := Real.log_le_log (by norm_num) (hpz.trans hBW)
    have he₀0 : 0 < e₀ := Real.exp_pos _
    have hD0 : 0 < D := by linarith
    rw [Real.log_mul (pow_pos hD0 _).ne' (mul_pos hC₅ he₀0).ne', Real.log_mul hC₅.ne' he₀0.ne',
      Real.log_pow, Real.log_exp, one_div, Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_right hN2.le hlogD
    linarith
  -- conclusion
  by_contra! hcon
  have hpos : 0 < u z / 2 - δ - (1 + η) * Real.log D := by linarith
  have h1 := (tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_gt_atTop
    (Real.log D + Real.log C₅ + Real.log 4)
  obtain ⟨k, hk1, hk2⟩ := (key.and h1).exists
  linarith

/-- **Siciak**: if every polynomial satisfies a Bernstein–Walsh inequality at the point `z` with
respect to the compact set `M`, then the functions of the Lelong class that are nonpositive on `M`
are bounded at `z`. -/
theorem IsLelong.le_of_bernsteinWalsh (hM : IsCompact M) {D : ℝ} (hD : 1 ≤ D) {z : Cn m}
    (hz : ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → ∀ B : ℝ,
      (∀ x ∈ M, ‖MvPolynomial.eval (fun i ↦ (x i : ℂ)) p‖ ≤ B) →
        ‖MvPolynomial.eval (fun i ↦ z i) p‖ ≤ D ^ k * B)
    {u : Cn m → ℝ} (hu : IsLelong u) (h0 : ∀ x ∈ M, u (toCn x) ≤ 0) : u z ≤ 2 * Real.log D := by
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  -- the trivial cases
  rcases M.eq_empty_or_nonempty with hM0 | ⟨x₀, hx₀⟩
  · have h := hz 1 le_rfl 1 (by simp) 0 (by simp [hM0])
    simp at h
    linarith
  by_cases hzM : z ∈ toCn '' M
  · obtain ⟨x, hx, rfl⟩ := hzM
    exact (h0 x hx).trans (by linarith)
  have hm : 1 ≤ m := by
    by_contra! h
    obtain rfl : m = 0 := by omega
    exact hzM ⟨x₀, hx₀, Subsingleton.elim _ _⟩
  -- it suffices to prove the inequality up to `η` and `δ`
  suffices H : ∀ δ > (0 : ℝ), ∀ η : ℝ, 0 < η → u z ≤ 2 * (1 + η) * Real.log D + 2 * δ by
    refine le_of_forall_pos_le_add fun e he ↦ ?_
    have hη : 0 < min (1 / 2) (e / (4 * (Real.log D + 1))) :=
      lt_min (by norm_num) (div_pos he (by positivity))
    have h := H (e / 4) (by positivity) _ hη
    have h1 : min (1 / 2) (e / (4 * (Real.log D + 1))) * (4 * (Real.log D + 1)) ≤ e :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [hη.le]
  exact fun δ hδ η hη ↦ hu.le_add_of_bernsteinWalsh hM ⟨x₀, hx₀⟩ hm hD hzM hz h0 hδ hη

end RealSampling
