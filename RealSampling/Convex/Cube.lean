/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Convex.Interval
public import RealSampling.Convex.Substitution

/-!
# Comparison cubes

The two facts on cubes used for Theorem 4 of Berman and Ortega-Cerdà: the value of a polynomial at
the centre of a cube is bounded by its `L²` norm on the cube (`sq_eval_le_box`), and there are peak
polynomials near the centre of a face (`exists_peak_cube`). Both are obtained from the one-variable
estimates of `RealSampling.Convex.Interval`, one variable at a time. See `blueprint/M12_Convex.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {n : ℕ}

/-! ## Substitutions -/

/-- A polynomial of one variable after a substitution of degree at most one. -/
private lemma totalDegree_polynomial_aeval_le {σ : Type*} (q : Polynomial ℝ)
    (L : MvPolynomial σ ℝ) (hL : L.totalDegree ≤ 1) :
    (Polynomial.aeval L q).totalDegree ≤ q.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_pow _ _).trans ?_)
  exact (Nat.mul_le_mul_left _ hL).trans
    ((mul_one _).le.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

/-! ## The value at the centre -/

/-- The one-variable bound of `exists_sq_eval_le_interval`, on the interval of centre `c` and half
length `h`. -/
theorem sq_eval_le_of_interval {Ci : ℝ} {k : ℕ}
    (hCi : ∀ p : Polynomial ℝ, p.natDegree ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      √(1 - t ^ 2) * p.eval t ^ 2 ≤ Ci * k * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ k) (c : ℝ) {h : ℝ} (hh : 0 < h) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    √(1 - t ^ 2) * P.eval (c + h * t) ^ 2 ≤ Ci * k * h⁻¹ *
      ∫ s in (c - h)..(c + h), P.eval s ^ 2 := by
  set Q : Polynomial ℝ := P.comp (Polynomial.C c + Polynomial.C h * Polynomial.X) with hQ
  have hQd : Q.natDegree ≤ k := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have : (Polynomial.C c + Polynomial.C h * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    exact ((Nat.mul_le_mul_left _ this).trans (mul_one _).le).trans hP
  have hQe : ∀ s, Q.eval s = P.eval (c + h * s) := fun s ↦ by simp [hQ]
  have h1 := hCi Q hQd t ht
  simp only [hQe] at h1
  rw [intervalIntegral.integral_comp_add_mul (fun s ↦ P.eval s ^ 2) hh.ne', smul_eq_mul,
    show c + h * -1 = c - h by ring, mul_one, ← mul_assoc] at h1
  exact h1

/-- Fubini on a box of `ℝᵐ⁺¹`: integrate first in all the variables but the first one. -/
private lemma setIntegral_pi_Icc_succ {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Continuous f)
    (a b : Fin (m + 1) → ℝ) :
    ∫ z in Set.pi univ (fun i ↦ Icc (a i) (b i)), f z =
      ∫ t in Icc (a 0) (b 0),
        ∫ z' in Set.pi univ (fun i : Fin m ↦ Icc (a i.succ) (b i.succ)), f (Fin.cons t z') := by
  set B' : Set (Fin m → ℝ) := Set.pi univ (fun i ↦ Icc (a i.succ) (b i.succ))
  have hint : IntegrableOn (fun w : ℝ × (Fin m → ℝ) ↦ f (Fin.cons w.1 w.2))
      (Icc (a 0) (b 0) ×ˢ B') (volume.prod volume) :=
    (hf.comp (by fun_prop)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm ⁻¹'
      Set.pi univ (fun i ↦ Icc (a i) (b i)) = Icc (a 0) (b 0) ×ˢ B' := by
    ext w
    rw [mem_preimage, mem_univ_pi, Fin.forall_fin_succ, mem_prod, mem_univ_pi]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
  rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), hpre,
    ← setIntegral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']

/-- The one-variable bound in the first variable, at the centre of the interval. -/
private lemma sq_eval_cons_le {Ci : ℝ} {k : ℕ}
    (hCi : ∀ p : Polynomial ℝ, p.natDegree ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      √(1 - t ^ 2) * p.eval t ^ 2 ≤ Ci * k * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2)
    {h : ℝ} (hh : 0 < h) (m : ℕ) (p : MvPolynomial (Fin (m + 1)) ℝ) (hp : p.totalDegree ≤ k)
    (c₀ : ℝ) (c' : Fin m → ℝ) :
    MvPolynomial.eval (Fin.cons c₀ c' : Fin (m + 1) → ℝ) p ^ 2 ≤ Ci * k * h⁻¹ *
      ∫ t in Icc (c₀ - h) (c₀ + h), MvPolynomial.eval (Fin.cons t c' : Fin (m + 1) → ℝ) p ^ 2 := by
  set P : Polynomial ℝ := MvPolynomial.aeval
    (Fin.cons Polynomial.X (fun i ↦ Polynomial.C (c' i)) : Fin (m + 1) → Polynomial ℝ) p with hP
  have hPd : P.natDegree ≤ k := by
    refine (MvPolynomial.aeval_natDegree_le (n := 1) p hp _ fun i ↦ ?_).trans_eq (mul_one k)
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  have hPe : ∀ t, P.eval t = MvPolynomial.eval (Fin.cons t c' : Fin (m + 1) → ℝ) p := by
    intro t
    rw [hP, eval_polynomial_aeval]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  have h1 := sq_eval_le_of_interval hCi hPd c₀ hh (t := 0) (by simp)
  rw [mul_zero, add_zero, hPe] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.sqrt_one, one_mul, hPe] at h1
  rwa [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at h1

/-- The bound at the centre of a cube of half side `h`, from the one-variable bound in each
variable. -/
theorem sq_eval_le_box {Ci : ℝ} (hCi0 : 0 ≤ Ci) {k : ℕ}
    (hCi : ∀ p : Polynomial ℝ, p.natDegree ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      √(1 - t ^ 2) * p.eval t ^ 2 ≤ Ci * k * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2)
    {h : ℝ} (hh : 0 < h) (m : ℕ) (p : MvPolynomial (Fin m) ℝ) (hp : p.totalDegree ≤ k)
    (c : Fin m → ℝ) :
    MvPolynomial.eval c p ^ 2 ≤ (Ci * k * h⁻¹) ^ m *
      ∫ z in Set.pi univ (fun i ↦ Icc (c i - h) (c i + h)), MvPolynomial.eval z p ^ 2 := by
  induction m with
  | zero =>
    have h1 : Set.pi univ (fun i : Fin 0 ↦ Icc (c i - h) (c i + h)) = univ :=
      Set.eq_univ_of_forall fun _ i ↦ i.elim0
    rw [pow_zero, one_mul, h1, setIntegral_univ, volume_pi,
      Measure.pi_of_empty (fun _ : Fin 0 ↦ (volume : Measure ℝ)) c, integral_dirac]
  | succ m ih =>
    set c' : Fin m → ℝ := Fin.tail c
    have hc : c = Fin.cons (c 0) c' := (Fin.cons_self_tail c).symm
    set B' : Set (Fin m → ℝ) := Set.pi univ (fun i ↦ Icc (c' i - h) (c' i + h))
    have hfub : ∫ z in Set.pi univ (fun i ↦ Icc (c i - h) (c i + h)),
          MvPolynomial.eval z p ^ 2 =
        ∫ t in Icc (c 0 - h) (c 0 + h),
          ∫ z' in B', MvPolynomial.eval (Fin.cons t z' : Fin (m + 1) → ℝ) p ^ 2 :=
      setIntegral_pi_Icc_succ ((MvPolynomial.continuous_eval p).pow 2) _ _
    have hint : IntegrableOn (fun w : ℝ × (Fin m → ℝ) ↦
        MvPolynomial.eval (Fin.cons w.1 w.2 : Fin (m + 1) → ℝ) p ^ 2)
        (Icc (c 0 - h) (c 0 + h) ×ˢ B') (volume.prod volume) :=
      (((MvPolynomial.continuous_eval p).comp (by fun_prop)).pow 2).continuousOn
        |>.integrableOn_compact (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    -- the first variable
    have h1 : MvPolynomial.eval c p ^ 2 ≤ Ci * k * h⁻¹ *
        ∫ t in Icc (c 0 - h) (c 0 + h),
          MvPolynomial.eval (Fin.cons t c' : Fin (m + 1) → ℝ) p ^ 2 := by
      rw [hc]
      exact sq_eval_cons_le hCi hh m p hp (c 0) c'
    -- the other variables
    have h2 : ∀ t, MvPolynomial.eval (Fin.cons t c' : Fin (m + 1) → ℝ) p ^ 2 ≤
        (Ci * k * h⁻¹) ^ m *
          ∫ z' in B', MvPolynomial.eval (Fin.cons t z' : Fin (m + 1) → ℝ) p ^ 2 := by
      intro t
      set g : Fin (m + 1) → MvPolynomial (Fin m) ℝ :=
        Fin.cons (MvPolynomial.C t) MvPolynomial.X with hg
      have hgd : ∀ i, (g i).totalDegree ≤ 1 := by
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [hg]
        · simp [hg]
      have hge : ∀ y, MvPolynomial.eval y (MvPolynomial.aeval g p) =
          MvPolynomial.eval (Fin.cons t y : Fin (m + 1) → ℝ) p := by
        intro y
        rw [eval_mvPolynomial_aeval]
        congr 2
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [hg]
      have := ih (MvPolynomial.aeval g p)
        ((totalDegree_aeval_le hgd p).trans ((one_mul _).le.trans hp)) c'
      simpa only [hge] using this
    have hA : 0 ≤ Ci * k * h⁻¹ := by positivity
    have hint1 : IntegrableOn (fun t ↦ MvPolynomial.eval (Fin.cons t c' : Fin (m + 1) → ℝ) p ^ 2)
        (Icc (c 0 - h) (c 0 + h)) :=
      (((MvPolynomial.continuous_eval p).comp (by fun_prop)).pow 2)
        |>.continuousOn.integrableOn_compact
        isCompact_Icc
    have hint2 : IntegrableOn (fun t ↦
        ∫ z' in B', MvPolynomial.eval (Fin.cons t z' : Fin (m + 1) → ℝ) p ^ 2)
        (Icc (c 0 - h) (c 0 + h)) := by
      have := hint
      rw [IntegrableOn, ← Measure.prod_restrict] at this
      exact this.integral_prod_left
    have h3 := setIntegral_mono_on hint1 (hint2.const_mul _) measurableSet_Icc fun t _ ↦ h2 t
    rw [integral_const_mul, ← hfub] at h3
    refine h1.trans ?_
    rw [pow_succ']
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left h3 hA).trans_eq (by ring))

/-! ## Peak polynomials -/

/-- The product of the one-variable integrals in `exists_peak_cube`, in terms of `k`. -/
private lemma prod_peak_integrals_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm0 : 0 < k / n)
    {Cp R d A1 A0 : ℝ} (hCp0 : 0 < Cp) (hR : 0 < R) (hA00 : 0 ≤ A0)
    (h1 : A1 ≤ Cp * (√(1 - (1 - d / R) ^ 2) / (k / n : ℕ) + 1 / ((k / n : ℕ) : ℝ) ^ 2))
    (h0 : A0 ≤ Cp * (1 / (k / n : ℕ) + 1 / ((k / n : ℕ) : ℝ) ^ 2)) :
    A1 * A0 ^ (n - 1) ≤ Cp * (2 * Cp) ^ (n - 1) * (2 * n) ^ (n + 1) * (√(2 / R) + 1) *
      (√d / (k : ℝ) ^ n + 1 / (k : ℝ) ^ (n + 1)) := by
  set m := k / n with hm
  set T : ℝ := √d / (k : ℝ) ^ n + 1 / (k : ℝ) ^ (n + 1) with hT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hmk : (k : ℝ) ≤ 2 * n * m := by
    have h2 : k < n * (m + 1) := by
      rw [hm, mul_add, mul_one]
      have := Nat.div_add_mod k n
      have := Nat.mod_lt k hn
      omega
    have h3 : (k : ℝ) ≤ n * (m + 1) := by exact_mod_cast h2.le
    have h4 := mul_le_mul_of_nonneg_left hm1 hn0.le
    linarith
  set q : ℝ := 2 * n / k with hq
  have : 0 ≤ q := by positivity
  have hmq : 1 / (m : ℝ) ≤ q := by
    rw [hq, div_le_div_iff₀ (by positivity) hk0, one_mul]
    exact hmk
  have hmq2 : 1 / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hm1 two_ne_zero)
  have hA0b : A0 ≤ 2 * Cp * q := by
    refine h0.trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmq2) hCp0.le).trans ?_
    have := mul_le_mul_of_nonneg_left hmq hCp0.le
    linarith
  have hA1b : A1 ≤ Cp * (√(2 / R) * √d * q + q ^ 2) := by
    refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hCp0.le)
    · have h2 : √(1 - (1 - d / R) ^ 2) ≤ √(2 / R) * √d := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have : 2 / R * d = 2 * (d / R) := by ring
        rw [this]
        nlinarith [sq_nonneg (d / R)]
      rw [div_eq_mul_one_div]
      exact mul_le_mul h2 hmq (by positivity) (by positivity)
    · rw [← one_div_pow]
      exact pow_le_pow_left₀ (by positivity) hmq 2
  refine (mul_le_mul hA1b (pow_le_pow_left₀ hA00 hA0b _) (by positivity)
    (by positivity)).trans ?_
  have hqn : q ^ n = q * q ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have h2 : Cp * (√(2 / R) * √d * q + q ^ 2) * (2 * Cp * q) ^ (n - 1) =
      Cp * (2 * Cp) ^ (n - 1) * (√(2 / R) * √d * q ^ n + q ^ (n + 1)) := by
    rw [mul_pow, pow_succ q n, hqn]
    ring
  have h3 : √(2 / R) * √d * q ^ n + q ^ (n + 1) ≤ (2 * n) ^ (n + 1) * (√(2 / R) + 1) * T := by
    have h2n : (1 : ℝ) ≤ 2 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h4 : q ^ n ≤ (2 * n) ^ (n + 1) * (1 / (k : ℝ) ^ n) := by
      rw [hq, div_pow, mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ h2n (Nat.le_succ n)) (by positivity)
    have h5 : q ^ (n + 1) = (2 * n) ^ (n + 1) * (1 / (k : ℝ) ^ (n + 1)) := by
      rw [hq, div_pow, mul_one_div]
    set a := √(2 / R)
    have : 0 ≤ a := Real.sqrt_nonneg _
    set c := (2 * (n : ℝ)) ^ (n + 1)
    set u := 1 / (k : ℝ) ^ n with hu
    set w := 1 / (k : ℝ) ^ (n + 1) with hw
    have hT' : T = √d * u + w := by rw [hT, hu, hw, mul_one_div]
    have h6 : a * √d * q ^ n ≤ a * √d * (c * u) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h7 : 0 ≤ c * (√d * u) := by positivity
    have h8 : 0 ≤ c * (a * w) := by positivity
    rw [h5, hT']
    calc a * √d * q ^ n + c * w ≤ a * √d * (c * u) + c * w := add_le_add h6 le_rfl
      _ ≤ a * √d * (c * u) + c * w + (c * (√d * u) + c * (a * w)) :=
          le_add_of_nonneg_right (add_nonneg h7 h8)
      _ = c * (a + 1) * (√d * u + w) := by ring
  rw [h2]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  ring

/-- The integral of a product of functions of orthonormal coordinates over a subset of a box. -/
private lemma setIntegral_prod_coord_le {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (Rn n)) (b : Rn n)
    {f : Fin n → ℝ → ℝ} (hf : ∀ j, Continuous (f j)) {I : Fin n → Set ℝ}
    (hI : ∀ j, IsCompact (I j)) {Ω : Set (Rn n)} (hΩ : ∀ y ∈ Ω, ∀ j, e.repr (y - b) j ∈ I j) :
    ∫ y in Ω, ∏ j, f j (e.repr (y - b) j) ^ 2 ≤ ∏ j, ∫ u in I j, f j u ^ 2 := by
  set Φ : Rn n → (Fin n → ℝ) := fun y ↦ WithLp.ofLp (e.repr (y - b))
  have hmp : MeasurePreserving Φ :=
    (PiLp.volume_preserving_ofLp (Fin n)).comp
      (e.measurePreserving_repr.comp (measurePreserving_sub_right volume b))
  have hme : MeasurableEmbedding Φ :=
    ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding.comp
      e.measurableEquiv.measurableEmbedding).comp
        (MeasurableEquiv.subRight b).measurableEmbedding
  have hΩI : Ω ⊆ Φ ⁻¹' Set.pi univ I := fun y hy j _ ↦ hΩ y hy j
  have hint : IntegrableOn (fun z : Fin n → ℝ ↦ ∏ j, f j (z j) ^ 2) (Set.pi univ I) :=
    (continuous_finsetProd _ fun j _ ↦
      ((hf j).comp (continuous_apply j)).pow 2).continuousOn.integrableOn_compact
        (isCompact_univ_pi hI)
  have h1 : ∫ z in Set.pi univ I, ∏ j, f j (z j) ^ 2 = ∏ j, ∫ u in I j, f j u ^ 2 := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (fun j u ↦ f j u ^ 2)
  rw [← h1, ← hmp.setIntegral_preimage_emb hme]
  refine setIntegral_mono_set ?_
    (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (Eventually.of_forall hΩI)
  exact (hmp.integrableOn_comp_preimage hme).2 hint

/-- The product `∏ j, f j (y j)` in orthonormal coordinates `y j` with origin `b` is a polynomial,
if `f j u = P j (L u)` with `L` affine, and its degree is at most `n * m`. -/
private lemma exists_prod_coord_poly {n m : ℕ} (e : OrthonormalBasis (Fin n) ℝ (Rn n)) (b : Rn n)
    (R : ℝ) (i₀ : Fin n) {p1 p0 : Polynomial ℝ} (hp1d : p1.natDegree ≤ m)
    (hp0d : p0.natDegree ≤ m) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ n * m ∧ ∀ y : Rn n,
      MvPolynomial.eval (fun i ↦ y i) Q = ∏ j, if j = i₀ then p1.eval (1 - e.repr (y - b) j / R)
        else p0.eval (e.repr (y - b) j / R) := by
  -- the coordinates as polynomials
  set s : Fin n → MvPolynomial (Fin n) ℝ := fun j ↦
    ∑ i, MvPolynomial.C (e j i) * (MvPolynomial.X i - MvPolynomial.C (b i)) with hs
  have hsd : ∀ j, (s j).totalDegree ≤ 1 := fun j ↦
    MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_sub _ _).trans (by simp))
  have hse : ∀ (y : Rn n) j, MvPolynomial.eval (fun i ↦ y i) (s j) = e.repr (y - b) j := by
    intro y j
    rw [e.repr_apply_apply, PiLp.inner_apply]
    simp only [hs, map_sum, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  set L : Fin n → MvPolynomial (Fin n) ℝ := fun j ↦
    if j = i₀ then 1 - MvPolynomial.C R⁻¹ * s j else MvPolynomial.C R⁻¹ * s j with hL
  set P : Fin n → Polynomial ℝ := fun j ↦ if j = i₀ then p1 else p0 with hP
  have hLd : ∀ j, (L j).totalDegree ≤ 1 := by
    intro j
    have h1 : (MvPolynomial.C R⁻¹ * s j).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact hsd j)
    simp only [hL]
    split_ifs
    · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) h1)
    · exact h1
  have hPd : ∀ j, (P j).natDegree ≤ m := fun j ↦ by
    simp only [hP]
    split_ifs
    exacts [hp1d, hp0d]
  set Q : MvPolynomial (Fin n) ℝ := ∏ j, Polynomial.aeval (L j) (P j) with hQ
  have hQd : Q.totalDegree ≤ n * m := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦
      (totalDegree_polynomial_aeval_le (P j) (L j) (hLd j)).trans (hPd j)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨Q, hQd, fun y ↦ ?_⟩
  rw [hQ, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : MvPolynomial.eval (fun i ↦ y i) (Polynomial.aeval (L j) (P j)) =
      (P j).eval (MvPolynomial.eval (fun i ↦ y i) (L j)) := by
    rw [← MvPolynomial.aeval_eq_eval, ← Polynomial.coe_aeval_eq_eval]
    exact (Polynomial.aeval_algHom_apply (MvPolynomial.aeval fun i ↦ y i) (L j) (P j)).symm
  rw [h1]
  simp only [hP, hL]
  split_ifs
  · rw [map_sub, map_one, map_mul, MvPolynomial.eval_C, hse, inv_mul_eq_div]
  · rw [map_mul, MvPolynomial.eval_C, hse, inv_mul_eq_div]

/-- The integrals over the sides of the box in `exists_peak_cube`, after rescaling to `[-1, 1]`. -/
private lemma prod_setIntegral_box_le {n : ℕ} {R : ℝ} (hR : 0 < R) (i₀ : Fin n)
    (p1 p0 : Polynomial ℝ) :
    ∏ j, ∫ u in (if j = i₀ then Icc 0 R else Icc (-R) R),
        (if j = i₀ then p1.eval (1 - u / R) else p0.eval (u / R)) ^ 2 ≤
      R ^ n * ((∫ u in (-1 : ℝ)..1, p1.eval u ^ 2) *
        (∫ u in (-1 : ℝ)..1, p0.eval u ^ 2) ^ (n - 1)) := by
  have hn : 1 ≤ n := i₀.pos
  set f : Fin n → ℝ → ℝ := fun j u ↦
    if j = i₀ then p1.eval (1 - u / R) else p0.eval (u / R) with hf
  set I : Fin n → Set ℝ := fun j ↦ if j = i₀ then Icc 0 R else Icc (-R) R with hI
  change ∏ j, ∫ u in I j, f j u ^ 2 ≤ _
  set A1 := ∫ u in (-1 : ℝ)..1, p1.eval u ^ 2
  set A0 := ∫ u in (-1 : ℝ)..1, p0.eval u ^ 2
  have hA00 : 0 ≤ A0 := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have h1 : ∫ u in I i₀, f i₀ u ^ 2 ≤ R * A1 := by
    have h2 : ∫ u in I i₀, f i₀ u ^ 2 = R * ∫ v in (0 : ℝ)..1, p1.eval v ^ 2 := by
      simp only [hI, hf, ite_true]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR.le]
      have h3 := intervalIntegral.integral_comp_div (a := 0) (b := R)
        (fun v ↦ p1.eval (1 - v) ^ 2) hR.ne'
      rw [zero_div, div_self hR.ne', smul_eq_mul] at h3
      rw [h3, intervalIntegral.integral_comp_sub_left (fun v ↦ p1.eval v ^ 2) 1, sub_self,
        sub_zero]
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    refine intervalIntegral.integral_mono_interval (by norm_num) zero_le_one le_rfl
      (ae_of_all _ fun _ ↦ sq_nonneg _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h0 : ∀ j ∈ Finset.univ.erase i₀, ∫ u in I j, f j u ^ 2 = R * A0 := by
    intro j hj
    have hj' := (Finset.mem_erase.1 hj).1
    simp only [hI, hf, ite_eq_right hj']
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have h3 := intervalIntegral.integral_comp_div (a := -R) (b := R)
      (fun v ↦ p0.eval v ^ 2) hR.ne'
    rwa [neg_div, div_self hR.ne', smul_eq_mul] at h3
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Finset.prod_congr rfl h0,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
    Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  rw [mul_pow, show R ^ n = R * R ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn]]
  ring

/-- For `k < n` the right side of the estimate in `exists_peak_cube` is bounded below. -/
private lemma one_le_pow_mul_of_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (d : ℝ) :
    1 ≤ (n : ℝ) ^ (n + 1) * (√d / (k : ℝ) ^ n + 1 / (k : ℝ) ^ (n + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h4 : (k : ℝ) ^ (n + 1) ≤ (n : ℝ) ^ (n + 1) :=
    pow_le_pow_left₀ hk0.le (by exact_mod_cast hkn.le) _
  have h5 : 1 ≤ (n : ℝ) ^ (n + 1) * (1 / (k : ℝ) ^ (n + 1)) := by
    rw [mul_one_div, one_le_div (by positivity)]
    exact h4
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact le_add_of_nonneg_left (by positivity)

/-- A unit vector can be taken as any member of an orthonormal basis of `ℝⁿ`. -/
private lemma exists_orthonormalBasis_apply_eq {n : ℕ} (i₀ : Fin n) {v : Rn n} (hv : ‖v‖ = 1) :
    ∃ e : OrthonormalBasis (Fin n) ℝ (Rn n), e i₀ = v := by
  have hon : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ v) :=
    ⟨fun _ ↦ hv, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨e, he⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨e, he i₀ rfl⟩

/-- In orthonormal coordinates whose first vector is `-ν`, the points of the half ball of radius `R`
lie in the box `[0, R] × [-R, R]ⁿ⁻¹`. -/
private lemma repr_mem_box {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (Rn n)) {i₀ : Fin n}
    {b ν y : Rn n} (he : e i₀ = -ν) {R : ℝ} (hy1 : dist y b ≤ R) (hy2 : inner ℝ (y - b) ν ≤ 0)
    (j : Fin n) : e.repr (y - b) j ∈ (if j = i₀ then Icc 0 R else Icc (-R) R) := by
  have h1 : |e.repr (y - b) j| ≤ R := by
    rw [e.repr_apply_apply]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e.orthonormal.1 j, one_mul, ← dist_eq_norm]
    exact hy1
  split_ifs with h
  · refine ⟨?_, (abs_le.1 h1).2⟩
    rw [h, e.repr_apply_apply, he, inner_neg_left, real_inner_comm]
    linarith
  · exact abs_le.1 h1

/-- The coordinates of the point `b - d • ν`, when the first vector of the basis is `-ν`. -/
private lemma repr_sub_smul {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (Rn n)) {i₀ : Fin n}
    {b ν : Rn n} (he : e i₀ = -ν) (d : ℝ) (j : Fin n) :
    e.repr (b - d • ν - b) j = if j = i₀ then d else 0 := by
  have h1 : b - d • ν - b = d • e i₀ := by
    rw [he, smul_neg]
    abel
  rw [h1, map_smul, e.repr_self, PiLp.smul_apply, PiLp.single_apply]
  split_ifs <;> simp

/-- The lower bound for a cube of side `2R`, at a point at distance `d ≤ R` from the centre of a
face, on the axis. The face is orthogonal to the unit vector `ν` and `b` is its centre; the
polynomial is small on every subset `Ω` of the cylinder. -/
theorem exists_peak_cube (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ (b ν : Rn n), ‖ν‖ = 1 → ∀ d : ℝ, 0 ≤ d → d ≤ R →
      ∀ Ω : Set (Rn n), MeasurableSet Ω → (∀ y ∈ Ω, dist y b ≤ R ∧ inner ℝ (y - b) ν ≤ 0) →
      ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ k ∧
        MvPolynomial.eval (fun i ↦ (b - d • ν) i) p = 1 ∧
        ∫ y in Ω, MvPolynomial.eval (fun i ↦ y i) p ^ 2 ≤
          C * (√d / (k : ℝ) ^ n + 1 / (k : ℝ) ^ (n + 1)) := by
  obtain ⟨Cp, hCp0, hCp⟩ := exists_peak_interval
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set V : ℝ := volume.real (closedBall (0 : Rn n) R) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have : (0 : ℝ) < n := by exact_mod_cast hn
  set C1 : ℝ := V * (n : ℝ) ^ (n + 1) with hC1
  set C2 : ℝ := R ^ n * (Cp * (2 * Cp) ^ (n - 1)) * (2 * n) ^ (n + 1) * (√(2 / R) + 1) with hC2
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 < C2 := by positivity
  refine ⟨C1 + C2, by positivity, fun k hk b ν hν d hd0 hdR Ω hΩ hsub ↦ ?_⟩
  set T : ℝ := √d / (k : ℝ) ^ n + 1 / (k : ℝ) ^ (n + 1)
  have : 0 ≤ T := by positivity
  set m := k / n with hm
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · -- `k < n`: the constant polynomial
    have hkn : k < n := (Nat.div_eq_zero_iff_lt hn).1 hm0
    refine ⟨1, by simp, by simp, ?_⟩
    simp only [map_one, one_pow, setIntegral_const, smul_eq_mul, mul_one]
    have h1 : volume.real Ω ≤ V := by
      have h2 : Ω ⊆ closedBall b R := fun y hy ↦ (hsub y hy).1
      refine (measureReal_mono h2 measure_closedBall_lt_top.ne).trans_eq ?_
      rw [hV, measureReal_def, measureReal_def, Measure.addHaar_closedBall_center]
    have h3 : 1 ≤ (n : ℝ) ^ (n + 1) * T := one_le_pow_mul_of_lt hk hkn d
    calc volume.real Ω ≤ V * 1 := by rwa [mul_one]
      _ ≤ V * ((n : ℝ) ^ (n + 1) * T) := mul_le_mul_of_nonneg_left h3 hV0
      _ = C1 * T := by rw [hC1, mul_assoc]
      _ ≤ (C1 + C2) * T := by
          gcongr
          exact le_add_of_nonneg_right hC20.le
  -- orthonormal coordinates whose first vector is `-ν`
  set i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨e, he⟩ := exists_orthonormalBasis_apply_eq i₀ (show ‖-ν‖ = 1 by rw [norm_neg, hν])
  set t : ℝ := 1 - d / R with ht
  have hdR1 : d / R ≤ 1 := (div_le_one hR).2 hdR
  have hdR0 : 0 ≤ d / R := div_nonneg hd0 hR.le
  have htm : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨p1, hp1d, hp1v, hp1i⟩ := hCp m hm0 t htm
  obtain ⟨p0, hp0d, hp0v, hp0i⟩ := hCp m hm0 0 (by simp)
  obtain ⟨Q, hQd', hQe'⟩ := exists_prod_coord_poly e b R i₀ hp1d hp0d
  have hQd : Q.totalDegree ≤ k := hQd'.trans (hm ▸ Nat.mul_div_le k n)
  set f : Fin n → ℝ → ℝ := fun j u ↦
    if j = i₀ then p1.eval (1 - u / R) else p0.eval (u / R) with hf
  have hQe : ∀ y : Rn n, MvPolynomial.eval (fun i ↦ y i) Q = ∏ j, f j (e.repr (y - b) j) := hQe'
  refine ⟨Q, hQd, ?_, ?_⟩
  · rw [hQe]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [repr_sub_smul e he]
    simp only [hf]
    split_ifs
    · exact hp1v
    · rw [zero_div]
      exact hp0v
  -- the integral
  set I : Fin n → Set ℝ := fun j ↦ if j = i₀ then Icc 0 R else Icc (-R) R with hI
  have hfc : ∀ j, Continuous (f j) := fun j ↦ by
    simp only [hf]
    split_ifs <;> fun_prop
  have hIc : ∀ j, IsCompact (I j) := fun j ↦ by
    simp only [hI]
    split_ifs <;> exact isCompact_Icc
  have hΩI : ∀ y ∈ Ω, ∀ j, e.repr (y - b) j ∈ I j := fun y hy ↦
    repr_mem_box e he (hsub y hy).1 (hsub y hy).2
  have hbox : ∫ y in Ω, MvPolynomial.eval (fun i ↦ y i) Q ^ 2 ≤ ∏ j, ∫ u in I j, f j u ^ 2 := by
    have h2 : ∫ y in Ω, MvPolynomial.eval (fun i ↦ y i) Q ^ 2 =
        ∫ y in Ω, ∏ j, f j (e.repr (y - b) j) ^ 2 := by
      refine setIntegral_congr_fun hΩ fun y _ ↦ ?_
      rw [hQe, Finset.prod_pow]
    exact h2.trans_le (setIntegral_prod_coord_le e b hfc hIc hΩI)
  -- the one-variable integrals
  set A1 := ∫ u in (-1 : ℝ)..1, p1.eval u ^ 2
  set A0 := ∫ u in (-1 : ℝ)..1, p0.eval u ^ 2
  have : 0 ≤ A1 := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hA00 : 0 ≤ A0 := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hprod : ∏ j, ∫ u in I j, f j u ^ 2 ≤ R ^ n * (A1 * A0 ^ (n - 1)) :=
    prod_setIntegral_box_le hR i₀ p1 p0
  have hfinal : A1 * A0 ^ (n - 1) ≤
      Cp * (2 * Cp) ^ (n - 1) * (2 * n) ^ (n + 1) * (√(2 / R) + 1) * T := by
    refine prod_peak_integrals_le hn hk hm0 hCp0 hR hA00 ?_ ?_
    · simpa only [ht] using hp1i
    · simpa only [zero_pow two_ne_zero, sub_zero, Real.sqrt_one] using hp0i
  calc ∫ y in Ω, MvPolynomial.eval (fun i ↦ y i) Q ^ 2 ≤ R ^ n * (A1 * A0 ^ (n - 1)) :=
        hbox.trans hprod
    _ ≤ R ^ n * (Cp * (2 * Cp) ^ (n - 1) * (2 * n) ^ (n + 1) * (√(2 / R) + 1) * T) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = C2 * T := by rw [hC2]; ring
    _ ≤ (C1 + C2) * T := by
        gcongr
        exact le_add_of_nonneg_left hC10

end RealSampling
