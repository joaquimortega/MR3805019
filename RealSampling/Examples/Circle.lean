/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Equilibrium
public import RealSampling.Algebra.PolySpace

/-!
# The circle

Example 6 of Berman and Ortega-Cerdà, *Sampling of real multivariate polynomials and
pluripotential theory*: on the circle, `H_k(M)` is the space of trigonometric polynomials of
degree at most `k`, and the complexification is parametrized by `ℂ*`. Multiplication by `cos` and
`sin` raises the trigonometric degree by one, and Chebyshev polynomials give the converse; a
polynomial that vanishes on the circle vanishes on the image of `ℂ*` since it vanishes there on an
infinite set. See `blueprint/M15_Examples.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

/-- The unit circle of `ℝ²`. -/
def circle : Set (Rn 2) := {x | x 0 ^ 2 + x 1 ^ 2 = 1}

/-- The point of the circle with angle `θ`. -/
def circlePoint (θ : ℝ) : circle := ⟨!₂[Real.cos θ, Real.sin θ], by simp [circle]⟩

/-- The functions of `θ` which are trigonometric polynomials of degree at most `k`. -/
private def trig (k : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | ∃ a b : ℕ → ℝ, ∀ θ : ℝ, g θ =
    ∑ j ∈ Finset.range (k + 1), (a j * Real.cos (j * θ) + b j * Real.sin (j * θ))}
  add_mem' := by
    rintro f g ⟨a, b, hf⟩ ⟨c, d, hg⟩
    refine ⟨a + c, b + d, fun θ ↦ ?_⟩
    rw [Pi.add_apply, hf, hg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.add_apply]; ring
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c f ⟨a, b, hf⟩
    refine ⟨c • a, c • b, fun θ ↦ ?_⟩
    rw [Pi.smul_apply, hf, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

private theorem cos_mem_trig {j k : ℕ} (h : j ≤ k) : (fun θ : ℝ ↦ Real.cos (j * θ)) ∈ trig k := by
  refine ⟨Pi.single j 1, 0, fun θ ↦ ?_⟩
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hj
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le h)) hj

private theorem sin_mem_trig {j k : ℕ} (h : j ≤ k) : (fun θ : ℝ ↦ Real.sin (j * θ)) ∈ trig k := by
  refine ⟨0, Pi.single j 1, fun θ ↦ ?_⟩
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hj
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le h)) hj

private theorem exists_eq_sum_of_mem_trig {k : ℕ} {g : ℝ → ℝ} (hg : g ∈ trig k) :
    ∃ a b : ℕ → ℝ, g = ∑ j ∈ Finset.range (k + 1),
      (a j • (fun θ : ℝ ↦ Real.cos (j * θ)) + b j • fun θ : ℝ ↦ Real.sin (j * θ)) := by
  obtain ⟨a, b, hab⟩ := hg
  refine ⟨a, b, ?_⟩
  ext θ
  simp [hab θ, Finset.sum_apply]

/-- Multiplication by `cos` and by `sin` raises the degree by at most one. -/
private theorem mul_mem_trig {k : ℕ} {g : ℝ → ℝ} (hg : g ∈ trig k) :
    g * Real.cos ∈ trig (k + 1) ∧ g * Real.sin ∈ trig (k + 1) := by
  have key : ∀ j ≤ k,
      (fun θ : ℝ ↦ Real.cos (j * θ)) * Real.cos ∈ trig (k + 1) ∧
      (fun θ : ℝ ↦ Real.sin (j * θ)) * Real.cos ∈ trig (k + 1) ∧
      (fun θ : ℝ ↦ Real.cos (j * θ)) * Real.sin ∈ trig (k + 1) ∧
      (fun θ : ℝ ↦ Real.sin (j * θ)) * Real.sin ∈ trig (k + 1) := by
    intro j hj
    rcases j with - | n
    · have hc : Real.cos ∈ trig (k + 1) := by
        simpa using cos_mem_trig (j := 1) (k := k + 1) (by omega)
      have hs : Real.sin ∈ trig (k + 1) := by
        simpa using sin_mem_trig (j := 1) (k := k + 1) (by omega)
      have h1 : (fun θ : ℝ ↦ Real.cos ((0 : ℕ) * θ)) = 1 := by ext; simp
      have h2 : (fun θ : ℝ ↦ Real.sin ((0 : ℕ) * θ)) = 0 := by ext; simp
      rw [h1, h2]
      simp only [one_mul, zero_mul]
      exact ⟨hc, zero_mem _, hs, zero_mem _⟩
    have c0 := cos_mem_trig (j := n) (k := k + 1) (by omega)
    have c2 := cos_mem_trig (j := n + 2) (k := k + 1) (by omega)
    have s0 := sin_mem_trig (j := n) (k := k + 1) (by omega)
    have s2 := sin_mem_trig (j := n + 2) (k := k + 1) (by omega)
    have e0 : ∀ θ : ℝ, (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := fun θ ↦ by push_cast; ring
    have e2 : ∀ θ : ℝ, ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := fun θ ↦ by
      push_cast; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert (trig (k + 1)).smul_mem (1 / 2 : ℝ) (add_mem c2 c0) using 1
      ext θ
      simp only [Pi.mul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [e2, e0, Real.cos_add, Real.cos_sub]
      ring
    · convert (trig (k + 1)).smul_mem (1 / 2 : ℝ) (add_mem s2 s0) using 1
      ext θ
      simp only [Pi.mul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [e2, e0, Real.sin_add, Real.sin_sub]
      ring
    · convert (trig (k + 1)).smul_mem (1 / 2 : ℝ) (sub_mem s2 s0) using 1
      ext θ
      simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [e2, e0, Real.sin_add, Real.sin_sub]
      ring
    · convert (trig (k + 1)).smul_mem (1 / 2 : ℝ) (sub_mem c0 c2) using 1
      ext θ
      simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [e2, e0, Real.cos_add, Real.cos_sub]
      ring
  obtain ⟨a, b, hsum⟩ := exists_eq_sum_of_mem_trig hg
  have hle : ∀ j ∈ Finset.range (k + 1), j ≤ k := fun j hj ↦
    Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  rw [hsum, Finset.sum_mul, Finset.sum_mul]
  constructor <;> refine sum_mem fun j hj ↦ ?_ <;> rw [add_mul, smul_mul_assoc, smul_mul_assoc]
  · exact add_mem (Submodule.smul_mem _ _ (key j (hle j hj)).1)
      (Submodule.smul_mem _ _ (key j (hle j hj)).2.1)
  · exact add_mem (Submodule.smul_mem _ _ (key j (hle j hj)).2.2.1)
      (Submodule.smul_mem _ _ (key j (hle j hj)).2.2.2)

private theorem pow_mem_trig (a b : ℕ) :
    (fun θ ↦ Real.cos θ ^ a * Real.sin θ ^ b) ∈ trig (a + b) := by
  induction b with
  | zero =>
    induction a with
    | zero =>
      convert cos_mem_trig (j := 0) (k := 0) le_rfl using 1
      ext
      simp
    | succ a ih =>
      convert (mul_mem_trig ih).1 using 1
      ext θ
      simp only [Pi.mul_apply, pow_succ]
      ring
  | succ b ih =>
    convert (mul_mem_trig ih).2 using 1
    ext θ
    simp only [Pi.mul_apply, pow_succ]
    ring

private theorem trig_mono : Monotone trig := by
  refine monotone_nat_of_le_succ fun k g hg ↦ ?_
  obtain ⟨a, b, hsum⟩ := exists_eq_sum_of_mem_trig hg
  rw [hsum]
  refine sum_mem fun j hj ↦ ?_
  have hj' : j ≤ k + 1 := by
    have := Finset.mem_range.1 hj
    omega
  exact add_mem (Submodule.smul_mem _ _ (cos_mem_trig hj'))
    (Submodule.smul_mem _ _ (sin_mem_trig hj'))

private theorem totalDegree_aeval_X_le {m : ℕ} (i : Fin m) (q : Polynomial ℝ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) q).totalDegree ≤
      q.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun n hn ↦ ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.le_of_lt_succ (Finset.mem_range.1 hn)

private theorem eval_aeval_X {m : ℕ} (i : Fin m) (q : Polynomial ℝ) (v : Fin m → ℝ) :
    MvPolynomial.eval v (Polynomial.aeval (MvPolynomial.X i) q) = q.eval (v i) := by
  change MvPolynomial.aeval v (Polynomial.aeval (MvPolynomial.X i) q) = _
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval]

private theorem exists_circlePoint (x : circle) : ∃ θ, circlePoint θ = x := by
  obtain ⟨x, hx⟩ := x
  have hx' : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
  set z : ℂ := ⟨x 0, x 1⟩ with hz
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    simp only [hz]
    linear_combination hx'
  have hz0 : z ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact one_ne_zero
  refine ⟨z.arg, Subtype.ext ?_⟩
  ext i
  fin_cases i
  · change Real.cos z.arg = x 0
    rw [Complex.cos_arg hz0, hn, div_one]
  · change Real.sin z.arg = x 1
    rw [Complex.sin_arg, hn, div_one]

/-- The point of `ℂ²` that corresponds to `τ`. -/
private def jouk (τ : ℂ) : Cn 2 := !₂[(τ + τ⁻¹) / 2, (τ - τ⁻¹) / (2 * Complex.I)]

private theorem jouk_exp (θ : ℝ) :
    jouk (Complex.exp (θ * Complex.I)) = toCn (circlePoint θ) := by
  have h1 : (Complex.exp (θ * Complex.I))⁻¹ =
      Complex.cos θ - Complex.sin θ * Complex.I := by
    rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  ext i
  fin_cases i
  · change (Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹) / 2 =
      (Real.cos θ : ℂ)
    rw [h1, Complex.exp_mul_I, Complex.ofReal_cos]
    ring
  · change (Complex.exp (θ * Complex.I) - (Complex.exp (θ * Complex.I))⁻¹) / (2 * Complex.I) =
      (Real.sin θ : ℂ)
    rw [h1, Complex.exp_mul_I, Complex.ofReal_sin,
      div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    ring

private theorem add_I_mul_jouk (τ : ℂ) : jouk τ 0 + Complex.I * jouk τ 1 = τ := by
  simp only [jouk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h : Complex.I * ((τ - τ⁻¹) / (2 * Complex.I)) = (τ - τ⁻¹) / 2 := by field_simp
  rw [h]
  ring

private theorem jouk_mem {τ : ℂ} (hτ : τ ≠ 0) : jouk τ ∈ complexification circle := by
  intro p hp
  set N := p.totalDegree
  -- the numerator of the Laurent polynomial
  set Q : Polynomial ℂ := ∑ d ∈ p.support, Polynomial.C (p.coeff d : ℂ) *
    (Polynomial.C (1 / 2) * (Polynomial.X ^ 2 + 1)) ^ d 0 *
    (Polynomial.C (1 / (2 * Complex.I)) * (Polynomial.X ^ 2 - 1)) ^ d 1 *
    Polynomial.X ^ (N - (d 0 + d 1)) with hQ
  have hdeg : ∀ d ∈ p.support, d 0 + d 1 ≤ N := fun d hd ↦ by
    simpa only [Fin.sum_univ_two] using sum_exponents_le le_rfl hd
  have haeval : ∀ v : Fin 2 → ℂ, MvPolynomial.aeval v p =
      ∑ d ∈ p.support, (p.coeff d : ℂ) * (v 0 ^ d 0 * v 1 ^ d 1) := by
    intro v
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_two]
  have hQeval : ∀ t : ℂ, t ≠ 0 →
      Q.eval t = t ^ N * MvPolynomial.aeval (fun i ↦ jouk t i) p := by
    intro t ht
    rw [haeval, Finset.mul_sum, hQ, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hN : t ^ N = t ^ d 0 * t ^ d 1 * t ^ (N - (d 0 + d 1)) := by
      rw [← pow_add, ← pow_add, Nat.add_sub_cancel' (hdeg d hd)]
    have h0 : 1 / 2 * (t ^ 2 + 1) = t * jouk t 0 := by
      simp only [jouk, Matrix.cons_val_zero]
      field_simp
    have h1 : 1 / (2 * Complex.I) * (t ^ 2 - 1) = t * jouk t 1 := by
      simp only [jouk, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    rw [h0, h1, hN, mul_pow, mul_pow]
    ring
  have hQ0 : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    have hinj : InjOn (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) (Ioo 0 1) := by
      intro a ha b hb h
      have h3 := Real.pi_gt_three
      have key : ∀ c ∈ Ioo (0 : ℝ) 1, (Complex.exp (c * Complex.I)).arg = c := by
        intro c hc
        rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
        constructor <;> linarith [hc.1, hc.2]
      rw [← key a ha, ← key b hb]
      exact congrArg Complex.arg h
    refine ((Ioo_infinite (zero_lt_one' ℝ)).image hinj).mono ?_
    rintro _ ⟨θ, -, rfl⟩
    change Q.eval _ = 0
    rw [hQeval _ (Complex.exp_ne_zero _), jouk_exp]
    have h0 := hp (circlePoint θ : Rn 2) (circlePoint θ).property
    have : MvPolynomial.aeval (fun i ↦ toCn (circlePoint θ : Rn 2) i) p = 0 := by
      have h := MvPolynomial.aeval_algebraMap_apply ℂ
        (fun i ↦ (circlePoint θ : Rn 2) i) p
      rw [MvPolynomial.aeval_eq_eval] at h
      change MvPolynomial.aeval (fun i ↦ algebraMap ℝ ℂ ((circlePoint θ : Rn 2) i)) p = 0
      exact h.trans (by rw [h0, map_zero])
    rw [this, mul_zero]
  have := hQeval τ hτ
  rw [hQ0, Polynomial.eval_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hτ)

/-- **Example 6**: the functions of `H_k(M)` are the trigonometric polynomials of degree at most
`k`. -/
theorem mem_polySpace_circle_iff (k : ℕ) (f : circle → ℝ) :
    f ∈ polySpace circle k ↔ ∃ a b : ℕ → ℝ, ∀ θ : ℝ, f (circlePoint θ) =
      ∑ j ∈ Finset.range (k + 1), (a j * Real.cos (j * θ) + b j * Real.sin (j * θ)) := by
  constructor
  · intro hf
    obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
    have h : (fun θ ↦ polyFun circle p (circlePoint θ)) ∈ trig k := by
      have hsum : (fun θ ↦ polyFun circle p (circlePoint θ)) =
          ∑ d ∈ p.support, p.coeff d • fun θ ↦ Real.cos θ ^ d 0 * Real.sin θ ^ d 1 := by
        ext θ
        rw [polyFun_eq_sum, Finset.sum_apply, Finset.sum_apply]
        simp [circlePoint, Fin.prod_univ_two]
      rw [hsum]
      refine sum_mem fun d hd ↦ Submodule.smul_mem _ _ (trig_mono ?_ (pow_mem_trig _ _))
      simpa only [Fin.sum_univ_two] using sum_exponents_le hp hd
    exact h
  · rintro ⟨a, b, h⟩
    refine mem_polySpace_iff.2 ⟨∑ j ∈ Finset.range (k + 1),
      (a j • Polynomial.aeval (MvPolynomial.X 0) (Polynomial.Chebyshev.T ℝ j) +
        b j • (MvPolynomial.X 1 *
          Polynomial.aeval (MvPolynomial.X 0) (Polynomial.Chebyshev.U ℝ (j - 1)))), ?_, ?_⟩
    · refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_
      have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_smul_le _ _).trans
          ((totalDegree_aeval_X_le _ _).trans ?_)
        rw [Polynomial.Chebyshev.natDegree_T]
        simpa using hj'
      · refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
        rcases j with - | n
        · simp
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X]
        have h1 : ((n + 1 : ℕ) : ℤ) - 1 = n := by omega
        have h2 := totalDegree_aeval_X_le (m := 2) 0 (Polynomial.Chebyshev.U ℝ n)
        rw [Polynomial.Chebyshev.natDegree_U_natCast] at h2
        rw [h1]
        omega
    · ext x
      obtain ⟨θ, rfl⟩ := exists_circlePoint x
      rw [h, polyFun_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h0 : (circlePoint θ : Rn 2) 0 = Real.cos θ := by simp [circlePoint]
      have h1 : (circlePoint θ : Rn 2) 1 = Real.sin θ := by simp [circlePoint]
      simp only [map_add, MvPolynomial.smul_eval, map_mul, eval_aeval_X, MvPolynomial.eval_X,
        h0, h1, Polynomial.Chebyshev.T_real_cos]
      rw [mul_comm (Real.sin θ), Polynomial.Chebyshev.U_real_cos]
      push_cast
      rw [sub_add_cancel]

/-- **Example 6**: `τ ↦ ((τ + τ⁻¹) / 2, (τ - τ⁻¹) / 2i)` maps `ℂ*` onto the complexification of
the circle, one to one, and the points of the circle correspond to `|τ| = 1`. -/
theorem bijOn_complexification_circle :
    BijOn (fun τ : ℂ ↦ (!₂[(τ + τ⁻¹) / 2, (τ - τ⁻¹) / (2 * Complex.I)] : Cn 2)) {τ | τ ≠ 0}
        (complexification circle) ∧
      ∀ τ : ℂ, τ ≠ 0 → (‖τ‖ = 1 ↔
        (!₂[(τ + τ⁻¹) / 2, (τ - τ⁻¹) / (2 * Complex.I)] : Cn 2) ∈ toCn '' circle) := by
  change BijOn jouk {τ | τ ≠ 0} (complexification circle) ∧
    ∀ τ : ℂ, τ ≠ 0 → (‖τ‖ = 1 ↔ jouk τ ∈ toCn '' circle)
  refine ⟨⟨fun τ hτ ↦ jouk_mem hτ, fun a _ b _ h ↦ ?_, fun z hz ↦ ?_⟩, fun τ _ ↦ ⟨?_, ?_⟩⟩
  · rw [← add_I_mul_jouk a, ← add_I_mul_jouk b, h]
  · have hmem : (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 :
        MvPolynomial (Fin 2) ℝ) ∈ idealOf circle := by
      intro x hx
      have hx' : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
      simp [hx']
    have h := hz _ hmem
    simp only [map_sub, map_add, map_pow, MvPolynomial.aeval_X, map_one] at h
    have h1 : (z 0 + Complex.I * z 1) * (z 0 - Complex.I * z 1) = 1 := by
      linear_combination h - z 1 ^ 2 * Complex.I_sq
    have hτ : z 0 + Complex.I * z 1 ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨_, hτ, ?_⟩
    have hinv := inv_eq_of_mul_eq_one_right h1
    ext i
    fin_cases i
    · simp only [jouk, hinv, Fin.zero_eta, Matrix.cons_val_zero]
      ring
    · simp only [jouk, hinv, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
  · intro hn
    have hτ : τ = Complex.exp (τ.arg * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I τ, hn]
      simp
    rw [hτ, jouk_exp]
    exact ⟨_, (circlePoint _).property, rfl⟩
  · rintro ⟨x, hx, h⟩
    have hτ : τ = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
      rw [← add_I_mul_jouk τ, ← h, mul_comm Complex.I]
      rfl
    have hx' : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
    rw [hτ, Complex.norm_add_mul_I, hx', Real.sqrt_one]

end RealSampling
