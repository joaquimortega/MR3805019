/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Cover
import Pluripotential.Gram
import Pluripotential.TaylorPolynomial
import TauCeti.Analysis.Complex.RiemannExtension

/-!
# Symmetric functions of the sheets

A holomorphic function of polynomial growth on the complement of the zeros of a polynomial is a
polynomial (`exists_polyEval_eq_of_growth`); so the coefficients of `∏ᵢ (T - h (σᵢ x))` are
polynomials in `x`, if `h` is a function on the good part of a covering that is holomorphic in the
sheets and has polynomial growth (`IsCover.exists_prod_sub_eq`). See
`blueprint/M19_CompactSmooth.md`, section 3.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ} {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

/-- **Liouville.** An entire function of polynomial growth is a polynomial: the Taylor polynomials
of bounded degree stay in a finite-dimensional, hence closed, space of functions. -/
private lemma exists_polyEval_eq_of_differentiable {f : Cn n → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} {c : ℕ} (hg : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ c) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ x, f x = polyEval q x := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg 0)
  -- the polynomial functions of degree at most `c`, with the topology of pointwise convergence
  let T : MvPolynomial (Fin n) ℂ →ₗ[ℂ] (Cn n → ℂ) :=
    { toFun p := polyEval p
      map_add' p q := by ext; simp [polyEval]
      map_smul' a p := by ext; simp [polyEval] }
  let V : Submodule ℂ (Cn n → ℂ) := (MvPolynomial.restrictTotalDegree (Fin n) ℂ c).map T
  have hV : IsClosed (V : Set (Cn n → ℂ)) := Submodule.isClosed_of_finiteDimensional V
  have h1 (k : ℕ) := exists_mvPolynomial_approx hf (R := k + 1) (by positivity)
    (S := C * (1 + (k + 1)) ^ c) (by positivity) (fun x hx ↦ by rw [← hx]; exact hg x) c
  choose p hp hpf using h1
  have hlim : Tendsto (fun k ↦ T (p k)) atTop (𝓝 f) := by
    refine tendsto_pi_nhds.2 fun z ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h2 : Tendsto (fun k : ℕ ↦ 2 * C * 2 ^ c * (‖z‖ + 1) ^ (c + 1) * (1 / ((k : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
        (2 * C * 2 ^ c * (‖z‖ + 1) ^ (c + 1))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge (2 * (‖z‖ + 1))
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hk1 : 2 * (‖z‖ + 1) ≤ k := hk₀.trans (by exact_mod_cast hk)
    have hk0 : (0 : ℝ) < k + 1 := by positivity
    have h3 := hpf k z ((‖z‖ + 1) / (k + 1)) (by rw [div_mul_cancel₀ _ hk0.ne']; linarith)
      (by positivity) (by rw [div_le_iff₀ hk0]; linarith)
    rw [norm_sub_rev] at h3
    refine h3.trans ?_
    have h4 : (1 + ((k : ℝ) + 1)) ^ c ≤ 2 ^ c * (k + 1) ^ c := by
      rw [← mul_pow]; gcongr; linarith
    calc 2 * ((‖z‖ + 1) / (k + 1)) ^ (c + 1) * (C * (1 + ((k : ℝ) + 1)) ^ c)
        ≤ 2 * ((‖z‖ + 1) / (k + 1)) ^ (c + 1) * (C * (2 ^ c * (k + 1) ^ c)) := by gcongr
      _ = _ := by rw [div_pow, pow_succ (k + 1 : ℝ)]; field_simp
  obtain ⟨q, -, hq⟩ := hV.mem_of_tendsto hlim (Eventually.of_forall fun k ↦
    Submodule.mem_map_of_mem ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 (hp k)))
  exact ⟨q, fun x ↦ (congrFun hq x).symm⟩

/-- **Lemma 3.1.** A holomorphic function of polynomial growth on `{D ≠ 0}` is the restriction of a
polynomial. -/
theorem exists_polyEval_eq_of_growth (hD : D ≠ 0) {e : Cn n → ℂ}
    (he : DifferentiableOn ℂ e {x | polyEval D x ≠ 0}) {C : ℝ} {c : ℕ}
    (hg : ∀ x, polyEval D x ≠ 0 → ‖e x‖ ≤ C * (1 + ‖x‖) ^ c) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ x, polyEval D x ≠ 0 → e x = polyEval q x := by
  have hZ : (univ : Set (Cn n)) \ {z | ∀ _ : Unit, polyEval D z = 0} = {x | polyEval D x ≠ 0} := by
    ext; simp
  obtain ⟨E, hE, hEe⟩ := TauCeti.exists_analyticOnNhd_eqOn_sdiff_setOf_forall_eq_zero
    (g := fun _ : Unit ↦ polyEval D) (f := e) isOpen_univ (fun _ z _ ↦ analyticAt_polyEval D z)
    (by rwa [hZ]) fun x _ ↦ by
      refine ⟨ball x 1, ball_mem_nhds x one_pos, |C| * (1 + (‖x‖ + 1)) ^ c, ?_⟩
      rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
      refine (hg y (by simpa using hy0)).trans ?_
      have h1 : ‖y‖ ≤ ‖x‖ + 1 := by
        have := norm_le_norm_add_norm_sub' y x
        rw [mem_ball, dist_eq_norm] at hy
        linarith
      gcongr
      exact le_abs_self C
  rw [hZ] at hEe
  have hEd : Differentiable ℂ E := fun z ↦ (hE z (mem_univ z)).differentiableAt
  have hdense : closure {x : Cn n | polyEval D x ≠ 0} = univ :=
    (Measure.dense_of_ae (μ := volume) (p := fun x : Cn n ↦ polyEval D x ≠ 0)
      (measure_eq_zero_iff_ae_notMem.1 (volume_polyEval_eq_zero hD))).closure_eq
  obtain ⟨q, hq⟩ := exists_polyEval_eq_of_differentiable hEd (C := C) (c := c) fun x ↦ by
    have h1 : IsClosed {x : Cn n | ‖E x‖ ≤ C * (1 + ‖x‖) ^ c} :=
      isClosed_le hEd.continuous.norm (by fun_prop)
    exact h1.closure_subset_iff.2 (fun y hy ↦ by
      change ‖E y‖ ≤ _
      rw [hEe hy]; exact hg y hy) (hdense ▸ mem_univ x)
  exact ⟨q, fun x hx ↦ (hEe hx).symm.trans (hq x)⟩

open Polynomial in
/-- The coefficients of `∏ᵢ (T - fᵢ x)` are holomorphic if the `fᵢ` are. -/
private lemma differentiableOn_coeff_prod {ι : Type*} (s : Finset ι) {f : ι → Cn n → ℂ}
    {Ω : Set (Cn n)} (hf : ∀ i, DifferentiableOn ℂ (f i) Ω) : ∀ j, DifferentiableOn ℂ
      (fun x ↦ (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i x))).coeff j) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun j ↦ by simp [coeff_one]
  | insert i s hi ih =>
    intro j
    simp only [Finset.prod_insert hi, sub_mul, coeff_sub, coeff_C_mul]
    refine DifferentiableOn.sub ?_ ((hf i).mul (ih j))
    cases j with
    | zero => simp
    | succ j => simpa using ih j

open Polynomial in
/-- A bound for the coefficients of `∏ᵢ (T - bᵢ)`. -/
private lemma norm_coeff_prod_le {ι : Type*} (s : Finset ι) {b : ι → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, ‖b i‖ ≤ B) :
    ∀ j, ‖(∏ i ∈ s, (Polynomial.X - Polynomial.C (b i))).coeff j‖ ≤ (1 + B) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert i s hi ih =>
    intro j
    rw [Finset.prod_insert hi, sub_mul, coeff_sub, coeff_C_mul, Finset.card_insert_of_notMem hi]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(Polynomial.X * ∏ i ∈ s, (Polynomial.X - Polynomial.C (b i))).coeff j‖ ≤
        (1 + B) ^ s.card := by
      cases j with
      | zero =>
        rw [coeff_X_mul_zero, norm_zero]
        positivity
      | succ j => simpa using ih j
    rw [norm_mul]
    have h2 := mul_le_mul (hb i) (ih j) (norm_nonneg _) hB
    rw [pow_succ]
    linarith

/-- Two systems of sheets have the same points over a common point, up to the order. -/
private lemma IsSheets.prod_eq_prod {M : Type*} [CommMonoid M] {z z' x : Cn n} {r r' : ℝ}
    {σ σ' : Fin d → Cn n → Cn m} (hσ : IsSheets X π D z r σ) (hσ' : IsSheets X π D z' r' σ')
    (hx : x ∈ ball z r) (hx' : x ∈ ball z' r') (f : Cn m → M) :
    ∏ i, f (σ i x) = ∏ i, f (σ' i x) := by
  have H (i) : ∃ j, σ' j x = σ i x := by
    have h1 := hσ'.surjective (σ i x) (hσ.mem i x hx) (by rwa [hσ.proj i x hx])
    rwa [hσ.proj i x hx] at h1
  choose e he using H
  have hinj : Function.Injective e := fun i j hij ↦
    hσ.injective x hx (by simp only [← he, hij])
  refine Fintype.prod_equiv (Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj)) _ _
    fun i ↦ ?_
  simp [he]

/-- A function of polynomial growth on the good part has polynomial growth in the sheets. -/
private lemma IsCover.exists_norm_comp_sheet_le (hX : IsCover X π D d) {h : Cn m → ℂ} {C : ℝ}
    {c : ℕ} (hg : ∀ y ∈ goodPart X π D, ‖h y‖ ≤ C * (1 + ‖y‖) ^ c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (z : Cn n) (r : ℝ) (σ : Fin d → Cn n → Cn m), IsSheets X π D z r σ →
      ∀ i, ∀ x ∈ ball z r, ‖h (σ i x)‖ ≤ A * (1 + ‖x‖) ^ c := by
  obtain ⟨C', hC'⟩ := hX.exists_norm_le
  refine ⟨|C| * (1 + |C'|) ^ c, by positivity, fun z r σ hσ i x hx ↦ ?_⟩
  have h4 := hσ.mem_goodPart i hx
  have h5 := hC' _ h4.1
  rw [hσ.proj i x hx] at h5
  have h6 : 1 + ‖σ i x‖ ≤ (1 + |C'|) * (1 + ‖x‖) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C') (show 0 ≤ 1 + ‖x‖ by positivity)
    nlinarith [norm_nonneg x]
  calc ‖h (σ i x)‖ ≤ C * (1 + ‖σ i x‖) ^ c := hg _ h4
    _ ≤ |C| * ((1 + |C'|) * (1 + ‖x‖)) ^ c := by gcongr; exact le_abs_self C
    _ = _ := by rw [mul_pow]; ring

open Polynomial in
/-- **Lemma 3.2.** The coefficients of `∏ᵢ (T - h (σᵢ x))` are polynomials in `x`. -/
theorem IsCover.exists_prod_sub_eq (hX : IsCover X π D d) {h : Cn m → ℂ}
    (hh : ∀ (z : Cn n) (r : ℝ) (σ : Fin d → Cn n → Cn m), IsSheets X π D z r σ →
      ∀ i, DifferentiableOn ℂ (fun x ↦ h (σ i x)) (ball z r)) {C : ℝ} {c : ℕ}
    (hg : ∀ y ∈ goodPart X π D, ‖h y‖ ≤ C * (1 + ‖y‖) ^ c) :
    ∃ q : ℕ → MvPolynomial (Fin n) ℂ,
      ∀ (z : Cn n) (r : ℝ) (σ : Fin d → Cn n → Cn m), IsSheets X π D z r σ →
        ∀ x ∈ ball z r, ∀ t : ℂ,
          ∏ i, (t - h (σ i x)) = ∑ j ∈ Finset.range (d + 1), polyEval (q j) x * t ^ j := by
  choose! r σ hσ using hX.exists_isSheets
  let Q (x : Cn n) : ℂ[X] := ∏ i, (Polynomial.X - Polynomial.C (h (σ x i x)))
  have hb {x} (hx : polyEval D x ≠ 0) : x ∈ ball x (r x) := mem_ball_self (hσ x hx).pos
  have hQ {z r'} {σ' : Fin d → Cn n → Cn m} (hσ' : IsSheets X π D z r' σ') {x}
      (hx : x ∈ ball z r') : Q x = ∏ i, (Polynomial.X - Polynomial.C (h (σ' i x))) :=
    (hσ x (hσ'.ne_zero x hx)).prod_eq_prod hσ' (hb (hσ'.ne_zero x hx)) hx
      fun y ↦ Polynomial.X - Polynomial.C (h y)
  have hdeg (x) : (Q x).natDegree < d + 1 := by
    rw [Nat.lt_succ_iff]
    have h1 := (natDegree_finsetProd_X_sub_C_eq_card Finset.univ fun i ↦ h (σ x i x)).le
    rwa [Finset.card_univ, Fintype.card_fin] at h1
  obtain ⟨A, hA, hhA⟩ := hX.exists_norm_comp_sheet_le hg
  have h1 (j) : ∃ q : MvPolynomial (Fin n) ℂ,
      ∀ x, polyEval D x ≠ 0 → (Q x).coeff j = polyEval q x := by
    refine exists_polyEval_eq_of_growth hX.ne_zero (C := (1 + A) ^ d) (c := c * d)
      (fun x hx ↦ ?_) fun x hx ↦ ?_
    · have h2 := differentiableOn_coeff_prod Finset.univ (hh _ _ _ (hσ x hx)) j
      refine ((h2.differentiableAt (isOpen_ball.mem_nhds (hb hx))).congr_of_eventuallyEq ?_
        ).differentiableWithinAt
      filter_upwards [isOpen_ball.mem_nhds (hb hx)] with x' hx'
      rw [hQ (hσ x hx) hx']
    · refine (norm_coeff_prod_le Finset.univ (by positivity)
        (fun i ↦ hhA _ _ _ (hσ x hx) i x (hb hx)) j).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, pow_mul, ← mul_pow]
      have h7 : 1 ≤ (1 + ‖x‖) ^ c := one_le_pow₀ (by linarith [norm_nonneg x])
      gcongr
      nlinarith
  choose q hq using h1
  refine ⟨q, fun z r' σ' hσ' x hx t ↦ ?_⟩
  have h2 : ∏ i, (t - h (σ' i x)) = (Q x).eval t := by rw [hQ hσ' hx, eval_prod]; simp
  rw [h2, eval_eq_sum_range' (hdeg x)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hq j x (hσ'.ne_zero x hx)]

end Pluripotential
