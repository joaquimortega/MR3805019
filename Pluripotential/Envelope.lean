/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Hessian
import AnalysisToolkit.CirclePolynomials.Basic
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Analysis.Complex.JensenFormula

/-!
# Polynomial envelopes

The envelope `polyEnvelope S φ` is the supremum of `log ‖p z‖² / m` over the competitors: the
polynomials `p` of degree at most `m ≥ 1` with `‖p‖² ≤ e^{mφ}` on `S`. Contents:

* restriction of polynomials to complex lines and translations of polynomials, and the
  Bernstein–Walsh inequality on a disc;
* under `HasGrowthBound S φ`, a bound of all competitors by `e^{m (log (1 + ‖z‖²) + C)}`: the
  envelope is finite, has logarithmic growth, and bounds polynomials (`‖p‖² ≤ M e^{mP}`);
* a continuous envelope has the sub-mean value property on complex lines (by Jensen's formula),
  and for compact `S` is uniformly continuous and at least `log (1 + ‖z‖²) - C`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

/-- The logarithmic weight `log (1 + ‖z‖²)` is nonnegative. -/
theorem logWeight_nonneg (z : Cn n) : 0 ≤ logWeight z :=
  Real.log_nonneg (by nlinarith [sq_nonneg ‖z‖])

/-- Logarithmic growth of order `L` implies logarithmic growth of any larger order. -/
theorem HasLogGrowth.mono {L L' : ℝ} {u : Cn n → ℝ} (h : HasLogGrowth L u) (hL : L ≤ L') :
    HasLogGrowth L' u := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun z ↦ (hC z).trans ?_⟩
  have := logWeight_nonneg z
  gcongr

/-- The restriction of a polynomial of degree at most `m` to a complex line is a polynomial of one
variable of degree at most `m`. -/
theorem exists_polynomial_line {p : MvPolynomial (Fin n) ℂ} {m : ℕ} (hp : p.totalDegree ≤ m)
    (a w : Cn n) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ m ∧ ∀ ζ : ℂ, q.eval ζ = polyEval p (a + ζ • w) := by
  refine ⟨MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (w i) * Polynomial.X) p,
    ?_, fun ζ ↦ ?_⟩
  · refine (MvPolynomial.aeval_natDegree_le p hp _ fun i ↦ ?_).trans_eq (mul_one m)
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  · change Polynomial.aeval ζ (MvPolynomial.aeval _ p) = _
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval, polyEval]
    congr 2
    funext i
    simp [mul_comm ζ]

/-- The translates of a polynomial of degree at most `m` are polynomials of degree at most `m`. -/
theorem exists_translate {p : MvPolynomial (Fin n) ℂ} {m : ℕ} (hp : p.totalDegree ≤ m) (h : Cn n) :
    ∃ p' : MvPolynomial (Fin n) ℂ, p'.totalDegree ≤ m ∧
      ∀ z, polyEval p' z = polyEval p (z + h) := by
  refine ⟨MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (h i)) p,
    (MvPolynomial.totalDegree_aeval_le (D := 1) p fun i _ ↦ ?_).trans (by rwa [mul_one]),
    fun z ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    rw [MvPolynomial.totalDegree_X]
  · change MvPolynomial.aeval (fun i ↦ z i) (MvPolynomial.aeval _ p) = _
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval, polyEval]
    congr 2
    funext i
    simp

/-- A polynomial of degree at most `d` which is at most `M` on the unit circle. -/
theorem norm_eval_le_of_norm_le_circle {q : Polynomial ℂ} {d : ℕ} (hd : q.natDegree ≤ d) {M : ℝ}
    (hM : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖q.eval ζ‖ ≤ M) (ζ : ℂ) : ‖q.eval ζ‖ ≤ M * max 1 ‖ζ‖ ^ d := by
  have hc : ∀ w : Circle, ‖q.eval (w : ℂ)‖ ≤ M := fun w ↦ hM _ w.norm_coe
  rcases le_total ‖ζ‖ 1 with h | h
  · simpa [max_eq_left h] using AnalysisToolkit.norm_eval_le_of_forall_circle hc h
  · simpa [max_eq_right h] using AnalysisToolkit.norm_eval_le_mul_pow_of_forall_circle hd hc h

/-- The competitors have logarithmic growth, with the constant given by a bound on a ball. -/
theorem sq_norm_polyEval_le {p : MvPolynomial (Fin n) ℂ} {m : ℕ} (hp : p.totalDegree ≤ m) {a : Cn n}
    {r B : ℝ} (hr : 0 < r) (h : ∀ z ∈ closedBall a r, ‖polyEval p z‖ ^ 2 ≤ Real.exp (m * B))
    (z : Cn n) :
    ‖polyEval p z‖ ^ 2 ≤ Real.exp (m * (B + 2 * Real.log (max 1 (‖z - a‖ / r)))) := by
  rcases le_or_gt ‖z - a‖ r with hz | hz
  · rw [max_eq_left ((div_le_one hr).2 hz), Real.log_one, mul_zero, add_zero]
    exact h z (mem_closedBall_iff_norm.2 hz)
  set s : ℝ := ‖z - a‖ / r with hs
  have hs1 : 1 < s := (one_lt_div hr).2 hz
  have hs0 : 0 < s := one_pos.trans hs1
  set w : Cn n := (s : ℂ)⁻¹ • (z - a) with hw
  have hwr : ‖w‖ = r := by
    have : ‖z - a‖ ≠ 0 := (hr.trans hz).ne'
    rw [hw, norm_smul, norm_inv, Complex.norm_of_nonneg hs0.le, hs]
    field_simp
  obtain ⟨q, hq, hqe⟩ := exists_polynomial_line hp a w
  have hsq : ∀ x : ℝ, Real.exp (m * x / 2) ^ 2 = Real.exp (m * x) := fun x ↦ by
    rw [sq, ← Real.exp_add, add_halves]
  have hM : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖q.eval ζ‖ ≤ Real.exp (m * B / 2) := by
    intro ζ hζ
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_nonneg _) two_ne_zero, hsq, hqe]
    refine h _ (mem_closedBall_iff_norm.2 ?_)
    rw [add_sub_cancel_left, norm_smul, hζ, one_mul, hwr]
  have hz' : q.eval (s : ℂ) = polyEval p z := by
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    rw [hqe, hw, smul_inv_smul₀ hsc, add_sub_cancel]
  have key := norm_eval_le_of_norm_le_circle hq hM (s : ℂ)
  rw [hz', Complex.norm_of_nonneg hs0.le, max_eq_right hs1.le] at key
  rw [max_eq_right hs1.le]
  refine (pow_le_pow_left₀ (norm_nonneg _) key 2).trans_eq ?_
  rw [mul_pow, hsq, mul_add, Real.exp_add]
  congr 1
  rw [show (m : ℝ) * (2 * Real.log s) = ((m * 2 : ℕ) : ℝ) * Real.log s by push_cast; ring,
    Real.exp_natCast_mul, Real.exp_log hs0, pow_mul]

/-- The uniform bound of the competitors that makes the envelope finite. Without it the supremum in
`polyEnvelope` can be infinite, and then its value in Lean is `0`. -/
@[expose] def HasGrowthBound (S : Set (Cn n)) (φ : Cn n → ℝ) : Prop :=
  ∃ C : ℝ, ∀ m p, IsCompetitor S φ m p → ∀ z, ‖polyEval p z‖ ^ 2 ≤ Real.exp (m * (logWeight z + C))

/-- If `log x / m ≤ B` with `x > 0` and `m ≥ 1`, then `x ≤ e^{mB}`. -/
private theorem sq_norm_le_exp_of_log_div_le {x B : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m)
    (h : Real.log x / m ≤ B) : x ≤ Real.exp (m * B) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀' hm'] at h
  exact (Real.log_le_iff_le_exp hx).1 h

/-- Under `HasGrowthBound` the set whose supremum is the envelope is bounded above. -/
private theorem bddAbove_polyEnvelope {S : Set (Cn n)} {φ : Cn n → ℝ} (h : HasGrowthBound S φ)
    (z : Cn n) : BddAbove {t | ∃ m p, IsCompetitor S φ m p ∧ polyEval p z ≠ 0 ∧
      t = Real.log (‖polyEval p z‖ ^ 2) / m} := by
  obtain ⟨C, hC⟩ := h
  refine ⟨logWeight z + C, ?_⟩
  rintro t ⟨m, p, hp, hz, rfl⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hp.one_le
  rw [div_le_iff₀' hm', Real.log_le_iff_le_exp (by positivity)]
  exact hC m p hp z

/-- The constant `e^{b/2}` is a competitor if `b ≤ φ` on `S`. -/
private theorem isCompetitor_const {S : Set (Cn n)} {φ : Cn n → ℝ} {b : ℝ}
    (hb : ∀ w ∈ S, b ≤ φ w) :
    IsCompetitor S φ 1 (MvPolynomial.C (Real.exp (b / 2) : ℂ)) := by
  refine ⟨le_rfl, by simp, fun w hw ↦ ?_⟩
  rw [polyEval, MvPolynomial.eval_C, Complex.norm_of_nonneg (Real.exp_nonneg _), sq,
    ← Real.exp_add, add_halves, Nat.cast_one, one_mul]
  exact Real.exp_le_exp.2 (hb w hw)

/-- The set whose supremum is the envelope contains every lower bound `b` of `φ` on `S`. -/
private theorem mem_polyEnvelope_const {S : Set (Cn n)} {φ : Cn n → ℝ} {b : ℝ}
    (hb : ∀ w ∈ S, b ≤ φ w) (z : Cn n) :
    b ∈ {t | ∃ m p, IsCompetitor S φ m p ∧ polyEval p z ≠ 0 ∧
      t = Real.log (‖polyEval p z‖ ^ 2) / m} := by
  refine ⟨1, _, isCompetitor_const hb, ?_, ?_⟩
  · rw [polyEval, MvPolynomial.eval_C]
    exact_mod_cast (Real.exp_pos _).ne'
  · rw [polyEval, MvPolynomial.eval_C, Complex.norm_of_nonneg (Real.exp_nonneg _), sq,
      ← Real.exp_add, add_halves, Real.log_exp, Nat.cast_one, div_one]

/-- Every competitor satisfies `‖p‖² ≤ e^{mP}`, where `P` is the envelope. -/
theorem IsCompetitor.sq_norm_le_exp {S : Set (Cn n)} {φ : Cn n → ℝ} (h : HasGrowthBound S φ)
    {m : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : IsCompetitor S φ m p) (z : Cn n) :
    ‖polyEval p z‖ ^ 2 ≤ Real.exp (m * polyEnvelope S φ z) := by
  rcases eq_or_ne (polyEval p z) 0 with h0 | h0
  · rw [h0, norm_zero, zero_pow two_ne_zero]
    exact Real.exp_nonneg _
  exact sq_norm_le_exp_of_log_div_le (by positivity) hp.one_le
    (le_csSup (bddAbove_polyEnvelope h z) ⟨m, p, hp, h0, rfl⟩)

/-- To bound the envelope it is enough to bound the competitors. -/
theorem polyEnvelope_le {S : Set (Cn n)} {φ : Cn n → ℝ} (hφ : BddBelow (φ '' S)) {z : Cn n} {B : ℝ}
    (h : ∀ m p, IsCompetitor S φ m p → ‖polyEval p z‖ ^ 2 ≤ Real.exp (m * B)) :
    polyEnvelope S φ z ≤ B := by
  obtain ⟨b, hb⟩ := hφ
  refine csSup_le ⟨b, mem_polyEnvelope_const (fun w hw ↦ hb (mem_image_of_mem φ hw)) z⟩ ?_
  rintro t ⟨m, p, hp, h0, rfl⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hp.one_le
  rw [div_le_iff₀' hm', Real.log_le_iff_le_exp (by positivity)]
  exact h m p hp

/-- On `S` the envelope is at most `φ`. -/
theorem polyEnvelope_le_of_mem {S : Set (Cn n)} {φ : Cn n → ℝ} (hφ : BddBelow (φ '' S)) {z : Cn n}
    (hz : z ∈ S) : polyEnvelope S φ z ≤ φ z :=
  polyEnvelope_le hφ fun _ _ hp ↦ hp.sq_norm_le z hz

/-- A lower bound of `φ` on `S` is a lower bound of the envelope. -/
theorem le_polyEnvelope {S : Set (Cn n)} {φ : Cn n → ℝ} (h : HasGrowthBound S φ) {b : ℝ}
    (hb : ∀ w ∈ S, b ≤ φ w) (z : Cn n) : b ≤ polyEnvelope S φ z :=
  le_csSup (bddAbove_polyEnvelope h z) (mem_polyEnvelope_const hb z)

/-- Under `HasGrowthBound` the envelope has logarithmic growth of order one. -/
theorem HasGrowthBound.hasLogGrowth {S : Set (Cn n)} {φ : Cn n → ℝ} (h : HasGrowthBound S φ)
    (hφ : BddBelow (φ '' S)) : HasLogGrowth 1 (polyEnvelope S φ) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun z ↦ ?_⟩
  rw [one_mul]
  exact polyEnvelope_le hφ fun m p hp ↦ hC m p hp z

/-- An inequality between polynomial bounds: if `|p|² ≤ e^{mφ}` on `S`, up to a constant that does
not depend on `m`, then `|p|² ≤ M e^{m P}`. -/
theorem sq_norm_le_mul_exp_polyEnvelope {S : Set (Cn n)} {φ : Cn n → ℝ} (h : HasGrowthBound S φ)
    {m : ℕ} (hm : 1 ≤ m) {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ m) {M : ℝ}
    (hM : 0 ≤ M)
    (hS : ∀ w ∈ S, ‖polyEval p w‖ ^ 2 ≤ M * Real.exp (m * φ w)) (z : Cn n) :
    ‖polyEval p z‖ ^ 2 ≤ M * Real.exp (m * polyEnvelope S φ z) := by
  have heval : ∀ (c : ℝ) (w : Cn n),
      ‖polyEval (MvPolynomial.C (c : ℂ) * p) w‖ ^ 2 = c ^ 2 * ‖polyEval p w‖ ^ 2 := by
    intro c w
    rw [polyEval, map_mul, MvPolynomial.eval_C, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, ← polyEval]
  have hdeg : ∀ c : ℂ, (MvPolynomial.C c * p).totalDegree ≤ m := fun c ↦
    (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hp)
  rcases hM.eq_or_lt with rfl | hM0
  · rw [zero_mul]
    by_contra! hz
    obtain ⟨C, hC⟩ := h
    set E := Real.exp (m * (logWeight z + C))
    set c : ℝ := Real.sqrt ((E + 1) / ‖polyEval p z‖ ^ 2) with hc
    have hcomp : IsCompetitor S φ m (MvPolynomial.C (c : ℂ) * p) := by
      refine ⟨hm, hdeg _, fun w hw ↦ ?_⟩
      have h0 : ‖polyEval p w‖ ^ 2 = 0 :=
        le_antisymm (by simpa using hS w hw) (sq_nonneg _)
      rw [heval, h0, mul_zero]
      exact Real.exp_nonneg _
    have := hC m _ hcomp z
    rw [heval, hc, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hz.ne'] at this
    exact (lt_add_one E).not_ge this
  · have hinv : (Real.sqrt M)⁻¹ ^ 2 = M⁻¹ := by rw [inv_pow, Real.sq_sqrt hM]
    have hcomp : IsCompetitor S φ m (MvPolynomial.C (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * p) := by
      refine ⟨hm, hdeg _, fun w hw ↦ ?_⟩
      rw [heval, hinv, inv_mul_le_iff₀ hM0]
      exact hS w hw
    have := hcomp.sq_norm_le_exp h z
    rwa [heval, hinv, inv_mul_le_iff₀ hM0] at this

/-- A continuous envelope is at most its mean on every circle of every complex line. -/
theorem isSubmean_polyEnvelope {S : Set (Cn n)} {φ : Cn n → ℝ} (h : HasGrowthBound S φ)
    (hφ : BddBelow (φ '' S)) (hc : Continuous (polyEnvelope S φ)) :
    IsSubmean (polyEnvelope S φ) := by
  intro z w
  set A := (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..2 * Real.pi, polyEnvelope S φ (z + Complex.exp (θ * Complex.I) • w) with hA
  refine polyEnvelope_le hφ fun m p hp ↦ ?_
  rcases eq_or_ne (polyEval p z) 0 with h0 | h0
  · rw [h0, norm_zero, zero_pow two_ne_zero]
    exact Real.exp_nonneg _
  obtain ⟨q, -, hq⟩ := exists_polynomial_line hp.totalDegree_le z w
  have hq0 : q.eval 0 = polyEval p z := by rw [hq, zero_smul, add_zero]
  have hqne : q ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← hq0, Polynomial.eval_zero])
  have han : ∀ s : Set ℂ, AnalyticOnNhd ℂ (fun ζ ↦ q.eval ζ) s := fun s ζ _ ↦
    q.differentiable.analyticAt ζ
  have hJ : Real.log ‖q.eval 0‖ ≤ Real.circleAverage (fun ζ ↦ Real.log ‖q.eval ζ‖) 0 1 :=
    (han _).log_norm_le_circleAverage_log_norm (by rwa [hq0])
  have hint : IntervalIntegrable (fun θ ↦ Real.log ‖q.eval (circleMap 0 1 θ)‖) volume 0
      (2 * Real.pi) := (han _).meromorphicOn.circleIntegrable_log_norm
  have hcont : Continuous fun θ : ℝ ↦ polyEnvelope S φ (z + Complex.exp (θ * Complex.I) • w) :=
    hc.comp (by fun_prop)
  have hzero : ∀ᵐ θ : ℝ, q.eval (circleMap 0 1 θ) ≠ 0 := by
    have hfin : {ζ : ℂ | q.IsRoot ζ}.Countable :=
      (Polynomial.finite_setOfPred_isRoot hqne).countable
    filter_upwards [(hfin.preimage_circleMap 0 one_ne_zero).ae_notMem volume] with θ hθ
    exact hθ
  have hle : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log ‖q.eval (circleMap 0 1 θ)‖ ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        m / 2 * polyEnvelope S φ (z + Complex.exp (θ * Complex.I) • w) := by
    refine intervalIntegral.integral_mono_ae Real.two_pi_pos.le hint
      ((continuous_const.mul hcont).intervalIntegrable _ _) ?_
    filter_upwards [hzero] with θ hθ
    have he : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by simp [circleMap]
    have h1 := hp.sq_norm_le_exp h (z + Complex.exp (θ * Complex.I) • w)
    rw [← hq, ← he] at h1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_exp] at h2
    rw [← he]
    push_cast at h2
    linarith
  rw [intervalIntegral.integral_const_mul] at hle
  have hkey : Real.log ‖polyEval p z‖ ≤ m / 2 * A := by
    rw [← hq0]
    refine hJ.trans ?_
    rw [Real.circleAverage_def, smul_eq_mul, hA, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hpos : 0 < ‖polyEval p z‖ ^ 2 := by positivity
  rw [← Real.log_le_iff_le_exp hpos, Real.log_pow]
  push_cast
  linarith

/-- For a compact set, a continuous envelope is uniformly continuous. -/
theorem uniformContinuous_polyEnvelope {S : Set (Cn n)} (hS : IsCompact S) {φ : Cn n → ℝ}
    (hφ : ContinuousOn φ S) (h : HasGrowthBound S φ) (hc : Continuous (polyEnvelope S φ)) :
    UniformContinuous (polyEnvelope S φ) := by
  have hb : BddBelow (φ '' S) := hS.bddBelow_image hφ
  have key : ∀ ε > 0, ∃ δ > 0, ∀ z v : Cn n, ‖v‖ < δ →
      polyEnvelope S φ (z + v) ≤ polyEnvelope S φ z + ε := by
    intro ε hε
    have hu := hS.uniformContinuousAt_of_continuousAt (polyEnvelope S φ)
      (fun _ _ ↦ hc.continuousAt) (Metric.dist_mem_uniformity hε)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_uniformity_dist.1 hu
    refine ⟨δ, hδ, fun z v hv ↦ polyEnvelope_le hb fun m p hp ↦ ?_⟩
    obtain ⟨p', hp', hpe⟩ := exists_translate hp.totalDegree_le v
    have heval : ∀ x, ‖polyEval (MvPolynomial.C (Real.exp (-(m * ε / 2)) : ℂ) * p') x‖ ^ 2 =
        Real.exp (-(m * ε)) * ‖polyEval p (x + v)‖ ^ 2 := by
      intro x
      rw [← hpe, polyEval, map_mul, MvPolynomial.eval_C, norm_mul,
        Complex.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← polyEval, sq (Real.exp _),
        ← Real.exp_add, ← neg_add, add_halves]
    have hcomp : IsCompetitor S φ m (MvPolynomial.C (Real.exp (-(m * ε / 2)) : ℂ) * p') := by
      refine ⟨hp.one_le, (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hp'),
        fun x hx ↦ ?_⟩
      have hd : dist x (x + v) < δ := by rwa [dist_self_add_right]
      have h1 : dist (polyEnvelope S φ x) (polyEnvelope S φ (x + v)) < ε := hsub hd hx
      have h2 : polyEnvelope S φ (x + v) ≤ φ x + ε := by
        rw [Real.dist_eq] at h1
        have := (abs_lt.1 h1).1
        have := polyEnvelope_le_of_mem hb hx
        linarith
      rw [heval, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_add, ← mul_add,
        add_comm ε]
      exact (hp.sq_norm_le_exp h _).trans (by gcongr)
    have := hcomp.sq_norm_le_exp h z
    rw [heval, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_add, ← mul_add,
      add_comm ε] at this
    exact this
  refine Metric.uniformContinuous_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hk⟩ := key (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  have h1 := hk y (x - y) (by rwa [← dist_eq_norm])
  have h2 := hk x (y - x) (by rwa [← dist_eq_norm, dist_comm])
  rw [add_sub_cancel] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The envelope on a compact set is at least `log (1 + ‖z‖²) - C`: the coordinates, divided by a
constant, are competitors. -/
theorem exists_logWeight_sub_le_polyEnvelope {S : Set (Cn n)} (hS : IsCompact S) {φ : Cn n → ℝ}
    (hφ : BddBelow (φ '' S)) (h : HasGrowthBound S φ) :
    ∃ C : ℝ, ∀ z, logWeight z - C ≤ polyEnvelope S φ z := by
  obtain ⟨b, hb⟩ := hφ
  have hb' : ∀ w ∈ S, b ≤ φ w := fun w hw ↦ hb (mem_image_of_mem φ hw)
  obtain ⟨R, hR, hSR⟩ := hS.isBounded.exists_pos_norm_le
  refine ⟨Real.log (1 + n * R ^ 2) - b, fun z ↦ ?_⟩
  set c : ℝ := Real.exp (b / 2) / R with hc
  have hc0 : 0 ≤ c := by positivity
  have hcR : c ^ 2 * R ^ 2 = Real.exp b := by
    rw [← mul_pow, hc, div_mul_cancel₀ _ hR.ne', sq, ← Real.exp_add, add_halves]
  have heval : ∀ (i : Fin n) (x : Cn n),
      ‖polyEval (MvPolynomial.C (c : ℂ) * MvPolynomial.X i) x‖ ^ 2 = c ^ 2 * ‖x i‖ ^ 2 := by
    intro i x
    rw [polyEval, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, norm_mul,
      Complex.norm_of_nonneg hc0, mul_pow]
  have hcomp : ∀ i : Fin n, IsCompetitor S φ 1 (MvPolynomial.C (c : ℂ) * MvPolynomial.X i) := by
    refine fun i ↦ ⟨le_rfl, (MvPolynomial.totalDegree_mul _ _).trans (by simp), fun x hx ↦ ?_⟩
    rw [heval, Nat.cast_one, one_mul]
    refine le_trans ?_ (Real.exp_le_exp.2 (hb' x hx))
    rw [← hcR]
    gcongr
    exact (PiLp.norm_apply_le x i).trans (hSR x hx)
  have hz : ∀ i : Fin n, ‖z i‖ ^ 2 ≤ R ^ 2 * Real.exp (polyEnvelope S φ z - b) := by
    intro i
    have h1 := (hcomp i).sq_norm_le_exp h z
    rw [heval, Nat.cast_one, one_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) (by positivity : (0 : ℝ) < c ^ 2)
    rw [← mul_assoc, hcR, ← Real.exp_add, add_sub_cancel]
  have h1 : 1 ≤ Real.exp (polyEnvelope S φ z - b) :=
    Real.one_le_exp (sub_nonneg.2 (le_polyEnvelope h hb' z))
  have h2 : 1 + ‖z‖ ^ 2 ≤ (1 + n * R ^ 2) * Real.exp (polyEnvelope S φ z - b) := by
    rw [EuclideanSpace.norm_sq_eq, add_mul, one_mul]
    refine add_le_add h1 ((Finset.sum_le_sum fun i _ ↦ hz i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at h3
  rw [logWeight]
  linarith

end Pluripotential
