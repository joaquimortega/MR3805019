/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Analytic.Inverse

/-!
# Analyticity of smooth functions with a polynomial relation: one variable

A smooth function `h` of one variable with `Q(x, h x) = 0`, where `Q` satisfies a Bezout identity
`A Q + B ∂_y Q = D(x)` with `D ≠ 0`, is analytic. See `blueprint/M07_Geometry.md`.
-/

open Set Filter Topology Polynomial Asymptotics
open scoped ContDiff Polynomial

@[expose] public section

namespace RealSampling

/-- A polynomial in two variables is analytic. -/
theorem analyticAt_evalEval (P : ℝ[X][X]) (z : ℝ × ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ P.evalEval p.1 p.2) z := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [evalEval_add] using hp.fun_add hq
  | monomial n c =>
    simp only [← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_pow, evalEval_X, evalEval_C]
    exact ((analyticAt_fst (𝕜 := ℝ)).aeval_polynomial c).fun_mul (analyticAt_snd.fun_pow n)

/-- A polynomial in two variables composed with smooth functions is smooth. -/
theorem ContDiffOn.evalEval_polynomial (P : ℝ[X][X]) {u v : ℝ → ℝ} {s : Set ℝ} {n : ℕ∞ω}
    (hu : ContDiffOn ℝ n u s) (hv : ContDiffOn ℝ n v s) :
    ContDiffOn ℝ n (fun x ↦ P.evalEval (u x) (v x)) s := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [evalEval_add] using hp.add hq
  | monomial k c =>
    simp only [← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_pow, evalEval_X, evalEval_C]
    have hc : ContDiff ℝ n (fun t : ℝ ↦ c.eval t) := by
      simpa only [coe_aeval_eq_eval] using c.contDiff_aeval (𝕜 := ℝ) n
    exact (hc.comp_contDiffOn hu).mul (hv.pow k)

/-- A polynomial in two variables is locally Lipschitz in the second one. -/
theorem isBigO_evalEval_sub (P : ℝ[X][X]) {u v : ℝ → ℝ} {a y : ℝ} (hu : Tendsto u (𝓝 a) (𝓝 y))
    (hv : Tendsto v (𝓝 a) (𝓝 y)) :
    (fun x ↦ P.evalEval x (u x) - P.evalEval x (v x)) =O[𝓝 a] fun x ↦ u x - v x := by
  have h := (analyticAt_evalEval P (a, y)).hasStrictFDerivAt.isBigO_sub
  have ht : Tendsto (fun x ↦ ((x, u x), (x, v x))) (𝓝 a) (𝓝 ((a, y), (a, y))) :=
    (tendsto_id.prodMk_nhds hu).prodMk_nhds (tendsto_id.prodMk_nhds hv)
  refine (h.comp_tendsto ht).trans (isBigO_of_le _ fun x ↦ ?_)
  simp [Prod.norm_def]

/-- A polynomial that vanishes to order `m` at `a`, as a function, is divisible by
`(X - a) ^ m`. -/
theorem X_sub_C_pow_dvd_of_isBigO {p : ℝ[X]} {a : ℝ} {m : ℕ}
    (h : (fun x ↦ p.eval x) =O[𝓝[≠] a] fun x ↦ (x - a) ^ m) : (X - C a) ^ m ∣ p := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact dvd_zero _
  obtain ⟨q, hpq, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  set k := p.rootMultiplicity a
  rcases le_or_gt m k with hmk | hkm
  · exact (pow_dvd_pow _ hmk).trans ⟨q, hpq⟩
  refine absurd (dvd_iff_isRoot.2 ?_) hq
  have hne : ∀ᶠ x in 𝓝[≠] a, x - a ≠ 0 :=
    eventually_nhdsWithin_of_forall fun x hx ↦ sub_ne_zero.2 hx
  have hq0 : (fun x ↦ q.eval x) =O[𝓝[≠] a] fun x ↦ (x - a) ^ (m - k) := by
    have h' := h.mul (isBigO_refl (fun x ↦ ((x - a) ^ k)⁻¹) (𝓝[≠] a))
    refine h'.congr' (hne.mono fun x hx ↦ ?_) (hne.mono fun x hx ↦ ?_)
    · have := pow_ne_zero k hx
      simp only [hpq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      field_simp
    · exact (pow_sub₀ _ hx hkm.le).symm
  have h0 : Tendsto (fun x ↦ (x - a) ^ (m - k)) (𝓝[≠] a) (𝓝 0) := by
    have : Tendsto (fun x ↦ (x - a) ^ (m - k)) (𝓝 a) (𝓝 ((a - a) ^ (m - k))) :=
      (tendsto_id.sub_const a).pow _
    rw [sub_self, zero_pow (Nat.sub_ne_zero_of_lt hkm)] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (q.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hq0.trans_tendsto h0)

/-- A smooth function that divides a nonzero polynomial, with a continuous cofactor, has finite
order at each point. -/
theorem exists_order_of_mul_eq_eval {g b : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {a : ℝ}
    (ha : a ∈ U) (hg : ContDiffOn ℝ ∞ g U) (hb : ContinuousAt b a) {D : ℝ[X]} (hD : D ≠ 0)
    (heq : ∀ x ∈ U, b x * g x = D.eval x) :
    ∃ r : ℕ, ∃ c ≠ (0 : ℝ), Tendsto (fun x ↦ g x / (x - a) ^ r) (𝓝[≠] a) (𝓝 c) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU a ha
  set s := Metric.ball a ε
  have has : a ∈ s := Metric.mem_ball_self hε
  have htaylor : ∀ n : ℕ,
      (fun x ↦ g x - taylorWithinEval g n s a x) =o[𝓝[≠] a] fun x ↦ (x - a) ^ n := by
    intro n
    have := taylor_isLittleO (n := n) (convex_ball a ε) has
      ((hg.mono hεU).of_le (WithTop.coe_le_coe.2 le_top))
    rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds a hε)] at this
    exact this.mono nhdsWithin_le_nhds
  have hne : ∀ᶠ x in 𝓝[≠] a, x - a ≠ 0 :=
    eventually_nhdsWithin_of_forall fun x hx ↦ sub_ne_zero.2 hx
  by_cases hex : ∃ r, iteratedDerivWithin r g s a ≠ 0
  · classical
    set r := Nat.find hex
    have hr : iteratedDerivWithin r g s a ≠ 0 := Nat.find_spec hex
    have hlow : ∀ k < r, iteratedDerivWithin k g s a = 0 := fun k hk ↦
      not_not.1 (Nat.find_min hex hk)
    refine ⟨r, (r.factorial : ℝ)⁻¹ * iteratedDerivWithin r g s a,
      mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.2 r.factorial_ne_zero)) hr, ?_⟩
    have hT : ∀ x, taylorWithinEval g r s a x =
        (r.factorial : ℝ)⁻¹ * iteratedDerivWithin r g s a * (x - a) ^ r := by
      intro x
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
        smul_eq_mul, mul_right_comm]
      intro k hk
      rw [hlow k (Finset.mem_range.1 hk), smul_zero]
    have := (htaylor r).tendsto_div_nhds_zero.add_const
      ((r.factorial : ℝ)⁻¹ * iteratedDerivWithin r g s a)
    rw [zero_add] at this
    refine this.congr' (hne.mono fun x hx ↦ ?_)
    have := pow_ne_zero r hx
    rw [hT]
    field_simp
    ring
  · push Not at hex
    exfalso
    set m := D.rootMultiplicity a + 1
    have hgm : g =O[𝓝[≠] a] fun x ↦ (x - a) ^ m := by
      refine (htaylor m).isBigO.congr_left fun x ↦ ?_
      rw [taylor_within_apply, Finset.sum_eq_zero fun k _ ↦ by rw [hex k, smul_zero], sub_zero]
    have hDm : (fun x ↦ D.eval x) =O[𝓝[≠] a] fun x ↦ (x - a) ^ m := by
      have hb1 : b =O[𝓝[≠] a] fun _ ↦ (1 : ℝ) :=
        (hb.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
      refine (hb1.mul hgm).congr' ?_ (Eventually.of_forall fun x ↦ one_mul _)
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds ha)] with x hx using heq x hx
    have := (le_rootMultiplicity_iff hD).2 (X_sub_C_pow_dvd_of_isBigO hDm)
    omega

/-- **The one-variable case**: a smooth function with `Q(x, h x) = 0`, where `Q` satisfies a
Bezout identity `A Q + B ∂_y Q = D(x)` with `D ≠ 0`, is analytic. -/
theorem analyticAt_of_bezout {h : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {a : ℝ} (ha : a ∈ U)
    (hh : ContDiffOn ℝ ∞ h U) {Q A B : ℝ[X][X]} {D : ℝ[X]} (hD : D ≠ 0)
    (hbez : A * Q + B * derivative Q = C D) (hrel : ∀ x ∈ U, Q.evalEval x (h x) = 0) :
    AnalyticAt ℝ h a := by
  have hUa : U ∈ 𝓝 a := hU.mem_nhds ha
  have hhc : ContinuousAt h a := hh.continuousOn.continuousAt hUa
  have hne : ∀ᶠ x in 𝓝[≠] a, x - a ≠ 0 :=
    eventually_nhdsWithin_of_forall fun x hx ↦ sub_ne_zero.2 hx
  set g : ℝ → ℝ := fun x ↦ (derivative Q).evalEval x (h x)
  have hg : ContDiffOn ℝ ∞ g U := ContDiffOn.evalEval_polynomial _ contDiffOn_id hh
  obtain ⟨r, c, hc, hlim⟩ := exists_order_of_mul_eq_eval (b := fun x ↦ B.evalEval x (h x)) hU ha
    hg ((ContDiffOn.evalEval_polynomial B contDiffOn_id hh).continuousOn.continuousAt hUa) hD
    fun x hx ↦ by
      have := congrArg (evalEval x (h x)) hbez
      rwa [evalEval_add, evalEval_mul, evalEval_mul, hrel x hx, mul_zero, zero_add,
        evalEval_C] at this
  -- the Taylor polynomial of `h` of degree `2r + 1`
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU a ha
  set s := Metric.ball a ε
  have has : a ∈ s := Metric.mem_ball_self hε
  set T : ℝ[X] := ∑ k ∈ Finset.range (2 * r + 1 + 1),
    C ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k h s a) * (X - C a) ^ k with hTdef
  have hT : ∀ x, T.eval x = taylorWithinEval h (2 * r + 1) s a x := by
    intro x
    rw [taylor_within_apply, hTdef, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, smul_eq_mul]
    ring
  have hTa : T.eval a = h a := by rw [hT, taylorWithinEval_self]
  have hhT : (fun x ↦ h x - T.eval x) =O[𝓝 a] fun x ↦ (x - a) ^ (2 * r + 2) := by
    have h1 := taylor_isLittleO (n := 2 * r + 2) (convex_ball a ε) has
      ((hh.mono hεU).of_le (WithTop.coe_le_coe.2 le_top))
    rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds a hε)] at h1
    have h2 := h1.isBigO.add ((isBigO_refl (fun x : ℝ ↦ (x - a) ^ (2 * r + 2)) (𝓝 a)
      ).const_mul_left ((((2 * r + 1 + 1 : ℝ) * (2 * r + 1).factorial)⁻¹) *
        iteratedDerivWithin (2 * r + 2) h s a))
    refine h2.congr_left fun x ↦ ?_
    rw [hT, show 2 * r + 2 = 2 * r + 1 + 1 by ring, taylorWithinEval_succ, smul_eq_mul]
    push_cast
    ring
  have hTc : Tendsto (fun x ↦ T.eval x) (𝓝 a) (𝓝 (h a)) := hTa ▸ T.continuous.tendsto a
  have hbig : ∀ P : ℝ[X][X], (fun x ↦ P.evalEval x (T.eval x) - P.evalEval x (h x))
      =O[𝓝 a] fun x ↦ (x - a) ^ (2 * r + 2) := fun P ↦
    (isBigO_evalEval_sub P hTc hhc.tendsto).trans
      (hhT.neg_left.congr_left fun x ↦ neg_sub _ _)
  have hcomp : ∀ (P : ℝ[X][X]) (x : ℝ), (P.eval T).eval x = P.evalEval x (T.eval x) := by
    intro P x
    rw [← coe_evalRingHom, ← eval₂_hom, ← eval_map, coe_evalRingHom, map_evalRingHom_eval]
  -- `Q(x, T x)` vanishes to order `2r + 2`
  obtain ⟨a₁, ha₁⟩ : (X - C a) ^ (2 * r + 2) ∣ Q.eval T := by
    refine X_sub_C_pow_dvd_of_isBigO (IsBigO.mono ?_ nhdsWithin_le_nhds)
    refine (hbig Q).congr' ?_ EventuallyEq.rfl
    filter_upwards [hUa] with x hx
    rw [hcomp, hrel x hx, sub_zero]
  -- `∂_y Q(x, T x)` vanishes to order exactly `r`
  have hlim' : Tendsto (fun x ↦ ((derivative Q).eval T).eval x / (x - a) ^ r)
      (𝓝[≠] a) (𝓝 c) := by
    have h0 : Tendsto (fun x ↦ (x - a) ^ (r + 2)) (𝓝[≠] a) (𝓝 0) := by
      have : Tendsto (fun x ↦ (x - a) ^ (r + 2)) (𝓝 a) (𝓝 ((a - a) ^ (r + 2))) :=
        (tendsto_id.sub_const a).pow _
      rw [sub_self, zero_pow (by omega)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 : (fun x ↦ ((derivative Q).evalEval x (T.eval x) - g x) / (x - a) ^ r)
        =O[𝓝[≠] a] fun x ↦ (x - a) ^ (r + 2) := by
      refine (((hbig (derivative Q)).mono nhdsWithin_le_nhds).mul
        (isBigO_refl (fun x ↦ ((x - a) ^ r)⁻¹) (𝓝[≠] a))).congr'
        (Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm) (hne.mono fun x hx ↦ ?_)
      have := pow_ne_zero r hx
      field_simp
      ring
    have := (h1.trans_tendsto h0).add hlim
    rw [zero_add] at this
    refine this.congr fun x ↦ ?_
    rw [hcomp]
    ring
  obtain ⟨b, hb⟩ : (X - C a) ^ r ∣ (derivative Q).eval T := by
    refine X_sub_C_pow_dvd_of_isBigO ?_
    refine ((hlim'.isBigO_one ℝ).mul (isBigO_refl (fun x ↦ (x - a) ^ r) (𝓝[≠] a))).congr'
      (hne.mono fun x hx ↦ ?_) (Eventually.of_forall fun x ↦ one_mul _)
    exact div_mul_cancel₀ _ (pow_ne_zero r hx)
  have hba : b.eval a = c := by
    refine tendsto_nhds_unique (b.continuous.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {a}ᶜ))) (hlim'.congr' (hne.mono fun x hx ↦ ?_))
    have := pow_ne_zero r hx
    simp only [hb, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    field_simp
  -- expansion of `Q(x, T + (x - a) ^ (r + 1) v)`
  obtain ⟨k, hk⟩ := (Q.map C).binom_expansion (C T) (C ((X - C a) ^ (r + 1)) * X)
  have hexp : ∀ x v : ℝ, Q.evalEval x (T.eval x + (x - a) ^ (r + 1) * v) =
      (x - a) ^ (2 * r + 1) * ((x - a) * a₁.eval x + b.eval x * v
        + (x - a) * v ^ 2 * k.evalEval x v) := by
    intro x v
    have hmap : ∀ P : ℝ[X][X], (P.map C).eval (C T) = C (P.eval T) := fun P ↦ by
      rw [eval_map, eval₂_hom]
    have hL : ((Q.map C).eval (C T + C ((X - C a) ^ (r + 1)) * X)).evalEval x v =
        Q.evalEval x (T.eval x + (x - a) ^ (r + 1) * v) := by
      rw [eval_map, ← coe_evalEvalRingHom, hom_eval₂]
      have : (evalEvalRingHom x v).comp C = evalRingHom x :=
        RingHom.ext fun p ↦ by simp
      rw [this, ← eval_map, map_evalRingHom_eval]
      simp
    rw [← hL, hk, derivative_map, hmap, hmap, ha₁, hb]
    simp only [evalEval_add, evalEval_mul, evalEval_pow, evalEval_C, evalEval_X, eval_mul,
      eval_pow, eval_sub, eval_X, eval_C]
    ring
  set Φ : ℝ × ℝ → ℝ := fun p ↦ (p.1 - a) * a₁.eval p.1 + b.eval p.1 * p.2
    + (p.1 - a) * p.2 ^ 2 * k.evalEval p.1 p.2 with hΦdef
  have hΦ : AnalyticAt ℝ Φ (a, 0) := by
    have h1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.1 - a) (a, 0) :=
      analyticAt_fst.fun_sub analyticAt_const
    exact ((h1.fun_mul (analyticAt_fst.aeval_polynomial a₁)).fun_add
      ((analyticAt_fst.aeval_polynomial b).fun_mul analyticAt_snd)).fun_add
      ((h1.fun_mul (analyticAt_snd.fun_pow 2)).fun_mul (analyticAt_evalEval k _))
  have hΦ0 : Φ (a, 0) = 0 := by simp [Φ]
  have hΦv : deriv (fun v ↦ Φ (a, v)) 0 ≠ 0 := by
    have : (fun v ↦ Φ (a, v)) = fun v ↦ c * v := by
      funext v
      simp [Φ, hba]
    rw [this, deriv_const_mul_field, deriv_id'', mul_one]
    exact hc
  obtain ⟨G, hG, hG0, -, hiff⟩ := hΦ.exists_analyticAt_eventually_eq_zero_iff hΦ0 hΦv
  set v : ℝ → ℝ := fun x ↦ (h x - T.eval x) / (x - a) ^ (r + 1) with hvdef
  have hhv : ∀ x, x ≠ a → h x = T.eval x + (x - a) ^ (r + 1) * v x := by
    intro x hx
    have := pow_ne_zero (r + 1) (sub_ne_zero.2 hx)
    simp only [hvdef]
    field_simp
    ring
  have hv0 : Tendsto v (𝓝 a) (𝓝 0) := by
    have h0 : Tendsto (fun x ↦ (x - a) ^ (r + 1)) (𝓝 a) (𝓝 0) := by
      have : Tendsto (fun x ↦ (x - a) ^ (r + 1)) (𝓝 a) (𝓝 ((a - a) ^ (r + 1))) :=
        (tendsto_id.sub_const a).pow _
      rwa [sub_self, zero_pow (by omega)] at this
    refine IsBigO.trans_tendsto ?_ h0
    refine (hhT.mul (isBigO_refl (fun x ↦ ((x - a) ^ (r + 1))⁻¹) (𝓝 a))).congr'
      (Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm) (Eventually.of_forall fun x ↦ ?_)
    rcases eq_or_ne x a with rfl | hx
    · simp
    have := pow_ne_zero (r + 1) (sub_ne_zero.2 hx)
    field_simp
    ring
  have hΦv0 : ∀ᶠ x in 𝓝 a, Φ (x, v x) = 0 := by
    filter_upwards [hUa] with x hx
    rcases eq_or_ne x a with rfl | hxa
    · simp [Φ, v]
    have := hexp x (v x)
    rw [← hhv x hxa, hrel x hx] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.2 hxa))
  have hGv : ∀ᶠ x in 𝓝 a, G x = v x := by
    filter_upwards [(tendsto_id.prodMk_nhds hv0).eventually hiff, hΦv0] with x hx h0
    exact hx.1 h0
  have hfin : AnalyticAt ℝ (fun x ↦ T.eval x + (x - a) ^ (r + 1) * G x) a :=
    (analyticAt_id.aeval_polynomial T).fun_add
      (((analyticAt_id.fun_sub analyticAt_const).fun_pow _).fun_mul hG)
  refine hfin.congr ?_
  filter_upwards [hGv] with x hx
  rcases eq_or_ne x a with rfl | hxa
  · simp [hTa]
  rw [hx, ← hhv x hxa]

end RealSampling
