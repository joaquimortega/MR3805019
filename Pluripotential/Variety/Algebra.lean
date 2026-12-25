/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Gram
public import Pluripotential.Variety.ChartNull
public import Pluripotential.Variety.CoverDim
public import Pluripotential.Variety.Elimination
public import Pluripotential.Variety.Noether

/-!
# Algebraic sets are branched coverings

An algebraic set of dimension `n` in `ℂᵐ` is a branched covering of `ℂⁿ`: it is enough that it
contains an immersed piece of dimension `n` (`exists_isCover_of_isImmersedIn`), for instance a
regular chart (`exists_isCover`).
The fields of `IsCover` are proved one by one: sections of the projection, control at infinity,
dimensions of the spaces of polynomials (`CoverDim`), null sets in the immersed pieces
(`ChartNull`). See `blueprint/M18_Varieties.md`, section 1, and `blueprint/M19_CompactSmooth.md`,
section 1.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

/-! ### Polynomials on the hull -/

/-- A relation between polynomials on `S` holds on the smallest algebraic set that contains `S`. -/
private lemma eq_on_zariskiHull {S : Set (Cn m)} {p p' : MvPolynomial (Fin m) ℂ}
    (h : ∀ y ∈ S, polyEval p y = polyEval p' y) :
    ∀ y ∈ zariskiHull S, polyEval p y = polyEval p' y := by
  intro y hy
  have h1 := hy (p - p') fun x hx ↦ by simpa [polyEval, sub_eq_zero] using h x hx
  simpa [polyEval, sub_eq_zero] using h1

/-- The same for a relation with coefficients that are polynomials in `π y`. -/
private lemma eq_sum_on_zariskiHull {S : Set (Cn m)} (π : Cn m →L[ℂ] Cn n) {s : ℕ}
    {p : MvPolynomial (Fin m) ℂ} {q : Fin s → MvPolynomial (Fin n) ℂ}
    {g : Fin s → MvPolynomial (Fin m) ℂ}
    (h : ∀ y ∈ S, polyEval p y = ∑ i, polyEval (q i) (π y) * polyEval (g i) y) :
    ∀ y ∈ zariskiHull S, polyEval p y = ∑ i, polyEval (q i) (π y) * polyEval (g i) y := by
  choose c _ hc using fun i ↦ exists_polyEval_comp π (q i)
  have h1 (y : Cn m) : polyEval (∑ i, c i * g i) y =
      ∑ i, polyEval (q i) (π y) * polyEval (g i) y := by
    simp only [← hc]
    simp [polyEval]
  intro y hy
  rw [← h1]
  exact eq_on_zariskiHull (fun x hx ↦ (h x hx).trans (h1 x).symm) y hy

/-- `S` is contained in its hull. -/
private lemma subset_zariskiHull (S : Set (Cn m)) : S ⊆ zariskiHull S :=
  fun _ hy _ hp ↦ hp _ hy

/-- An algebraic set is closed. -/
private lemma isClosed_zariskiHull (S : Set (Cn m)) : IsClosed (zariskiHull S) := by
  have h : zariskiHull S = ⋂ (p : MvPolynomial (Fin m) ℂ) (_ : ∀ y ∈ S, polyEval p y = 0),
      polyEval p ⁻¹' {0} := by
    ext z
    simp [zariskiHull]
  rw [h]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage
    ((MvPolynomial.continuous_eval p).comp (PiLp.continuous_ofLp 2 _))

/-! ### The dimension -/

/-- Comparison of powers. -/
private lemma le_of_forall_pow_le {a b : ℕ} {C : ℝ}
    (h : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ a ≤ C * (k : ℝ) ^ b) : a ≤ b := by
  by_contra! hab
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 1)
  have hk1 : (1 : ℝ) < k := (le_max_right _ _).trans_lt hk
  have h1 := h k (by exact_mod_cast hk1.le)
  have h2 : (k : ℝ) ^ (b + 1) ≤ (k : ℝ) ^ a := pow_le_pow_right₀ hk1.le hab
  have h3 : (k : ℝ) * (k : ℝ) ^ b ≤ C * (k : ℝ) ^ b := by
    rw [← pow_succ']
    exact h2.trans h1
  exact ((le_max_left _ _).trans_lt hk).not_ge (le_of_mul_le_mul_right h3 (by positivity))

/-- The number of variables in the normalization is the dimension of the immersed pieces. -/
private lemma eq_of_isImmersedIn {X : Set (Cn m)} {r s : ℕ} {π : Cn m →L[ℂ] Cn r}
    {g : Fin s → MvPolynomial (Fin m) ℂ}
    (hind : ∀ q : MvPolynomial (Fin r) ℂ, (∀ y ∈ X, polyEval q (π y) = 0) → q = 0)
    (hgen : IsGeneratedBy X π g)
    (hdim : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (polyDim X k : ℝ) ≤ C * (k : ℝ) ^ n) {W : Set (Cn n)}
    {F : Cn n → Cn m} (hF : IsImmersedIn X W F) (hW : W.Nonempty) : r = n := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC⟩ := hdim
    refine le_of_forall_pow_le (C := r.factorial * C) fun k hk ↦ ?_
    have h1 : ((k + r).choose r : ℝ) ≤ polyDim X k := by exact_mod_cast choose_le_polyDim hind k
    have h2 := ((pow_div_factorial_le_choose r k).trans h1).trans (hC k hk)
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  · obtain ⟨I, hI⟩ := hF.exists_independent hW
    obtain ⟨C, hC0, hC⟩ := exists_choose_add_le r 0
    refine le_of_forall_pow_le (C := n.factorial * (s * (1 + C))) fun k hk ↦ ?_
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : ((k + n).choose n : ℝ) ≤ s * (k + r).choose r := by
      exact_mod_cast (choose_le_polyDim hI k).trans (polyDim_le_mul_choose hgen k)
    have h2 : ((k + r).choose r : ℝ) ≤ (1 + C) * (k : ℝ) ^ r := by
      have h3 := hC k hk
      rw [add_zero] at h3
      have h4 : (k : ℝ) ^ r / r.factorial ≤ (k : ℝ) ^ r :=
        div_le_self (by positivity) (by exact_mod_cast r.factorial_pos)
      have h5 : C * ((k : ℝ) ^ r / k) ≤ C * (k : ℝ) ^ r := by
        gcongr
        exact div_le_self (by positivity) hk'
      linarith
    have h3 : (k : ℝ) ^ n / n.factorial ≤ s * ((1 + C) * (k : ℝ) ^ r) :=
      (pow_div_factorial_le_choose n k).trans (h1.trans (by gcongr))
    rw [div_le_iff₀ (by positivity)] at h3
    linarith

/-! ### The sheets -/

/-- A polynomial is a smooth function. -/
private lemma contDiff_polyEval (p : MvPolynomial (Fin n) ℂ) : ContDiff ℂ 1 (polyEval p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : polyEval (n := n) (.C a) = fun _ ↦ a := by
      ext z
      simp [polyEval]
    rw [h]
    exact contDiff_const
  | add p q hp hq =>
    have h : polyEval (p + q) = fun z ↦ polyEval p z + polyEval q z := by
      ext z
      simp [polyEval]
    rw [h]
    exact hp.add hq
  | mul_X p j hp =>
    have h : polyEval (p * .X j) = fun z ↦ polyEval p z * z j := by
      ext z
      simp [polyEval]
    rw [h]
    exact hp.mul (contDiff_euclidean.1 contDiff_id j)

/-- The value of `P` at a point and a number is a smooth function. -/
private lemma contDiff_specialize (P : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ContDiff ℂ 1 fun u : Cn n × ℂ ↦ (specialize P u.1).eval u.2 := by
  simp only [specialize, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact ContDiff.sum fun i _ ↦
    ((contDiff_polyEval _).comp contDiff_fst).mul (contDiff_snd.pow i)

section Sheets

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ}
  {y₀ : MvPolynomial (Fin m) ℂ} {P : Polynomial (MvPolynomial (Fin n) ℂ)}
  {Q : Fin m → Polynomial (MvPolynomial (Fin n) ℂ)}

/-- A simple root of `P` over the point `z` extends to a holomorphic function near `z`. -/
private lemma exists_root_function {z : Cn n} (hs : (specialize P z).Separable) {t : ℂ}
    (ht : (specialize P z).eval t = 0) :
    ∃ τ : Cn n → ℂ, τ z = t ∧ (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ τ w) ∧
      ∀ᶠ w in 𝓝 z, (specialize P w).eval (τ w) = 0 := by
  set G : Cn n × ℂ → ℂ := fun u ↦ (specialize P u.1).eval u.2
  have hG : ContDiffAt ℂ 1 G (z, t) := (contDiff_specialize P).contDiffAt
  have hder : fderiv ℂ G (z, t) (0, 1) = (specialize P z).derivative.eval t := by
    have h1 : HasDerivAt (fun x ↦ G (z, x)) (fderiv ℂ G (z, t) (0, 1)) t :=
      (hG.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
    exact h1.unique ((specialize P z).hasDerivAt t)
  have hne : fderiv ℂ G (z, t) (0, 1) ≠ 0 := by
    rw [hder]
    exact hs.eval₂_derivative_ne_zero (RingHom.id ℂ) ht
  have hinv : (fderiv ℂ G (z, t) ∘L .inr ℂ (Cn n) ℂ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hne), by ext; simp⟩
  refine ⟨hG.implicitFunction one_ne_zero hinv, hG.implicitFunction_apply_self one_ne_zero hinv,
    ?_, ?_⟩
  · exact ((hG.contDiffAt_implicitFunction one_ne_zero hinv).eventually (by simp)).mono
      fun w hw ↦ hw.differentiableAt one_ne_zero
  · filter_upwards [hG.eventually_apply_implicitFunction one_ne_zero hinv] with w hw
    exact hw.trans ht

/-- The roots of `P` near a point where `D ≠ 0` are holomorphic functions. -/
private lemma IsElimination.exists_root_functions (h : IsElimination X π D y₀ P Q) {z : Cn n}
    (hz : polyEval D z ≠ 0) : ∃ (r : ℝ) (τ : Fin P.natDegree → Cn n → ℂ), 0 < r ∧
      ∀ w ∈ ball z r, polyEval D w ≠ 0 ∧ (∀ i, DifferentiableAt ℂ (τ i) w) ∧
        (∀ i, (specialize P w).eval (τ i w) = 0) ∧ Function.Injective fun i ↦ τ i w := by
  obtain ⟨t, ht, hts⟩ := h.exists_roots hz
  choose τ hτz hτd hτ using fun i ↦
    exists_root_function (h.separable z hz) ((hts (t i)).2 ⟨i, rfl⟩)
  have h1 : ∀ᶠ w in 𝓝 z, polyEval D w ≠ 0 :=
    ((MvPolynomial.continuous_eval D).comp
      (PiLp.continuous_ofLp 2 _)).continuousAt.eventually_ne hz
  have h2 : ∀ᶠ w in 𝓝 z, ∀ i j, i ≠ j → τ i w ≠ τ j w := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun w h ↦ (h hij).elim
    have h3 := ((hτd i).self_of_nhds.continuousAt.sub (hτd j).self_of_nhds.continuousAt)
    have h4 : (τ i - τ j) z ≠ 0 := by
      rw [Pi.sub_apply, hτz, hτz, sub_ne_zero]
      exact fun h ↦ hij (ht h)
    exact (h3.eventually_ne h4).mono fun w hw _ ↦ sub_ne_zero.1 hw
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h1.and ((eventually_all.2 hτd).and ((eventually_all.2 hτ).and h2)))
  refine ⟨r, τ, hr, fun w hw ↦ ?_⟩
  obtain ⟨h3, h4, h5, h6⟩ := hball w hw
  exact ⟨h3, h4, h5, fun i j hij ↦ by_contra fun hne ↦ h6 i j hne hij⟩

/-- **The sheets**: over a small ball where `D ≠ 0`, the points of `X` are given by as many
holomorphic sections as the degree of `P`. -/
private lemma IsElimination.exists_isSheets (h : IsElimination X π D y₀ P Q) {z : Cn n}
    (hz : polyEval D z ≠ 0) :
    ∃ (r : ℝ) (σ : Fin P.natDegree → Cn n → Cn m), IsSheets X π D z r σ := by
  obtain ⟨r, τ, hr, hτ⟩ := h.exists_root_functions hz
  let σ (i : Fin P.natDegree) (w : Cn n) : Cn m :=
    WithLp.toLp 2 fun j ↦ (specialize (Q j) w).eval (τ i w) / polyEval D w
  have key (i) (w) (hw : w ∈ ball z r) : σ i w ∈ X ∧ π (σ i w) = w ∧
      polyEval y₀ (σ i w) = τ i w := by
    obtain ⟨hD, -, h0, -⟩ := hτ w hw
    obtain ⟨y, hy, rfl, hyt⟩ := h.exists_mem w (τ i w) hD (h0 i)
    have h1 : σ i (π y) = y := by
      ext j
      simp only [σ]
      rw [h.coord_eq y hy hD j, hyt]
    rw [h1]
    exact ⟨hy, rfl, hyt⟩
  refine ⟨r, σ, hr, fun w hw ↦ (hτ w hw).1, fun i ↦ ?_, fun i w hw ↦ (key i w hw).1,
    fun i w hw ↦ (key i w hw).2.1, fun w hw i j hij ↦ ?_, fun y hy hw ↦ ?_⟩
  · refine differentiableOn_euclidean.2 fun j w hw ↦ DifferentiableAt.differentiableWithinAt ?_
    obtain ⟨hD, hd, -, -⟩ := hτ w hw
    have h1 : DifferentiableAt ℂ (fun w ↦ (specialize (Q j) w).eval (τ i w)) w :=
      DifferentiableAt.comp w (g := fun u : Cn n × ℂ ↦ (specialize (Q j) u.1).eval u.2)
        ((contDiff_specialize (Q j)).differentiable one_ne_zero _)
        (differentiableAt_id.prodMk (hd i))
    simp only [σ, div_eq_mul_inv]
    exact h1.fun_mul (((contDiff_polyEval D).differentiable one_ne_zero w).fun_inv hD)
  · have h1 := congr_arg (polyEval y₀) hij
    simp only [(key _ w hw).2.2] at h1
    exact (hτ w hw).2.2.2 h1
  · obtain ⟨hD, -, h0, hinj⟩ := hτ _ hw
    obtain ⟨t, -, hts⟩ := h.exists_roots hD
    choose e he using fun i ↦ (hts _).1 (h0 i)
    have he' : Function.Injective e := fun i j hij ↦ hinj (by
      change τ i (π y) = τ j (π y)
      rw [← he i, ← he j, hij])
    obtain ⟨j, hj⟩ := (hts _).1 (h.eval_eq_zero y hy hD)
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective he' j
    refine ⟨i, ?_⟩
    ext l
    simp only [σ]
    rw [h.coord_eq y hy hD l, ← hj, he]

end Sheets

/-! ### Growth, multiples, and null sets -/

/-- Growth of a polynomial. -/
private lemma exists_norm_polyEval_le (p : MvPolynomial (Fin n) ℂ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ z, ‖polyEval p z‖ ≤ A * (1 + ‖z‖) ^ p.totalDegree := by
  obtain ⟨C, hC1, hC⟩ := exists_sq_norm_polyEval_le p
  refine ⟨√C, Real.sqrt_nonneg _, fun z ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm p.totalDegree, pow_mul]
  refine (hC z).trans ?_
  gcongr
  nlinarith [norm_nonneg z]

/-- The Euclidean norm is at most the sum of the absolute values of the coordinates. -/
private lemma norm_le_sum (y : Cn m) : ‖y‖ ≤ ∑ i, ‖y i‖ := by
  have hy : y = ∑ i, y i • EuclideanSpace.single i (1 : ℂ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul]
  simp

/-- A term `q(π y) g(y)` with `deg q + deg g ≤ c + 1` and `deg g ≤ c`. -/
private lemma exists_norm_mul_le (π : Cn m →L[ℂ] Cn n) {c : ℕ} {q : MvPolynomial (Fin n) ℂ}
    {g : MvPolynomial (Fin m) ℂ} (hg : g.totalDegree ≤ c)
    (hq : q ≠ 0 → q.totalDegree + g.totalDegree ≤ c + 1) : ∃ A : ℝ, 0 ≤ A ∧ ∀ y, ‖π y‖ ≤ ‖y‖ →
      ‖polyEval q (π y) * polyEval g y‖ ≤ A * ((1 + ‖π y‖) * (1 + ‖y‖) ^ c) := by
  rcases eq_or_ne q 0 with rfl | h0
  · exact ⟨0, le_rfl, fun y _ ↦ by simp [polyEval]⟩
  obtain ⟨A, hA, hqA⟩ := exists_norm_polyEval_le q
  obtain ⟨B, hB, hgB⟩ := exists_norm_polyEval_le g
  refine ⟨A * B, by positivity, fun y hy ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖π y‖ := by linarith [norm_nonneg (π y)]
  have : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have h3 := hq h0
  rw [norm_mul]
  calc ‖polyEval q (π y)‖ * ‖polyEval g y‖
      ≤ (A * (1 + ‖π y‖) ^ (1 + (c - g.totalDegree))) * (B * (1 + ‖y‖) ^ g.totalDegree) := by
        gcongr
        · refine (hqA _).trans ?_
          gcongr
          omega
        · exact hgB y
    _ ≤ (A * ((1 + ‖π y‖) * (1 + ‖y‖) ^ (c - g.totalDegree))) *
          (B * (1 + ‖y‖) ^ g.totalDegree) := by
        rw [pow_add, pow_one]
        gcongr
    _ = A * B * ((1 + ‖π y‖) * ((1 + ‖y‖) ^ (c - g.totalDegree) *
          (1 + ‖y‖) ^ g.totalDegree)) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hg]

/-- **At infinity `y` is controlled by `π y`.** -/
private lemma exists_norm_le_of_generated {X : Set (Cn m)} (π : Cn m →L[ℂ] Cn n) {s : ℕ}
    {g : Fin s → MvPolynomial (Fin m) ℂ}
    (hgen : ∀ (k : ℕ) (p : MvPolynomial (Fin m) ℂ), p.totalDegree ≤ k →
      ∃ q : Fin s → MvPolynomial (Fin n) ℂ,
        (∀ i, q i ≠ 0 → (q i).totalDegree + (g i).totalDegree ≤ k) ∧
        ∀ y ∈ X, polyEval p y = ∑ i, polyEval (q i) (π y) * polyEval (g i) y) :
    ∃ C : ℝ, ∀ y ∈ X, ‖y‖ ≤ C * (1 + ‖π y‖) := by
  set c := Finset.univ.sup fun j ↦ (g j).totalDegree
  have hc (j) : (g j).totalDegree ≤ c := Finset.le_sup (f := fun j ↦ (g j).totalDegree)
    (Finset.mem_univ j)
  choose q hq hqy using fun i : Fin m ↦ hgen (c + 1) (.X i ^ (c + 1))
    ((MvPolynomial.totalDegree_pow _ _).trans (by simp))
  choose A hA hAy using fun i j ↦ exists_norm_mul_le π (hc j) (hq i j)
  set B := ∑ i, ∑ j, A i j
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA i j
  have h1 (y) (hy : y ∈ X) (hle : ‖π y‖ ≤ ‖y‖) (i) :
      ‖y i‖ ^ (c + 1) ≤ B * ((1 + ‖π y‖) * (1 + ‖y‖) ^ c) := by
    have h2 := hqy i y hy
    have h3 : polyEval (.X i ^ (c + 1)) y = y i ^ (c + 1) := by simp [polyEval]
    rw [← norm_pow, ← h3, h2]
    refine (norm_sum_le_of_le _ fun j _ ↦ hAy i j y hle).trans ?_
    rw [← Finset.sum_mul]
    gcongr
    exact Finset.single_le_sum (f := fun i ↦ ∑ j, A i j)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA i j) (Finset.mem_univ i)
  refine ⟨B * (2 * m + 1) ^ (c + 1) + 1, fun y hy ↦ ?_⟩
  set u := 1 + ‖π y‖
  have hu1 : 1 ≤ u := by linarith [norm_nonneg (π y)]
  have hK : 0 ≤ B * (2 * m + 1 : ℝ) ^ (c + 1) := by positivity
  by_contra! hlt
  have h2 : B * (2 * m + 1) ^ (c + 1) * u ≤ 1 + ‖y‖ := by nlinarith
  have hle : ‖π y‖ ≤ ‖y‖ := by nlinarith
  have h3 (i) : (2 * m + 1) * ‖y i‖ ≤ 1 + ‖y‖ := by
    refine le_of_pow_le_pow_left₀ c.succ_ne_zero (by positivity) ?_
    calc ((2 * m + 1) * ‖y i‖) ^ (c + 1) = (2 * m + 1) ^ (c + 1) * ‖y i‖ ^ (c + 1) := mul_pow ..
      _ ≤ (2 * m + 1) ^ (c + 1) * (B * (u * (1 + ‖y‖) ^ c)) := by
          gcongr
          exact h1 y hy hle i
      _ = B * (2 * m + 1) ^ (c + 1) * u * (1 + ‖y‖) ^ c := by ring
      _ ≤ (1 + ‖y‖) * (1 + ‖y‖) ^ c := by gcongr
      _ = _ := (pow_succ' _ _).symm
  have h4 : (2 * m + 1) * ‖y‖ ≤ m * (1 + ‖y‖) := by
    calc (2 * m + 1) * ‖y‖ ≤ (2 * m + 1) * ∑ i, ‖y i‖ := by
          gcongr
          exact norm_le_sum y
      _ = ∑ i, (2 * m + 1) * ‖y i‖ := Finset.mul_sum ..
      _ ≤ ∑ _i : Fin m, (1 + ‖y‖) := Finset.sum_le_sum fun i _ ↦ h3 i
      _ = _ := by simp [mul_add]
  have h5 : ‖y‖ ≤ 1 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    by_contra! h6
    nlinarith
  nlinarith

/-- The multiples of `(D ∘ π) ^ j` are polynomials. -/
private lemma multiples_le_polySpaceOn (X : Set (Cn m)) (π : Cn m →L[ℂ] Cn n)
    (D : MvPolynomial (Fin n) ℂ) (j k : ℕ) (hj : j * (D.totalDegree + 1) ≤ k) :
    multiples X π D j (k - j * (D.totalDegree + 1)) ≤ polySpaceOn X k := by
  obtain ⟨p, hp, hpD⟩ := exists_polyEval_comp π D
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  refine ⟨p ^ j * q, ?_, funext fun y ↦ ?_⟩
  · have h1 := (MvPolynomial.mem_restrictTotalDegree _ _ _).1 hq
    refine (MvPolynomial.mem_restrictTotalDegree _ _ _).2 ?_
    have h2 := MvPolynomial.totalDegree_mul (p ^ j) q
    have h3 := (MvPolynomial.totalDegree_pow p j).trans (Nat.mul_le_mul_left j hp)
    rw [mul_add] at h1 hj
    omega
  · change polyEval _ _ = polyEval D (π y) ^ j * polyEval q y
    rw [← hpD]
    simp [polyEval]

/-- **The zeros of `D ∘ π` are a null set in the immersed pieces.** -/
private lemma volume_zeros_eq_zero {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n}
    {D : MvPolynomial (Fin n) ℂ} (hD : D ≠ 0) {s : ℕ} {g : Fin s → MvPolynomial (Fin m) ℂ}
    (hgen : IsGeneratedBy X π g) {W : Set (Cn n)} {F : Cn n → Cn m}
    (hF : IsImmersedIn X W F) : volume {w | w ∈ W ∧ polyEval D (π (F w)) = 0} = 0 := by
  refine measure_mono_null (t := {w | w ∈ W ∧ F w ∈ {y | y ∈ X ∧ polyEval D (π y) = 0}})
    (fun w hw ↦ ⟨hw.1, hF.mapsTo hw.1, hw.2⟩) (hF.volume_eq_zero fun I ↦ ?_)
  obtain ⟨C, -, hCk⟩ := exists_polyDim_zero_le hD hgen
  by_contra! hI
  have hind (R : MvPolynomial (Fin n) ℂ) (hR : ∀ y ∈ {y | y ∈ X ∧ polyEval D (π y) = 0},
      polyEval R (coordMap I y) = 0) : R = 0 := by
    by_contra h0
    obtain ⟨y, hy, hyR⟩ := hI R h0
    exact hyR (hR y hy)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (C * n.factorial) 1)
  have hk1 : (1 : ℝ) < k := (le_max_right _ _).trans_lt hk
  have hkn : 1 ≤ k := by exact_mod_cast hk1.le
  have h1 : ((k + n).choose n : ℝ) ≤ C * ((k : ℝ) ^ n / k) :=
    le_trans (by exact_mod_cast choose_le_polyDim hind k) (hCk k hkn)
  have h2 := (pow_div_factorial_le_choose n k).trans h1
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)] at h2
  have h3 : (k : ℝ) * (k : ℝ) ^ n ≤ C * n.factorial * (k : ℝ) ^ n := by linarith
  exact ((le_max_left _ _).trans_lt hk).not_ge (le_of_mul_le_mul_right h3 (by positivity))

/-! ### The covering -/

/-- **An algebraic set that contains an immersed piece of dimension `n` is a branched covering of
`ℂⁿ`**, if the dimensions of the spaces of polynomials are `O(kⁿ)`; and the zeros of `D ∘ π` are a
null set in every immersed piece. -/
theorem exists_isCover_of_isImmersedIn {S : Set (Cn m)} (hS : S.Nonempty)
    (hdim : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (polyDim S k : ℝ) ≤ C * (k : ℝ) ^ n) {W : Set (Cn n)}
    {F : Cn n → Cn m} (hF : IsImmersedIn (zariskiHull S) W F) (hW : W.Nonempty) :
    ∃ (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) (d : ℕ),
      IsCover (zariskiHull S) π D d ∧
        ∀ (W' : Set (Cn n)) (F' : Cn n → Cn m), IsImmersedIn (zariskiHull S) W' F' →
          volume {w | w ∈ W' ∧ polyEval D (π (F' w)) = 0} = 0 := by
  obtain ⟨r, π, s, g, -, hind, hgen⟩ := exists_linear_normalization_degree hS
  have hgenX (k : ℕ) (p : MvPolynomial (Fin m) ℂ) (hp : p.totalDegree ≤ k) :
      ∃ q : Fin s → MvPolynomial (Fin r) ℂ,
        (∀ i, q i ≠ 0 → (q i).totalDegree + (g i).totalDegree ≤ k) ∧
        ∀ y ∈ zariskiHull S, polyEval p y = ∑ i, polyEval (q i) (π y) * polyEval (g i) y := by
    obtain ⟨q, hq, hpq⟩ := hgen k p hp
    exact ⟨q, hq, eq_sum_on_zariskiHull π hpq⟩
  have hgenX' : IsGeneratedBy (zariskiHull S) π g := by
    intro k p hp
    obtain ⟨q, hq, hpq⟩ := hgenX k p hp
    refine ⟨q, fun i ↦ ?_, hpq⟩
    by_cases h0 : q i = 0
    · simp [h0]
    · exact le_of_add_le_left (hq i h0)
  obtain rfl : r = n := by
    refine eq_of_isImmersedIn (fun q hq ↦ hind q fun y hy ↦ hq y (subset_zariskiHull S hy)) hgenX'
      ?_ hF hW
    simpa only [polyDim_zariskiHull] using hdim
  obtain ⟨y₀, P, Q, D, hD, hP, h1, h2, h3⟩ := exists_elimination hind fun p ↦
    let ⟨q, _, hq⟩ := hgen _ p le_rfl
    ⟨q, hq⟩
  have hE : IsElimination (zariskiHull S) π D y₀ P Q :=
    ⟨hD, hP, fun z hz ↦ (h1 z hz).1, fun z hz ↦ (h1 z hz).2, fun y hy h0 ↦ (h2 y hy h0).1,
      fun y hy h0 ↦ (h2 y hy h0).2, h3⟩
  exact ⟨π, D, P.natDegree,
    { isClosed := isClosed_zariskiHull S
      ne_zero := hD
      one_le := hP
      exists_isSheets := fun z hz ↦ hE.exists_isSheets hz
      exists_norm_le := exists_norm_le_of_generated π hgenX
      multiples_le := multiples_le_polySpaceOn _ π D
      abs_polyDim_sub_le := hE.exists_abs_polyDim_sub_le hgenX'
      polyDim_le_add := hE.exists_polyDim_le_add hgenX' (D.totalDegree + 1)
      volume_eq_zero := fun _ _ _ hF ↦ volume_zeros_eq_zero hD hgenX' hF.isImmersedIn },
    fun _ _ hF ↦ volume_zeros_eq_zero hD hgenX' hF⟩

/-- **An algebraic set is a branched covering of `ℂⁿ`.** Let `X` be the smallest algebraic set that
contains `S`. If the dimensions of the spaces of polynomials on `S` are `O(kⁿ)` and `X` has a
regular chart of dimension `n`, then `X` is a branched covering of `ℂⁿ` in the sense of
`IsCover`. -/
theorem exists_isCover {S : Set (Cn m)} (hS : S.Nonempty)
    (hdim : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (polyDim S k : ℝ) ≤ C * (k : ℝ) ^ n) {W : Set (Cn n)}
    {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : IsHolChart (zariskiHull S) W F h) (hW : W.Nonempty) :
    ∃ (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) (d : ℕ),
      IsCover (zariskiHull S) π D d :=
  let ⟨π, D, d, hX, _⟩ := exists_isCover_of_isImmersedIn hS hdim hF.isImmersedIn hW
  ⟨π, D, d, hX⟩

end Pluripotential
