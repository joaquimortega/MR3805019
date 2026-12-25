/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Defs

/-!
# Linear Noether normalization with control of the degrees

On a subset `S` of `ℂᵐ`, after a linear change of variables, every polynomial is a combination of
finitely many fixed polynomials with coefficients in the first variables, without increase of the
degree. See `blueprint/M18_Varieties.md`, sections 1.1 and 10.

The variables are eliminated one at a time. Suppose that the polynomials on `S` are generated, with
control of the degrees, by finitely many `g` over the polynomials in `x = π y`, and that `q(x) = 0`
on `S` for some `q ≠ 0` of degree `e`. If the leading form of `q` does not vanish at `a`, write
`x = t a + b(w)`, where `w = ρ x` is a projection along `a`. Then `q(x) = 0` expresses `t ^ e` by
products `c(w) t ^ j` with `j < e` and `deg c + j ≤ e`, so the products `g t ^ j`, `j < e`, are
generators over the polynomials in `w`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

/-! ### Elimination of one variable -/

section Elimination

variable {Z : Type*} {r : ℕ} {w : Z → Cn r} {t : Z → ℂ}

/-- The span of the functions `c(w) t ^ j` with `j < N` and `deg c + j ≤ k`. -/
private def powSpan (w : Z → Cn r) (t : Z → ℂ) (k N : ℕ) : Submodule ℂ (Z → ℂ) :=
  Submodule.span ℂ {f | ∃ (c : MvPolynomial (Fin r) ℂ) (j : ℕ), j < N ∧ c.totalDegree + j ≤ k ∧
    f = fun z ↦ polyEval c (w z) * t z ^ j}

private lemma mem_powSpan (c : MvPolynomial (Fin r) ℂ) {j k N : ℕ} (hj : j < N)
    (hc : c.totalDegree + j ≤ k) : (fun z ↦ polyEval c (w z) * t z ^ j) ∈ powSpan w t k N :=
  Submodule.subset_span ⟨c, j, hj, hc, rfl⟩

private lemma powSpan_mono {k k' N N' : ℕ} (hk : k ≤ k') (hN : N ≤ N') :
    powSpan w t k N ≤ powSpan w t k' N' :=
  Submodule.span_mono fun _ ⟨c, j, hj, hc, h⟩ ↦ ⟨c, j, hj.trans_le hN, hc.trans hk, h⟩

private lemma mul_mem_powSpan {k k' N N' M : ℕ} (hM : N + N' ≤ M + 1) {f f' : Z → ℂ}
    (hf : f ∈ powSpan w t k N) (hf' : f' ∈ powSpan w t k' N') :
    f * f' ∈ powSpan w t (k + k') M := by
  have h := Submodule.mul_mem_mul hf hf'
  rw [powSpan, powSpan, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨c, j, hj, hc, rfl⟩, _, ⟨c', j', hj', hc', rfl⟩, rfl⟩
  have h2 := MvPolynomial.totalDegree_mul c c'
  have h3 := mem_powSpan (w := w) (t := t) (c * c') (j := j + j') (k := k + k') (N := M)
    (by omega) (by omega)
  have h4 : ((fun z ↦ polyEval c (w z) * t z ^ j) * fun z ↦ polyEval c' (w z) * t z ^ j') =
      fun z ↦ polyEval (c * c') (w z) * t z ^ (j + j') := by
    ext z
    simp only [Pi.mul_apply, polyEval, map_mul]
    ring
  change _ * _ ∈ powSpan w t (k + k') M
  rwa [h4]

private lemma pow_mem_powSpan (α : ℂ) (k : ℕ) :
    (fun z ↦ α * t z ^ k) ∈ powSpan w t k (k + 1) := by
  simpa [polyEval] using
    mem_powSpan (w := w) (t := t) (MvPolynomial.C α) (Nat.lt_succ_self k) (by simp)

/-- The functions `f` with `f = α t ^ k + ` terms with a smaller power of `t`. -/
private def IsLeading (w : Z → Cn r) (t : Z → ℂ) (f : Z → ℂ) (α : ℂ) (k : ℕ) : Prop :=
  (f - fun z ↦ α * t z ^ k) ∈ powSpan w t k k

private lemma IsLeading.mem {f : Z → ℂ} {α : ℂ} {k : ℕ} (h : IsLeading w t f α k) :
    f ∈ powSpan w t k (k + 1) := by
  have := add_mem (powSpan_mono le_rfl (Nat.le_succ k) h) (pow_mem_powSpan (w := w) (t := t) α k)
  simpa using this

private lemma IsLeading.mul {f f' : Z → ℂ} {α α' : ℂ} {k k' : ℕ} (h : IsLeading w t f α k)
    (h' : IsLeading w t f' α' k') : IsLeading w t (f * f') (α * α') (k + k') := by
  have h1 := mul_mem_powSpan (M := k + k') (by omega) h h'.mem
  have h2 := mul_mem_powSpan (M := k + k') (by omega) (pow_mem_powSpan (w := w) (t := t) α k) h'
  have h3 := add_mem h1 h2
  unfold IsLeading
  convert h3 using 1
  ext z
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  ring

private lemma isLeading_one : IsLeading w t 1 1 0 := by
  have : ((1 : Z → ℂ) - fun z ↦ 1 * t z ^ 0) = 0 := by ext; simp
  rw [IsLeading, this]
  exact zero_mem _

private lemma IsLeading.pow {f : Z → ℂ} {α : ℂ} (h : IsLeading w t f α 1) (k : ℕ) :
    IsLeading w t (f ^ k) (α ^ k) k := by
  induction k with
  | zero => simpa using isLeading_one
  | succ k ih => simpa only [pow_succ] using ih.mul h

private lemma IsLeading.prod {ι : Type*} (s : Finset ι) {f : ι → Z → ℂ} {α : ι → ℂ} {k : ι → ℕ}
    (h : ∀ i, IsLeading w t (f i) (α i) (k i)) :
    IsLeading w t (∏ i ∈ s, f i) (∏ i ∈ s, α i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLeading_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

/-- A polynomial of degree at most `e` in the variables `xᵢ = αᵢ t + bᵢ(w)`. -/
private lemma isLeading_polyEval {x : Z → Cn n} {a : Fin n → ℂ}
    (hx : ∀ i, IsLeading w t (fun z ↦ x z i) (a i) 1) {q : MvPolynomial (Fin n) ℂ} {e : ℕ}
    (hq : q.totalDegree ≤ e) :
    IsLeading w t (fun z ↦ polyEval q (x z))
      (MvPolynomial.eval a (MvPolynomial.homogeneousComponent e q)) e := by
  classical
  have hd (d : Fin n →₀ ℕ) : IsLeading w t (∏ i, (fun z ↦ x z i) ^ d i) (∏ i, a i ^ d i)
      d.degree := by
    rw [Finsupp.degree_eq_sum]
    exact IsLeading.prod _ fun i ↦ (hx i).pow (d i)
  have hsum : ((fun z ↦ polyEval q (x z)) - fun z ↦
      MvPolynomial.eval a (MvPolynomial.homogeneousComponent e q) * t z ^ e) =
      ∑ d ∈ q.support, q.coeff d • ((∏ i, (fun z ↦ x z i) ^ d i) -
        fun z ↦ (if d.degree = e then ∏ i, a i ^ d i else 0) * t z ^ e) := by
    ext z
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_apply,
      Pi.pow_apply, mul_sub, Finset.sum_sub_distrib, polyEval]
    rw [MvPolynomial.eval_eq', MvPolynomial.homogeneousComponent_apply, map_sum,
      Finset.sum_filter, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs
    · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      ring
    · simp
  rw [IsLeading, hsum]
  refine Submodule.sum_mem _ fun d hds ↦ Submodule.smul_mem _ _ ?_
  have hde : d.degree ≤ e := by
    have := MvPolynomial.le_totalDegree hds
    rw [Finsupp.degree_eq_sum]
    rw [Finsupp.sum_fintype _ _ (by simp)] at this
    omega
  split_ifs with h
  · exact h ▸ hd d
  · have h0 : ((∏ i, (fun z ↦ x z i) ^ d i) - fun z ↦ (0 : ℂ) * t z ^ e) =
        ∏ i, (fun z ↦ x z i) ^ d i := by ext; simp
    rw [h0]
    exact powSpan_mono hde (by omega) (hd d).mem

/-- The powers of `t` from `t ^ e` on are eliminated. -/
private lemma powSpan_le {e : ℕ} (he : (fun z ↦ t z ^ e) ∈ powSpan w t e e) (k N : ℕ) :
    powSpan w t k N ≤ powSpan w t k e := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, j, hj, hc, rfl⟩
    by_cases hje : j < e
    · exact mem_powSpan c hje hc
    · refine ih j hj ?_
      have h1 := mem_powSpan (w := w) (t := t) c (Nat.lt_succ_self (j - e)) le_rfl
      have h2 := mul_mem_powSpan (M := j) (by omega) h1 he
      have h3 : ((fun z ↦ polyEval c (w z) * t z ^ (j - e)) * fun z ↦ t z ^ e) =
          fun z ↦ polyEval c (w z) * t z ^ j := by
        ext z
        rw [Pi.mul_apply, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      exact h3 ▸ powSpan_mono (by omega) le_rfl h2

end Elimination

/-! ### Linear changes of coordinates -/

/-- A linear form is given by a polynomial of degree at most `1`. -/
private lemma exists_polyEval_eq (L : Cn m →L[ℂ] ℂ) :
    ∃ T : MvPolynomial (Fin m) ℂ, T.totalDegree ≤ 1 ∧ ∀ y, polyEval T y = L y := by
  refine ⟨∑ i, MvPolynomial.C (L (EuclideanSpace.single i 1)) * MvPolynomial.X i, ?_, fun y ↦ ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  · conv_rhs => rw [← (EuclideanSpace.basisFun (Fin m) ℂ).sum_repr y]
    simp [polyEval, mul_comm]

/-- The projection along `a` to a coordinate hyperplane. -/
private lemma exists_projection {r : ℕ} {a : Fin (r + 1) → ℂ} {i₀ : Fin (r + 1)} (ha : a i₀ ≠ 0) :
    ∃ (ρ : Cn (r + 1) →L[ℂ] Cn r) (b : Fin (r + 1) → MvPolynomial (Fin r) ℂ),
      Function.Surjective ρ ∧ (∀ i, (b i).totalDegree ≤ 1) ∧
      ∀ x i, x i = a i * (x i₀ / a i₀) + polyEval (b i) (ρ x) := by
  let ρ : Cn (r + 1) →ₗ[ℂ] Cn r :=
    { toFun x := WithLp.toLp 2 fun j ↦ x (i₀.succAbove j) - a (i₀.succAbove j) * (x i₀ / a i₀)
      map_add' x y := by ext j; simp; ring
      map_smul' c x := by ext j; simp; ring }
  refine ⟨ρ.toContinuousLinearMap, i₀.insertNth 0 MvPolynomial.X, fun w ↦ ?_, fun i ↦ ?_,
    fun x i ↦ ?_⟩
  · refine ⟨WithLp.toLp 2 (i₀.insertNth 0 fun j ↦ w j), ?_⟩
    ext j
    simp [ρ]
  · refine i₀.succAboveCases ?_ (fun j ↦ ?_) i <;> simp
  · refine i₀.succAboveCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.insertNth_apply_same, polyEval, map_zero, add_zero]
      field_simp
    · simp [polyEval, ρ]

/-! ### Combinations of finitely many polynomials -/

section Comb

variable {S : Set (Cn m)} {r : ℕ} {π : Cn m →L[ℂ] Cn r} {G : Set (MvPolynomial (Fin m) ℂ)}

/-- The span on `S` of the functions `q(π y) g(y)` with `g ∈ G` and `deg q + deg g ≤ k`. -/
private def combSpan (S : Set (Cn m)) (π : Cn m →L[ℂ] Cn r) (G : Set (MvPolynomial (Fin m) ℂ))
    (k : ℕ) : Submodule ℂ (S → ℂ) :=
  Submodule.span ℂ {f | ∃ (q : MvPolynomial (Fin r) ℂ), ∃ g ∈ G,
    q.totalDegree + g.totalDegree ≤ k ∧ f = fun y : S ↦ polyEval q (π y) * polyEval g y}

/-- The polynomials are generated by `G` on `S`, with control of the degrees. -/
private def IsGenerating (S : Set (Cn m)) (π : Cn m →L[ℂ] Cn r)
    (G : Set (MvPolynomial (Fin m) ℂ)) : Prop :=
  ∀ (k : ℕ) (p : MvPolynomial (Fin m) ℂ), p.totalDegree ≤ k →
    (fun y : S ↦ polyEval p y) ∈ combSpan S π G k

private lemma isGenerating_id : IsGenerating S (ContinuousLinearMap.id ℂ (Cn m)) {1} :=
  fun k p hp ↦ Submodule.subset_span ⟨p, 1, rfl, by simpa using hp, by simp [polyEval]⟩

/-- The leading form of a polynomial does not vanish somewhere. -/
private lemma exists_eval_homogeneousComponent_ne_zero {q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0) :
    ∃ a : Fin n → ℂ,
      MvPolynomial.eval a (MvPolynomial.homogeneousComponent q.totalDegree q) ≠ 0 := by
  by_contra! h
  have h0 : MvPolynomial.homogeneousComponent q.totalDegree q = 0 :=
    MvPolynomial.funext fun a ↦ by simpa using h a
  obtain ⟨d, hd, hdq⟩ := Finset.exists_mem_eq_sup q.support (MvPolynomial.support_nonempty.2 hq)
    fun d ↦ d.sum fun _ e ↦ e
  have h1 := congr_arg (fun p : MvPolynomial (Fin n) ℂ ↦ p.coeff d) h0
  simp only [MvPolynomial.coeff_homogeneousComponent] at h1
  rw [ite_eq_left, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  · exact MvPolynomial.mem_support_iff.1 hd h1
  · rw [MvPolynomial.totalDegree, hdq, Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (by simp)]

/-- If `t ^ e` can be eliminated on `S`, the products of the generators with the powers `t ^ j`,
`j < e`, are generators for the projection `ρ ∘ π`. -/
private lemma IsGenerating.comp {r' : ℕ} (hG : IsGenerating S π G) {ρ : Cn r →L[ℂ] Cn r'}
    {T : MvPolynomial (Fin m) ℂ} (hT : T.totalDegree ≤ 1) {e : ℕ}
    (h : ∀ q : MvPolynomial (Fin r) ℂ, (fun y : S ↦ polyEval q (π y)) ∈
      powSpan (fun y : S ↦ ρ (π y)) (fun y : S ↦ polyEval T y) q.totalDegree e) :
    IsGenerating S (ρ.comp π) (Set.image2 (fun g j ↦ g * T ^ j) G (Set.Iio e)) := by
  intro k p hp
  refine Submodule.span_le.2 ?_ (hG k p hp)
  rintro _ ⟨q, g, hg, hqg, rfl⟩
  have h1 := Submodule.mem_map_of_mem (f := LinearMap.mulRight ℂ fun y : S ↦ polyEval g y) (h q)
  rw [powSpan, Submodule.map_span] at h1
  refine Submodule.span_le.2 ?_ h1
  rintro _ ⟨_, ⟨c, j, hj, hc, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c, g * T ^ j, ⟨g, hg, j, hj, rfl⟩, ?_, ?_⟩
  · have h2 := MvPolynomial.totalDegree_mul g (T ^ j)
    have h3 := MvPolynomial.totalDegree_pow T j
    have h4 := Nat.mul_le_mul_left j hT
    omega
  · ext y
    simp only [LinearMap.mulRight_apply, Pi.mul_apply, polyEval, map_mul, map_pow,
      ContinuousLinearMap.comp_apply]
    ring

/-- A relation between the variables `π y` on `S` gives a projection to a space of smaller
dimension. -/
private lemma IsGenerating.exists_lt (hS : S.Nonempty) (hπ : Function.Surjective π)
    (hGf : G.Finite) (hG : IsGenerating S π G) {q : MvPolynomial (Fin r) ℂ} (hq : q ≠ 0)
    (h0 : ∀ y ∈ S, polyEval q (π y) = 0) :
    ∃ r' < r, ∃ (π' : Cn m →L[ℂ] Cn r') (G' : Set (MvPolynomial (Fin m) ℂ)),
      Function.Surjective π' ∧ G'.Finite ∧ IsGenerating S π' G' := by
  obtain ⟨a, ha⟩ := exists_eval_homogeneousComponent_ne_zero hq
  have he : 0 < q.totalDegree := by
    by_contra! he
    obtain ⟨y, hy⟩ := hS
    have h1 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 he)
    have h2 := h0 y hy
    rw [h1, polyEval, MvPolynomial.eval_C] at h2
    exact hq (by rw [h1, h2, map_zero])
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    refine ha ?_
    rw [show a = 0 from funext h, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
      MvPolynomial.coeff_homogeneousComponent, ite_eq_right (by simpa using he.ne)]
  obtain _ | r := r
  · exact i₀.elim0
  obtain ⟨ρ, b, hρ, hb, hx⟩ := exists_projection hi₀
  obtain ⟨T, hT, hTπ⟩ := exists_polyEval_eq
    ((a i₀)⁻¹ • (EuclideanSpace.proj i₀ : Cn (r + 1) →L[ℂ] ℂ).comp π)
  have hlead (i) : IsLeading (fun y : S ↦ ρ (π y)) (fun y : S ↦ polyEval T y)
      (fun y : S ↦ π y i) (a i) 1 := by
    have h1 := mem_powSpan (w := fun y : S ↦ ρ (π y)) (t := fun y : S ↦ polyEval T y) (b i)
      zero_lt_one (k := 1) (by simpa using hb i)
    have h2 : ((fun y : S ↦ π y i) - fun y : S ↦ a i * polyEval T y ^ 1) =
        fun y : S ↦ polyEval (b i) (ρ (π y)) * polyEval T y ^ 0 := by
      ext y
      have h3 := hx (π y) i
      have h4 : polyEval T y = π y i₀ / a i₀ := by rw [hTπ]; simp [div_eq_inv_mul]
      rw [Pi.sub_apply, h4, pow_one, pow_zero, mul_one]
      linear_combination h3
    rwa [IsLeading, h2]
  refine ⟨r, r.lt_succ_self, ρ.comp π, _, hρ.comp hπ, hGf.image2 _ (Set.finite_Iio q.totalDegree),
    hG.comp hT fun p ↦ powSpan_le ?_ _ _ (isLeading_polyEval hlead le_rfl).mem⟩
  have h1 := isLeading_polyEval hlead (le_refl q.totalDegree)
  have h2 : (fun y : S ↦ polyEval q (π y)) = 0 := funext fun y ↦ h0 y y.property
  rw [IsLeading, h2] at h1
  convert Submodule.smul_mem _ (-(MvPolynomial.eval a
    (MvPolynomial.homogeneousComponent q.totalDegree q))⁻¹) h1 using 1
  ext y
  simp [ha]

/-- There is a projection with independent variables. -/
private lemma IsGenerating.exists_independent (hS : S.Nonempty) (hπ : Function.Surjective π)
    (hGf : G.Finite) (hG : IsGenerating S π G) :
    ∃ (r' : ℕ) (π' : Cn m →L[ℂ] Cn r') (G' : Set (MvPolynomial (Fin m) ℂ)),
      Function.Surjective π' ∧ G'.Finite ∧ IsGenerating S π' G' ∧
      ∀ q : MvPolynomial (Fin r') ℂ, (∀ y ∈ S, polyEval q (π' y) = 0) → q = 0 := by
  induction r using Nat.strong_induction_on generalizing G with
  | _ r ih =>
    by_cases h : ∀ q : MvPolynomial (Fin r) ℂ, (∀ y ∈ S, polyEval q (π y) = 0) → q = 0
    · exact ⟨r, π, G, hπ, hGf, hG, h⟩
    · push Not at h
      obtain ⟨q, h0, hq⟩ := h
      obtain ⟨r', hr, π', G', hπ', hGf', hG'⟩ := hG.exists_lt hS hπ hGf hq h0
      exact ih r' hr hπ' hGf' hG'

/-- The elements of `combSpan` are combinations with coefficients of controlled degree. -/
private lemma exists_eq_sum_of_mem_combSpan {s : ℕ} (g : Fin s → MvPolynomial (Fin m) ℂ) {k : ℕ}
    {f : S → ℂ} (hf : f ∈ combSpan S π (Set.range g) k) :
    ∃ q : Fin s → MvPolynomial (Fin r) ℂ,
      (∀ i, q i ≠ 0 → (q i).totalDegree + (g i).totalDegree ≤ k) ∧
      ∀ y : S, f y = ∑ i, polyEval (q i) (π y) * polyEval (g i) y := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨q, _, ⟨i, rfl⟩, hq, rfl⟩ := hf
    refine ⟨Pi.single i q, fun j hj ↦ ?_, fun y ↦ ?_⟩
    · obtain rfl : j = i := by
        by_contra h
        exact hj (by simp [Pi.single_eq_of_ne h])
      simpa using hq
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj, polyEval])
        (by simp), Pi.single_eq_same]
  | zero => exact ⟨0, by simp, by simp [polyEval]⟩
  | add f f' _ _ h h' =>
    obtain ⟨q, hq, hf⟩ := h
    obtain ⟨q', hq', hf'⟩ := h'
    refine ⟨q + q', fun i hi ↦ ?_, fun y ↦ ?_⟩
    · by_cases h1 : q i = 0
      · have h2 : (q + q') i = q' i := by simp [h1]
        rw [h2] at hi ⊢
        exact hq' i hi
      by_cases h2 : q' i = 0
      · have h3 : (q + q') i = q i := by simp [h2]
        rw [h3]
        exact hq i h1
      have h3 := MvPolynomial.totalDegree_add (q i) (q' i)
      have h4 := hq i h1
      have h5 := hq' i h2
      rw [Pi.add_apply]
      omega
    · rw [Pi.add_apply, hf, hf', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, polyEval, map_add]
      ring
  | smul c f _ h =>
    obtain ⟨q, hq, hf⟩ := h
    refine ⟨c • q, fun i hi ↦ ?_, fun y ↦ ?_⟩
    · have h1 : q i ≠ 0 := fun h ↦ hi (by simp [h])
      have h2 := MvPolynomial.totalDegree_smul_le c (q i)
      have h3 := hq i h1
      rw [Pi.smul_apply]
      omega
    · rw [Pi.smul_apply, hf, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, polyEval, MvPolynomial.smul_eval]
      ring

end Comb

/-- **Noether normalization with control of the degrees.** After a linear change of variables every
polynomial of degree at most `k` is, on `S`, a combination of finitely many polynomials `g i` with
coefficients that are polynomials in the first `r` variables, without increase of the degree; and
these variables are independent on `S`. -/
theorem exists_linear_normalization_degree {S : Set (Cn m)} (hS : S.Nonempty) :
    ∃ (r : ℕ) (π : Cn m →L[ℂ] Cn r) (s : ℕ) (g : Fin s → MvPolynomial (Fin m) ℂ),
      Function.Surjective π ∧
      (∀ q : MvPolynomial (Fin r) ℂ, (∀ y ∈ S, polyEval q (π y) = 0) → q = 0) ∧
      ∀ (k : ℕ) (p : MvPolynomial (Fin m) ℂ), p.totalDegree ≤ k →
        ∃ q : Fin s → MvPolynomial (Fin r) ℂ,
          (∀ i, q i ≠ 0 → (q i).totalDegree + (g i).totalDegree ≤ k) ∧
          ∀ y ∈ S, polyEval p y = ∑ i, polyEval (q i) (π y) * polyEval (g i) y := by
  obtain ⟨r, π, G, hπ, hGf, hG, h⟩ := (isGenerating_id (S := S)).exists_independent hS
    Function.surjective_id (Set.finite_singleton 1)
  obtain ⟨s, g, -, rfl⟩ := hGf.fin_param
  refine ⟨r, π, s, g, hπ, h, fun k p hp ↦ ?_⟩
  obtain ⟨q, hq, hpq⟩ := exists_eq_sum_of_mem_combSpan g (hG k p hp)
  exact ⟨q, hq, fun y hy ↦ hpq ⟨y, hy⟩⟩

/-- The polynomials on `S` and on the smallest algebraic set that contains it. -/
theorem polyDim_zariskiHull (S : Set (Cn m)) (k : ℕ) :
    polyDim (zariskiHull S) k = polyDim S k := by
  have hker : LinearMap.ker (evalOn (zariskiHull S)) = LinearMap.ker (evalOn S) := by
    ext p
    simp only [LinearMap.mem_ker, funext_iff, Subtype.forall]
    exact ⟨fun h y hy ↦ h y fun q hq ↦ hq y hy, fun h y hy ↦ hy p h⟩
  have h (X : Set (Cn m)) : polyDim X k = Module.finrank ℂ
      (_ ⧸ (LinearMap.ker (evalOn X)).comap (MvPolynomial.restrictTotalDegree (Fin m) ℂ k).subtype)
      := by
    rw [polyDim, polySpaceOn, ← LinearMap.range_domRestrict,
      ← (LinearMap.quotKerEquivRange _).finrank_eq, LinearMap.ker_domRestrict]
  rw [h, h, hker]

end Pluripotential
