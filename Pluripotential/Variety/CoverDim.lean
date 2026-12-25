/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Defs
public import TauCeti.Algebra.MvPolynomial.Degrees
public import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Dimensions of the spaces of polynomials on a branched covering

Let `X ⊆ ℂᵐ` be finite over `ℂⁿ`, with `d` points over the general point of `ℂⁿ`
(`IsElimination`). The space of the polynomials of degree at most `k` on `X` has dimension
`d kⁿ / n! + O(kⁿ⁻¹)`, and the multiples of `(D ∘ π) ^ j` have codimension `O((j + 1) kⁿ⁻¹)`.
See `blueprint/M18_Varieties.md`, section 1.4.

The part of `X` where `D ∘ π` does not vanish gives the main term: there the polynomials are, up to
a common denominator, the combinations of `1, y₀, …, y₀ ^ (d - 1)` with coefficients in the
polynomials on `ℂⁿ`. On the rest of `X` the coefficients are polynomials modulo `D`, and the
dimension is `O(kⁿ⁻¹)`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

/-! ### Binomial coefficients -/

/-- The dimension of the space of the polynomials of degree at most `k` on `ℂⁿ`. -/
lemma finrank_restrictTotalDegree_fin (n k : ℕ) :
    Module.finrank ℂ (MvPolynomial.restrictTotalDegree (Fin n) ℂ k) = (k + n).choose n := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]

/-- `kⁿ / n!` is a lower bound for the number of monomials. -/
lemma pow_div_factorial_le_choose (n k : ℕ) :
    (k : ℝ) ^ n / n.factorial ≤ ((k + n).choose n : ℝ) := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  have h1 := Nat.pow_succ_le_ascFactorial (k + 1) n
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at h1
  exact_mod_cast (Nat.pow_le_pow_left k.le_succ n).trans h1

/-- The number of monomials is at most `kⁿ / n! + O(kⁿ⁻¹)`, also after a translation of `k`. -/
lemma exists_choose_add_le (n b : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
    ((k + b + n).choose n : ℝ) ≤ (k : ℝ) ^ n / n.factorial + C * ((k : ℝ) ^ n / k) := by
  refine ⟨(b + n) * n * (1 + b + n) ^ (n - 1), by positivity, fun k hk ↦ ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ((k + b + n).choose n : ℝ) ≤ ((k : ℝ) + b + n) ^ n / n.factorial := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    have := Nat.ascFactorial_le_pow_add (k + b) n
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h2 : ((k : ℝ) + b + n) ^ n - (k : ℝ) ^ n ≤
      (b + n) * n * (1 + b + n) ^ (n - 1) * ((k : ℝ) ^ n / k) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have h3 := (le_abs_self _).trans (abs_pow_sub_pow_le ((k : ℝ) + b + n) k n)
    have h4 : max |(k : ℝ) + b + n| |(k : ℝ)| ≤ (1 + b + n) * k := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have : (0 : ℝ) ≤ b + n := by positivity
      refine max_le ?_ ?_ <;> nlinarith
    have h5 : (k : ℝ) ^ n / k = (k : ℝ) ^ (n - 1) := by
      rw [div_eq_iff (by positivity), ← pow_succ, Nat.sub_add_cancel hn]
    rw [h5]
    refine h3.trans ?_
    have h6 : |(k : ℝ) + b + n - k| = b + n := by
      rw [show (k : ℝ) + b + n - k = b + n by ring, abs_of_nonneg (by positivity)]
    rw [h6]
    calc ((b : ℝ) + n) * n * max |(k : ℝ) + b + n| |(k : ℝ)| ^ (n - 1)
        ≤ (b + n) * n * ((1 + b + n) * k) ^ (n - 1) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have h7 : (((k : ℝ) + b + n) ^ n - (k : ℝ) ^ n) / n.factorial ≤
      (b + n) * n * (1 + b + n) ^ (n - 1) * ((k : ℝ) ^ n / k) := by
    refine (div_le_self ?_ (by exact_mod_cast n.factorial_pos)).trans h2
    refine sub_nonneg.2 (pow_le_pow_left₀ (by positivity) ?_ n)
    have : (0 : ℝ) ≤ b + n := by positivity
    linarith
  rw [sub_div] at h7
  linarith

/-- The number of the monomials of degree between `k - e` and `k` is `O(e kⁿ⁻¹)`. -/
lemma exists_choose_le_choose_sub (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k e : ℕ, 1 ≤ k →
    ((k + n).choose n : ℝ) ≤ ((k - e + n).choose n : ℝ) + C * e * ((k : ℝ) ^ n / k) := by
  rcases n with _ | n
  · exact ⟨0, le_rfl, fun k e _ ↦ by simp⟩
  have h (k e : ℕ) : (k + (n + 1)).choose (n + 1) ≤
      (k - e + (n + 1)).choose (n + 1) + e * (k + n).choose n := by
    induction e with
    | zero => simp
    | succ e ih =>
      refine ih.trans ?_
      rcases Nat.eq_zero_or_pos (k - e) with h0 | h0
      · rw [show k - (e + 1) = k - e by omega]
        gcongr
        omega
      · obtain ⟨l, hl⟩ : ∃ l, k - e = l + 1 := ⟨k - e - 1, by omega⟩
        rw [show k - (e + 1) = l by omega, hl, show l + 1 + (n + 1) = l + (n + 1) + 1 by ring,
          Nat.choose_succ_succ', add_mul, one_mul]
        have : (l + (n + 1)).choose n ≤ (k + n).choose n := Nat.choose_le_choose n (by omega)
        omega
  refine ⟨(1 + n) ^ n, by positivity, fun k e hk ↦ ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ((k + n).choose n : ℝ) ≤ (1 + n) ^ n * ((k : ℝ) ^ (n + 1) / k) := by
    have h2 : (k : ℝ) ^ (n + 1) / k = (k : ℝ) ^ n := by
      rw [div_eq_iff (by positivity), pow_succ]
    rw [h2, ← mul_pow]
    calc ((k + n).choose n : ℝ) ≤ ((k : ℝ) + n) ^ n := by exact_mod_cast Nat.choose_le_pow _ _
      _ ≤ _ := by
        gcongr
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h3 : ((k + (n + 1)).choose (n + 1) : ℝ) ≤
      (k - e + (n + 1)).choose (n + 1) + e * (k + n).choose n := by exact_mod_cast h k e
  refine h3.trans ?_
  rw [mul_comm _ (e : ℝ), mul_assoc]
  gcongr

/-! ### Linear algebra of spaces of functions -/

section LinearAlgebra

variable {Y : Type*}

/-- The combinations of finitely many functions with coefficients in a space of functions. -/
lemma finrank_le_card_mul {ι : Type*} [Fintype ι] (M V : Submodule ℂ (Y → ℂ))
    [FiniteDimensional ℂ M] (g : ι → Y → ℂ)
    (h : ∀ f ∈ V, ∃ u : ι → Y → ℂ, (∀ i, u i ∈ M) ∧ ∀ y, f y = ∑ i, u i y * g i y) :
    Module.finrank ℂ V ≤ Fintype.card ι * Module.finrank ℂ M := by
  let Φ : (ι → M) →ₗ[ℂ] (Y → ℂ) :=
    ∑ i, (LinearMap.mulRight ℂ (g i)).comp (M.subtype.comp (LinearMap.proj i))
  have hV : V ≤ LinearMap.range Φ := by
    intro f hf
    obtain ⟨u, hu, hfu⟩ := h f hf
    refine ⟨fun i ↦ ⟨u i, hu i⟩, ?_⟩
    ext y
    simp [Φ, hfu]
  calc Module.finrank ℂ V ≤ Module.finrank ℂ (LinearMap.range Φ) := Submodule.finrank_mono hV
    _ ≤ Module.finrank ℂ (ι → M) := LinearMap.finrank_range_le Φ
    _ = _ := by rw [Module.finrank_pi_fintype]; simp

/-- Functions on a union: the dimension is at most the sum of the dimensions of the
restrictions. -/
lemma finrank_le_add_of_restrict {Z₁ Z₂ : Type*} (V : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ V]
    (i₁ : Z₁ → Y) (i₂ : Z₂ → Y) (h : ∀ y, y ∈ Set.range i₁ ∨ y ∈ Set.range i₂) :
    Module.finrank ℂ V ≤ Module.finrank ℂ (V.map (LinearMap.funLeft ℂ ℂ i₁)) +
      Module.finrank ℂ (V.map (LinearMap.funLeft ℂ ℂ i₂)) := by
  let ρ := (LinearMap.funLeft ℂ ℂ i₁).prod (LinearMap.funLeft ℂ ℂ i₂)
  have hρ : Function.Injective ρ := by
    intro f f' hf
    ext y
    rcases h y with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact congr_fun (congr_arg Prod.fst hf) z
    · exact congr_fun (congr_arg Prod.snd hf) z
  have hle : V.map ρ ≤ (V.map (LinearMap.funLeft ℂ ℂ i₁)).prod
      (V.map (LinearMap.funLeft ℂ ℂ i₂)) := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf, rfl⟩, ⟨f, hf, rfl⟩⟩
  have : FiniteDimensional ℂ ((V.map (LinearMap.funLeft ℂ ℂ i₁)).prod
      (V.map (LinearMap.funLeft ℂ ℂ i₂))) := (Submodule.prodEquiv _ _).symm.finiteDimensional
  rw [(Submodule.equivMapOfInjective ρ hρ V).finrank_eq, ← Module.finrank_prod,
    ← (Submodule.prodEquiv _ _).finrank_eq]
  exact Submodule.finrank_mono hle

/-- Multiplication by a function without zeros does not change the dimension. -/
lemma finrank_map_mulLeft (V : Submodule ℂ (Y → ℂ)) (g : Y → ℂ) (hg : ∀ y, g y ≠ 0) :
    Module.finrank ℂ (V.map (LinearMap.mulLeft ℂ g)) = Module.finrank ℂ V := by
  refine ((Submodule.equivMapOfInjective _ (fun f f' h ↦ ?_) V).finrank_eq).symm
  ext y
  have := congr_fun h y
  simpa [hg y] using this

end LinearAlgebra

/-! ### Polynomials composed with a linear map -/

/-- The composition of a polynomial with a linear map is a polynomial, and the degree does not
increase. -/
lemma exists_polyEval_comp (π : Cn m →L[ℂ] Cn n) (q : MvPolynomial (Fin n) ℂ) :
    ∃ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ q.totalDegree ∧
      ∀ y, polyEval p y = polyEval q (π y) := by
  let L (j : Fin n) : MvPolynomial (Fin m) ℂ :=
    ∑ i, .C (π (EuclideanSpace.single i 1) j) * .X i
  have hL (j : Fin n) (y : Cn m) : polyEval (L j) y = π y j := by
    have hy : y = ∑ i, y i • EuclideanSpace.single i (1 : ℂ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy]
    simp [L, polyEval, mul_comm]
  refine ⟨MvPolynomial.aeval L q, ?_, fun y ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_aeval_le (D := 1) q fun j _ ↦ ?_).trans_eq (mul_one _)
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · induction q using MvPolynomial.induction_on with
    | C a => simp [polyEval]
    | add p q hp hq =>
      simp only [polyEval, map_add] at hp hq ⊢
      rw [hp, hq]
    | mul_X p j hp =>
      have := hL j y
      simp only [polyEval, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at hp this ⊢
      rw [hp, this]

/-- The functions `q ∘ π` on `Y`, for the polynomials `q`. -/
private def pullback (Y : Set (Cn m)) (π : Cn m →L[ℂ] Cn n) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] (Y → ℂ) where
  toFun q y := polyEval q (π y)
  map_add' p q := by ext y; simp [polyEval]
  map_smul' c p := by ext y; simp [polyEval]

/-- Restriction of the polynomials to a smaller set. -/
lemma map_funLeft_polySpaceOn {X Y : Set (Cn m)} (h : Y ⊆ X) (k : ℕ) :
    (polySpaceOn X k).map (LinearMap.funLeft ℂ ℂ (Set.inclusion h)) = polySpaceOn Y k := by
  rw [polySpaceOn, ← Submodule.map_comp]
  rfl

/-- The space of the polynomials of degree at most `k` on `X` has finite dimension. -/
instance (X : Set (Cn m)) (k : ℕ) : FiniteDimensional ℂ (polySpaceOn X k) :=
  Module.Finite.map _ _

/-- If a polynomial in `π y` that vanishes on `X` is zero, then there are at least as many
independent functions on `X` as polynomials on `ℂⁿ`. -/
lemma choose_le_polyDim {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n}
    (hind : ∀ q : MvPolynomial (Fin n) ℂ, (∀ y ∈ X, polyEval q (π y) = 0) → q = 0) (k : ℕ) :
    (k + n).choose n ≤ polyDim X k := by
  rw [← finrank_restrictTotalDegree_fin, polyDim]
  let f := (pullback X π).domRestrict (MvPolynomial.restrictTotalDegree (Fin n) ℂ k)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    exact fun q hq ↦ Subtype.ext (hind q fun y hy ↦ congr_fun hq ⟨y, hy⟩)
  rw [← LinearMap.finrank_range_of_inj hf]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨⟨q, hq⟩, rfl⟩
  obtain ⟨p, hp, hpq⟩ := exists_polyEval_comp π q
  exact ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).2
    (hp.trans ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hq)), funext fun y ↦ hpq y⟩

/-- On `X`, every polynomial of degree at most `k` is a combination of the `g i` with coefficients
that are polynomials of degree at most `k` in `π y`. -/
@[expose] def IsGeneratedBy (X : Set (Cn m)) (π : Cn m →L[ℂ] Cn n) {s : ℕ}
    (g : Fin s → MvPolynomial (Fin m) ℂ) : Prop :=
  ∀ (k : ℕ) (p : MvPolynomial (Fin m) ℂ), p.totalDegree ≤ k →
    ∃ q : Fin s → MvPolynomial (Fin n) ℂ, (∀ i, (q i).totalDegree ≤ k) ∧
      ∀ y ∈ X, polyEval p y = ∑ i, polyEval (q i) (π y) * polyEval (g i) y

/-- If the polynomials on `X` are generated by `s` functions, the dimension is at most `s` times
that for `ℂⁿ`. -/
lemma polyDim_le_mul_choose {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {s : ℕ}
    {g : Fin s → MvPolynomial (Fin m) ℂ} (hgen : IsGeneratedBy X π g) (k : ℕ) :
    polyDim X k ≤ s * (k + n).choose n := by
  let M := (MvPolynomial.restrictTotalDegree (Fin n) ℂ k).map (pullback X π)
  have h := finrank_le_card_mul M (polySpaceOn X k) (fun i ↦ evalOn X (g i)) ?_
  · rw [Fintype.card_fin] at h
    refine h.trans (Nat.mul_le_mul_left s ?_)
    rw [← finrank_restrictTotalDegree_fin]
    exact Submodule.finrank_map_le _ _
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := hgen k p ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hp)
    exact ⟨fun i ↦ pullback X π (q i), fun i ↦
      ⟨q i, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (hq i), rfl⟩, fun y ↦ hpq y y.property⟩

/-! ### The part of `X` over the zeros of `D` -/

/-- On the zeros of `D ∘ π`, the polynomials in `π y` are polynomials modulo `D`. -/
private lemma finrank_map_pullback_add_le (X : Set (Cn m)) (π : Cn m →L[ℂ] Cn n)
    {D : MvPolynomial (Fin n) ℂ} (hD : D ≠ 0) {k : ℕ} (hk : D.totalDegree ≤ k) :
    Module.finrank ℂ ((MvPolynomial.restrictTotalDegree (Fin n) ℂ k).map
      (pullback {y | y ∈ X ∧ polyEval D (π y) = 0} π)) + (k - D.totalDegree + n).choose n ≤
      (k + n).choose n := by
  set f := (pullback {y | y ∈ X ∧ polyEval D (π y) = 0} π).domRestrict
    (MvPolynomial.restrictTotalDegree (Fin n) ℂ k)
  rw [← LinearMap.range_domRestrict, ← finrank_restrictTotalDegree_fin n k,
    ← LinearMap.finrank_range_add_finrank_ker f, ← finrank_restrictTotalDegree_fin]
  refine Nat.add_le_add_left ?_ _
  have hmem (q : MvPolynomial.restrictTotalDegree (Fin n) ℂ (k - D.totalDegree)) :
      D * (q : MvPolynomial (Fin n) ℂ) ∈ MvPolynomial.restrictTotalDegree (Fin n) ℂ k := by
    have h1 := (MvPolynomial.mem_restrictTotalDegree _ _ _).1 q.property
    have h2 := MvPolynomial.totalDegree_mul D (q : MvPolynomial (Fin n) ℂ)
    rw [MvPolynomial.mem_restrictTotalDegree]
    omega
  let g : MvPolynomial.restrictTotalDegree (Fin n) ℂ (k - D.totalDegree) →ₗ[ℂ]
      LinearMap.ker f :=
    (((LinearMap.mulLeft ℂ D).comp (Submodule.subtype _)).codRestrict _ hmem).codRestrict _
      fun q ↦ by
        ext y
        have : polyEval D (π y) = 0 := y.property.2
        simp only [f, LinearMap.domRestrict_apply]
        change polyEval (D * (q : MvPolynomial (Fin n) ℂ)) (π y) = 0
        rw [polyEval, map_mul, ← polyEval, this, zero_mul]
  refine LinearMap.finrank_le_finrank_of_injective (f := g) fun q q' h ↦ ?_
  have h1 : D * (q : MvPolynomial (Fin n) ℂ) = D * q' :=
    congr_arg (fun u : LinearMap.ker f ↦ ((u : MvPolynomial.restrictTotalDegree (Fin n) ℂ k) :
      MvPolynomial (Fin n) ℂ)) h
  exact Subtype.ext (mul_left_cancel₀ hD h1)

/-- The dimension of the space of polynomials on the zeros of `D ∘ π` is `O(kⁿ⁻¹)`. -/
lemma exists_polyDim_zero_le {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n}
    {D : MvPolynomial (Fin n) ℂ} (hD : D ≠ 0) {s : ℕ} {g : Fin s → MvPolynomial (Fin m) ℂ}
    (hgen : IsGeneratedBy X π g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      (polyDim {y | y ∈ X ∧ polyEval D (π y) = 0} k : ℝ) ≤ C * ((k : ℝ) ^ n / k) := by
  obtain ⟨C, hC, h⟩ := exists_choose_le_choose_sub n
  set Z := {y | y ∈ X ∧ polyEval D (π y) = 0}
  set e := D.totalDegree
  refine ⟨s * (C * e + e), by positivity, fun k hk ↦ ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let M := (MvPolynomial.restrictTotalDegree (Fin n) ℂ k).map (pullback Z π)
  have h1 : polyDim Z k ≤ s * Module.finrank ℂ M := by
    have h := finrank_le_card_mul M (polySpaceOn Z k) (fun i ↦ evalOn Z (g i)) ?_
    · rwa [Fintype.card_fin] at h
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := hgen k p ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hp)
    exact ⟨fun i ↦ pullback Z π (q i), fun i ↦
      ⟨q i, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (hq i), rfl⟩, fun y ↦ hpq y y.property.1⟩
  have h2 : (Module.finrank ℂ M : ℝ) ≤ (C * e + e) * ((k : ℝ) ^ n / k) := by
    have h3 := h k e hk
    rcases le_or_gt e k with hek | hek
    · have h4 : (Module.finrank ℂ M : ℝ) + (k - e + n).choose n ≤ (k + n).choose n := by
        exact_mod_cast finrank_map_pullback_add_le X π hD hek
      have : 0 ≤ (e : ℝ) * ((k : ℝ) ^ n / k) := by positivity
      linarith
    · have h4 : (Module.finrank ℂ M : ℝ) ≤ (k + n).choose n := by
        rw [← finrank_restrictTotalDegree_fin]
        exact_mod_cast Submodule.finrank_map_le _ _
      have h5 : (1 : ℝ) ≤ e * ((k : ℝ) ^ n / k) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
        have h6 : (k : ℝ) ≤ e := by exact_mod_cast hek.le
        have h7 : (1 : ℝ) ≤ (k : ℝ) ^ n := one_le_pow₀ hk'
        nlinarith
      rw [Nat.sub_eq_zero_of_le hek.le, zero_add, Nat.choose_self, Nat.cast_one] at h3
      linarith
  calc (polyDim Z k : ℝ) ≤ s * Module.finrank ℂ M := by exact_mod_cast h1
    _ ≤ s * ((C * e + e) * ((k : ℝ) ^ n / k)) := by gcongr
    _ = _ := by ring

/-! ### The general fibre -/

/-- The polynomial in one variable that is obtained from `P` at the point `z` of `ℂⁿ`. -/
@[expose] noncomputable def specialize (P : Polynomial (MvPolynomial (Fin n) ℂ)) (z : Cn n) :
    Polynomial ℂ :=
  P.map (MvPolynomial.eval fun i ↦ z i)

/-- The conclusion of `exists_elimination` for the set `X`: where `D ≠ 0`, the polynomial `P` has
simple roots, as many as its degree, and `y₀` is a bijection from the points of `X` over `z` to the
roots of `P` at `z`. -/
structure IsElimination (X : Set (Cn m)) (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ)
    (y₀ : MvPolynomial (Fin m) ℂ) (P : Polynomial (MvPolynomial (Fin n) ℂ))
    (Q : Fin m → Polynomial (MvPolynomial (Fin n) ℂ)) : Prop where
  ne_zero : D ≠ 0
  one_le : 1 ≤ P.natDegree
  natDegree_specialize : ∀ z, polyEval D z ≠ 0 → (specialize P z).natDegree = P.natDegree
  separable : ∀ z, polyEval D z ≠ 0 → (specialize P z).Separable
  eval_eq_zero : ∀ y ∈ X, polyEval D (π y) ≠ 0 → (specialize P (π y)).eval (polyEval y₀ y) = 0
  coord_eq : ∀ y ∈ X, polyEval D (π y) ≠ 0 → ∀ i,
    y i = (specialize (Q i) (π y)).eval (polyEval y₀ y) / polyEval D (π y)
  exists_mem : ∀ (z : Cn n) (t : ℂ), polyEval D z ≠ 0 → (specialize P z).eval t = 0 →
    ∃ y ∈ X, π y = z ∧ polyEval y₀ y = t

section Fibre

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ}
  {y₀ : MvPolynomial (Fin m) ℂ} {P : Polynomial (MvPolynomial (Fin n) ℂ)}
  {Q : Fin m → Polynomial (MvPolynomial (Fin n) ℂ)}

/-- The roots of `P` over a point where `D ≠ 0`. -/
lemma IsElimination.exists_roots (h : IsElimination X π D y₀ P Q) {z : Cn n}
    (hz : polyEval D z ≠ 0) : ∃ t : Fin P.natDegree → ℂ, Function.Injective t ∧
      ∀ s, (specialize P z).eval s = 0 ↔ ∃ i, t i = s := by
  classical
  have hd := h.natDegree_specialize z hz
  have h0 : specialize P z ≠ 0 := by
    intro h0
    have := h.one_le
    rw [← hd, h0, Polynomial.natDegree_zero] at this
    omega
  have hcard : (specialize P z).roots.toFinset.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (h.separable z hz)), ← hd]
    exact (Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _))
  let e := (Finset.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ e i, Subtype.val_injective.comp e.injective, fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · refine ⟨e.symm ⟨s, ?_⟩, by simp⟩
    rw [Multiset.mem_toFinset]
    exact (Polynomial.mem_roots h0).2 hs
  · rintro ⟨i, rfl⟩
    exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 (e i).property)

/-- The powers `y₀ ^ i`, `i < d`, are independent over the polynomials on `ℂⁿ`, on the part of `X`
where `D ∘ π` does not vanish. -/
private lemma IsElimination.eq_zero_of_sum_eq_zero (h : IsElimination X π D y₀ P Q)
    {q : Fin P.natDegree → MvPolynomial (Fin n) ℂ}
    (hq : ∀ y ∈ goodPart X π D, ∑ i, polyEval (q i) (π y) * polyEval y₀ y ^ (i : ℕ) = 0) :
    q = 0 := by
  have h1 (z : Cn n) (hz : polyEval D z ≠ 0) (i) : polyEval (q i) z = 0 := by
    obtain ⟨t, ht, hts⟩ := h.exists_roots hz
    have h2 : (fun i ↦ polyEval (q i) z) = 0 := by
      refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero ht fun j ↦ ?_
      obtain ⟨y, hy, rfl, hyt⟩ := h.exists_mem z (t j) hz ((hts _).2 ⟨j, rfl⟩)
      rw [← hyt]
      exact hq y ⟨hy, hz⟩
    exact congr_fun h2 i
  funext i
  have h3 : D * q i = 0 := by
    refine MvPolynomial.funext fun z ↦ ?_
    have h4 := h1 (WithLp.toLp 2 z) (i := i)
    simp only [polyEval] at h4
    rw [map_mul, map_zero, mul_eq_zero]
    exact or_iff_not_imp_left.2 h4
  exact (mul_eq_zero.1 h3).resolve_left h.ne_zero

/-- Lower bound for the dimension on the good part. -/
private lemma IsElimination.mul_choose_le (h : IsElimination X π D y₀ P Q) {l : ℕ}
    (hl : P.natDegree * y₀.totalDegree ≤ l) :
    P.natDegree * (l - P.natDegree * y₀.totalDegree + n).choose n ≤
      polyDim (goodPart X π D) l := by
  set d := P.natDegree
  set G := goodPart X π D
  let R := MvPolynomial.restrictTotalDegree (Fin n) ℂ (l - d * y₀.totalDegree)
  let Φ : (Fin d → R) →ₗ[ℂ] (G → ℂ) := ∑ i : Fin d,
    (LinearMap.mulRight ℂ (evalOn G y₀ ^ (i : ℕ))).comp
      ((pullback G π).comp (R.subtype.comp (LinearMap.proj i)))
  have hΦ (q : Fin d → R) (y : G) :
      Φ q y = ∑ i, polyEval (q i) (π y) * polyEval y₀ y ^ (i : ℕ) := by
    simp only [Φ, LinearMap.sum_apply, Finset.sum_apply]
    rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have h1 := h.eq_zero_of_sum_eq_zero (q := fun i ↦ (q i : MvPolynomial (Fin n) ℂ))
      fun y hy ↦ (hΦ q ⟨y, hy⟩).symm.trans (congr_fun hq _)
    exact funext fun i ↦ Subtype.ext (congr_fun h1 i)
  have hfin : Module.finrank ℂ (Fin d → R) = d * (l - d * y₀.totalDegree + n).choose n := by
    rw [Module.finrank_pi_fintype]
    simp [R, finrank_restrictTotalDegree_fin]
  rw [← hfin, ← LinearMap.finrank_range_of_inj hinj]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨q, rfl⟩
  choose p hp hpq using fun i ↦ exists_polyEval_comp π (q i : MvPolynomial (Fin n) ℂ)
  refine ⟨∑ i, p i * y₀ ^ (i : ℕ), ?_, funext fun y ↦ ?_⟩
  · refine (MvPolynomial.mem_restrictTotalDegree _ _ _).2
      (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_)
    have h1 := MvPolynomial.totalDegree_mul (p i) (y₀ ^ (i : ℕ))
    have h2 := MvPolynomial.totalDegree_pow y₀ (i : ℕ)
    have h3 := (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (q i).property
    have h4 := hp i
    have h5 : (i : ℕ) * y₀.totalDegree ≤ d * y₀.totalDegree := Nat.mul_le_mul_right _ i.isLt.le
    omega
  · rw [hΦ]
    change polyEval _ _ = _
    simp only [← hpq]
    simp [polyEval]

/-- Pseudo-division of polynomials. -/
private lemma exists_pseudoDiv {O : Type*} [CommRing O] {P : Polynomial O} (hP : 1 ≤ P.natDegree)
    (R : Polynomial O) : ∃ (M : ℕ) (A B : Polynomial O),
      Polynomial.C P.leadingCoeff ^ M * R = P * A + B ∧ B.natDegree < P.natDegree := by
  open Polynomial in
  induction hN : R.natDegree using Nat.strong_induction_on generalizing R with
  | ind N ih =>
    subst hN
    rcases lt_or_ge R.natDegree P.natDegree with hR | hR
    · exact ⟨0, 0, R, by simp, hR⟩
    set R' := C P.leadingCoeff * R - C R.leadingCoeff * X ^ (R.natDegree - P.natDegree) * P
      with hR'
    have h1 : R'.natDegree ≤ R.natDegree := by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
      refine natDegree_mul_le.trans ?_
      have := natDegree_C_mul_X_pow_le R.leadingCoeff (R.natDegree - P.natDegree)
      omega
    have h2 : R'.coeff R.natDegree = 0 := by
      have h3 : (C R.leadingCoeff * X ^ (R.natDegree - P.natDegree) * P).coeff R.natDegree =
          R.leadingCoeff * P.leadingCoeff := by
        rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (Nat.sub_le _ _),
          Nat.sub_sub_self hR]
        rfl
      rw [hR', coeff_sub, coeff_C_mul, h3, mul_comm, sub_eq_zero]
      rfl
    have h4 := natDegree_le_pred h1 h2
    obtain ⟨M, A, B, hAB, hB⟩ := ih _ (by omega) R' rfl
    refine ⟨M + 1, A + C P.leadingCoeff ^ M * (C R.leadingCoeff *
      X ^ (R.natDegree - P.natDegree)), B, ?_, hB⟩
    have h5 : C P.leadingCoeff ^ M * (C P.leadingCoeff * R) = C P.leadingCoeff ^ M * R' +
        C P.leadingCoeff ^ M * (C R.leadingCoeff * X ^ (R.natDegree - P.natDegree) * P) := by
      rw [hR']; ring
    rw [pow_succ, mul_assoc, h5, hAB]
    ring

/-- A polynomial on `X` is a polynomial in `y₀` with a power of `D` as denominator. -/
private lemma IsElimination.exists_pow_mul_eq (h : IsElimination X π D y₀ P Q)
    (p : MvPolynomial (Fin m) ℂ) : ∃ (M : ℕ) (R : Polynomial (MvPolynomial (Fin n) ℂ)),
      ∀ y ∈ goodPart X π D,
        polyEval D (π y) ^ M * polyEval p y = (specialize R (π y)).eval (polyEval y₀ y) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, .C (.C a), fun y _ ↦ by simp [specialize, polyEval]⟩
  | add p q hp hq =>
    obtain ⟨M, R, hR⟩ := hp
    obtain ⟨M', R', hR'⟩ := hq
    refine ⟨M + M', .C D ^ M' * R + .C D ^ M * R', fun y hy ↦ ?_⟩
    have h1 := hR y hy
    have h2 := hR' y hy
    simp only [specialize, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C] at h1 h2 ⊢
    rw [← h1, ← h2]
    simp only [polyEval, map_add]
    ring
  | mul_X p j hp =>
    obtain ⟨M, R, hR⟩ := hp
    refine ⟨M + 1, R * Q j, fun y hy ↦ ?_⟩
    have h1 := hR y hy
    have h2 := h.coord_eq y hy.1 hy.2 j
    rw [eq_div_iff hy.2] at h2
    simp only [specialize, Polynomial.map_mul, Polynomial.eval_mul] at h1 h2 ⊢
    rw [← h1, ← h2]
    simp only [polyEval, map_mul, MvPolynomial.eval_X]
    ring

/-- A polynomial on `X` is, up to a denominator, a combination of `1, y₀, …, y₀ ^ (d - 1)`. -/
private lemma IsElimination.exists_mul_eq_sum (h : IsElimination X π D y₀ P Q)
    (p : MvPolynomial (Fin m) ℂ) : ∃ (E : MvPolynomial (Fin n) ℂ)
      (r : Fin P.natDegree → MvPolynomial (Fin n) ℂ),
      (∀ z, polyEval D z ≠ 0 → polyEval E z ≠ 0) ∧ ∀ y ∈ goodPart X π D,
        polyEval E (π y) * polyEval p y =
          ∑ i, polyEval (r i) (π y) * polyEval y₀ y ^ (i : ℕ) := by
  obtain ⟨M, R, hR⟩ := h.exists_pow_mul_eq p
  obtain ⟨N, A, B, hAB, hB⟩ := exists_pseudoDiv h.one_le R
  refine ⟨P.leadingCoeff ^ N * D ^ M, fun i ↦ B.coeff i, fun z hz ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 : polyEval P.leadingCoeff z ≠ 0 := by
      have h2 : (specialize P z).leadingCoeff ≠ 0 := by
        rw [Polynomial.leadingCoeff_ne_zero]
        intro h0
        have h3 := h.natDegree_specialize z hz
        have := h.one_le
        rw [h0, Polynomial.natDegree_zero] at h3
        omega
      rwa [Polynomial.leadingCoeff, h.natDegree_specialize z hz, specialize,
        Polynomial.coeff_map] at h2
    simp only [polyEval, map_mul, map_pow] at h1 hz ⊢
    exact mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ hz)
  · have h1 := congr_arg (fun S ↦ (specialize S (π y)).eval (polyEval y₀ y)) hAB
    have h2 := h.eval_eq_zero y hy.1 hy.2
    simp only [specialize, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C] at h1 h2
    have h3 := hR y hy
    rw [specialize] at h3
    rw [← h3, h2, zero_mul, zero_add, Polynomial.eval_eq_sum_range'
      (Polynomial.natDegree_map_le.trans_lt hB), Finset.sum_range] at h1
    simp only [Polynomial.coeff_map] at h1
    simp only [polyEval, map_mul, map_pow] at h1 ⊢
    rw [← h1]
    ring

/-- Upper bound for the dimension on the good part. -/
private lemma IsElimination.exists_polyDim_goodPart_le (h : IsElimination X π D y₀ P Q) {s : ℕ}
    {g : Fin s → MvPolynomial (Fin m) ℂ} (hgen : IsGeneratedBy X π g) :
    ∃ b : ℕ, ∀ k, polyDim (goodPart X π D) k ≤ P.natDegree * (k + b + n).choose n := by
  classical
  choose E r hE hEr using fun j ↦ h.exists_mul_eq_sum (g j)
  set G := goodPart X π D
  let r' (j : Fin s) (i : Fin P.natDegree) := (∏ l ∈ Finset.univ.erase j, E l) * r j i
  let F := ∏ j, E j
  have hF (y : G) : polyEval F (π y) ≠ 0 := by
    simp only [F, polyEval, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ ↦ hE j _ y.property.2
  have hFg (j : Fin s) (y : G) : polyEval F (π y) * polyEval (g j) y =
      ∑ i, polyEval (r' j i) (π y) * polyEval y₀ y ^ (i : ℕ) := by
    have h1 := hEr j y y.property
    have h2 : F = (∏ l ∈ Finset.univ.erase j, E l) * E j :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
    simp only [polyEval, r', map_mul, h2] at h1 ⊢
    rw [mul_assoc, h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  set b := ∑ j, ∑ i, (r' j i).totalDegree
  have hrb (j i) : (r' j i).totalDegree ≤ b :=
    (Finset.single_le_sum (f := fun i ↦ (r' j i).totalDegree) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum
        (f := fun j ↦ ∑ i, (r' j i).totalDegree) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  refine ⟨b, fun k ↦ ?_⟩
  let M := (MvPolynomial.restrictTotalDegree (Fin n) ℂ (k + b)).map (pullback G π)
  have h1 := finrank_le_card_mul M ((polySpaceOn G k).map (LinearMap.mulLeft ℂ (pullback G π F)))
    (fun i : Fin P.natDegree ↦ evalOn G y₀ ^ (i : ℕ)) ?_
  · rw [Fintype.card_fin, finrank_map_mulLeft _ (pullback G π F) hF] at h1
    refine h1.trans (Nat.mul_le_mul_left _ ?_)
    rw [← finrank_restrictTotalDegree_fin]
    exact Submodule.finrank_map_le _ _
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨q, hq, hpq⟩ := hgen k p ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hp)
    refine ⟨fun i ↦ pullback G π (∑ j, q j * r' j i), fun i ↦ ⟨_, ?_, rfl⟩, fun y ↦ ?_⟩
    · refine (MvPolynomial.mem_restrictTotalDegree _ _ _).2
        (MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hq j) (hrb j i))
    · change polyEval F (π y) * polyEval p y =
        ∑ i, polyEval (∑ j, q j * r' j i) (π y) * polyEval y₀ y ^ (i : ℕ)
      rw [hpq y y.property.1, Finset.mul_sum]
      calc ∑ j, polyEval F (π y) * (polyEval (q j) (π y) * polyEval (g j) y)
          = ∑ j, polyEval (q j) (π y) * (polyEval F (π y) * polyEval (g j) y) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j, ∑ i, polyEval (q j) (π y) * polyEval (r' j i) (π y) *
              polyEval y₀ y ^ (i : ℕ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hFg, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [polyEval, map_sum, map_mul, Finset.sum_mul]

/-- The main term is a lower bound for the dimension on the good part, also for the degree
`k - j N`, with an error `O((j + 1) kⁿ⁻¹)`. -/
private lemma IsElimination.exists_le_polyDim_goodPart (h : IsElimination X π D y₀ P Q) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j k : ℕ, 1 ≤ k → j * N ≤ k →
      P.natDegree * ((k : ℝ) ^ n / n.factorial) ≤ polyDim (goodPart X π D) (k - j * N) +
        C * (j + 1) * ((k : ℝ) ^ n / k) := by
  obtain ⟨C, hC, hc⟩ := exists_choose_le_choose_sub n
  set d := P.natDegree
  set a := d * y₀.totalDegree with ha
  refine ⟨d * ((C + 1) * (N + a)), by positivity, fun j k hk hj ↦ ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set x := (k : ℝ) ^ n / k with hx
  have : 0 ≤ x := by positivity
  have h1 := (pow_div_factorial_le_choose n k).trans (hc k (j * N + a) hk)
  have h2 : ((j * N + a : ℕ) : ℝ) ≤ (N + a) * (j + 1) := by
    push_cast
    nlinarith [(by positivity : (0 : ℝ) ≤ N + a * j)]
  have h3 : C * ((j * N + a : ℕ) : ℝ) * x ≤ C * ((N + a) * (j + 1)) * x := by gcongr
  have h4 : ((k - (j * N + a) + n).choose n : ℝ) * d ≤
      polyDim (goodPart X π D) (k - j * N) + d * (((N + a) * (j + 1)) * x) := by
    rcases le_or_gt a (k - j * N) with hl | hl
    · have h5 := h.mul_choose_le hl
      rw [← ha, show k - j * N - a = k - (j * N + a) by omega] at h5
      have h6 : (d : ℝ) * (k - (j * N + a) + n).choose n ≤
          polyDim (goodPart X π D) (k - j * N) := by exact_mod_cast h5
      have : 0 ≤ (d : ℝ) * (((N + a) * (j + 1)) * x) := by positivity
      linarith
    · have h5 : (k : ℝ) ≤ (N + a) * (j + 1) :=
        le_trans (by exact_mod_cast (show k ≤ j * N + a by omega)) h2
      have h6 : (1 : ℝ) ≤ ((N + a) * (j + 1)) * x := by
        rw [hx, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
        have h7 : (1 : ℝ) ≤ (k : ℝ) ^ n := one_le_pow₀ hk'
        nlinarith
      rw [Nat.sub_eq_zero_of_le (by omega), zero_add, Nat.choose_self, Nat.cast_one, one_mul]
      have h8 : (d : ℝ) * 1 ≤ d * (((N + a) * (j + 1)) * x) := by gcongr
      have : (0 : ℝ) ≤ polyDim (goodPart X π D) (k - j * N) := by positivity
      linarith
  have h5 : (d : ℝ) * ((k : ℝ) ^ n / n.factorial) ≤
      d * ((k - (j * N + a) + n).choose n + C * ((N + a) * (j + 1)) * x) := by
    gcongr
    linarith
  calc (d : ℝ) * ((k : ℝ) ^ n / n.factorial)
      ≤ d * ((k - (j * N + a) + n).choose n + C * ((N + a) * (j + 1)) * x) := h5
    _ = ((k - (j * N + a) + n).choose n : ℝ) * d + d * (C * ((N + a) * (j + 1)) * x) := by ring
    _ ≤ polyDim (goodPart X π D) (k - j * N) + d * (((N + a) * (j + 1)) * x) +
        d * (C * ((N + a) * (j + 1)) * x) := by gcongr
    _ = _ := by ring

/-- The dimension on `X` is at most the main term plus `O(kⁿ⁻¹)`. -/
private lemma IsElimination.exists_polyDim_le (h : IsElimination X π D y₀ P Q) {s : ℕ}
    {g : Fin s → MvPolynomial (Fin m) ℂ} (hgen : IsGeneratedBy X π g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → (polyDim X k : ℝ) ≤
      P.natDegree * ((k : ℝ) ^ n / n.factorial) + C * ((k : ℝ) ^ n / k) := by
  obtain ⟨b, hb⟩ := h.exists_polyDim_goodPart_le hgen
  obtain ⟨C₁, hC₁, h1⟩ := exists_polyDim_zero_le h.ne_zero hgen
  obtain ⟨C₂, hC₂, h2⟩ := exists_choose_add_le n b
  refine ⟨P.natDegree * C₂ + C₁, by positivity, fun k hk ↦ ?_⟩
  have hG : goodPart X π D ⊆ X := fun y hy ↦ hy.1
  have hZ : {y | y ∈ X ∧ polyEval D (π y) = 0} ⊆ X := fun y hy ↦ hy.1
  have h3 : polyDim X k ≤ polyDim (goodPart X π D) k +
      polyDim {y | y ∈ X ∧ polyEval D (π y) = 0} k := by
    have h4 := finrank_le_add_of_restrict (polySpaceOn X k) (Set.inclusion hG)
      (Set.inclusion hZ) fun y ↦ ?_
    · rwa [map_funLeft_polySpaceOn, map_funLeft_polySpaceOn] at h4
    · by_cases hy : polyEval D (π y) = 0
      · exact .inr ⟨⟨y, y.property, hy⟩, rfl⟩
      · exact .inl ⟨⟨y, y.property, hy⟩, rfl⟩
  calc (polyDim X k : ℝ) ≤ polyDim (goodPart X π D) k +
        polyDim {y | y ∈ X ∧ polyEval D (π y) = 0} k := by exact_mod_cast h3
    _ ≤ P.natDegree * (k + b + n).choose n + C₁ * ((k : ℝ) ^ n / k) :=
        add_le_add (by exact_mod_cast hb k) (h1 k hk)
    _ ≤ P.natDegree * ((k : ℝ) ^ n / n.factorial + C₂ * ((k : ℝ) ^ n / k)) +
        C₁ * ((k : ℝ) ^ n / k) := by
        gcongr
        exact h2 k hk
    _ = _ := by ring

/-- **The dimension of the space of polynomials of degree at most `k` on `X`** is
`d kⁿ / n! + O(kⁿ⁻¹)`. -/
theorem IsElimination.exists_abs_polyDim_sub_le (h : IsElimination X π D y₀ P Q) {s : ℕ}
    {g : Fin s → MvPolynomial (Fin m) ℂ} (hgen : IsGeneratedBy X π g) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      |(polyDim X k : ℝ) - P.natDegree * (k : ℝ) ^ n / n.factorial| ≤ C * (k : ℝ) ^ n / k := by
  obtain ⟨C₁, -, h1⟩ := h.exists_polyDim_le hgen
  obtain ⟨C₂, -, h2⟩ := h.exists_le_polyDim_goodPart 0
  refine ⟨max C₁ C₂, fun k hk ↦ ?_⟩
  have hG : goodPart X π D ⊆ X := fun y hy ↦ hy.1
  have h3 : (polyDim (goodPart X π D) k : ℝ) ≤ polyDim X k := by
    rw [polyDim, ← map_funLeft_polySpaceOn hG]
    exact_mod_cast Submodule.finrank_map_le _ _
  have h4 := h1 k hk
  have h5 := h2 0 k hk (by simp)
  rw [zero_mul, Nat.sub_zero, Nat.cast_zero, zero_add, mul_one] at h5
  have h6 : C₁ * ((k : ℝ) ^ n / k) ≤ max C₁ C₂ * ((k : ℝ) ^ n / k) := by
    gcongr
    exact le_max_left _ _
  have h7 : C₂ * ((k : ℝ) ^ n / k) ≤ max C₁ C₂ * ((k : ℝ) ^ n / k) := by
    gcongr
    exact le_max_right _ _
  rw [mul_div_assoc, mul_div_assoc, abs_le]
  constructor <;> linarith

/-- **The multiples of `(D ∘ π) ^ j`** have codimension `O((j + 1) kⁿ⁻¹)` in the space of the
polynomials of degree at most `k` on `X`. -/
theorem IsElimination.exists_polyDim_le_add (h : IsElimination X π D y₀ P Q) {s : ℕ}
    {g : Fin s → MvPolynomial (Fin m) ℂ} (hgen : IsGeneratedBy X π g) (N : ℕ) :
    ∃ C : ℝ, ∀ j k : ℕ, 1 ≤ k → j * N ≤ k →
      (polyDim X k : ℝ) ≤ Module.finrank ℂ (multiples X π D j (k - j * N)) +
        C * (j + 1) * (k : ℝ) ^ n / k := by
  obtain ⟨C₁, hC₁, h1⟩ := h.exists_polyDim_le hgen
  obtain ⟨C₂, -, h2⟩ := h.exists_le_polyDim_goodPart N
  refine ⟨C₁ + C₂, fun j k hk hj ↦ ?_⟩
  have hG : goodPart X π D ⊆ X := fun y hy ↦ hy.1
  have h3 : (polyDim (goodPart X π D) (k - j * N) : ℝ) ≤
      Module.finrank ℂ (multiples X π D j (k - j * N)) := by
    have h4 : (multiples X π D j (k - j * N)).map (LinearMap.funLeft ℂ ℂ (Set.inclusion hG)) =
        (polySpaceOn (goodPart X π D) (k - j * N)).map
          (LinearMap.mulLeft ℂ fun y : goodPart X π D ↦ polyEval D (π y) ^ j) := by
      rw [← map_funLeft_polySpaceOn hG, multiples, ← Submodule.map_comp, ← Submodule.map_comp]
      rfl
    have : FiniteDimensional ℂ (multiples X π D j (k - j * N)) := Module.Finite.map _ _
    rw [polyDim, ← finrank_map_mulLeft _ (fun y : goodPart X π D ↦ polyEval D (π y) ^ j)
      fun y ↦ pow_ne_zero _ y.property.2, ← h4]
    exact_mod_cast Submodule.finrank_map_le _ _
  have h4 := h1 k hk
  have h5 := h2 j k hk hj
  have h6 : C₁ * 1 * ((k : ℝ) ^ n / k) ≤ C₁ * (j + 1) * ((k : ℝ) ^ n / k) := by
    gcongr
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  rw [mul_div_assoc, add_mul, add_mul]
  linarith

end Fibre

end Pluripotential
