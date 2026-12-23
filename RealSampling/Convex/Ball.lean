/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Convex.Interval
public import RealSampling.Hilbert.Kernel
public import RealSampling.Algebra.HilbertFunction
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Comparison sets: cubes and balls

Lower bound for the kernel of a cube and upper bound for the kernel of a ball. See
`blueprint/M12_Convex.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {n : ℕ}

/-! ## Substitutions of degree at most one -/

private lemma totalDegree_aeval_le {σ τ : Type*} (g : σ → MvPolynomial τ ℝ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans
    (le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (MvPolynomial.le_totalDegree hd))
  exact (MvPolynomial.totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (hg i)).trans (mul_one _).le)

private lemma natDegree_aeval_le {σ : Type*} (g : σ → Polynomial ℝ) (hg : ∀ i, (g i).natDegree ≤ 1)
    (p : MvPolynomial σ ℝ) : (MvPolynomial.aeval g p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
  rw [MvPolynomial.aeval_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans
    (le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (MvPolynomial.le_totalDegree hd))
  exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (hg i)).trans (mul_one _).le)

private lemma totalDegree_polynomial_aeval_le {σ : Type*} (q : Polynomial ℝ)
    (L : MvPolynomial σ ℝ) (hL : L.totalDegree ≤ 1) :
    (Polynomial.aeval L q).totalDegree ≤ q.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_pow _ _).trans ?_)
  exact (Nat.mul_le_mul_left _ hL).trans
    ((mul_one _).le.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

private lemma eval_aeval {σ τ : Type*} (g : σ → MvPolynomial τ ℝ) (y : τ → ℝ)
    (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval y (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval y (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma polynomial_eval_aeval {σ : Type*} (g : σ → Polynomial ℝ) (t : ℝ)
    (p : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval g p).eval t = MvPolynomial.eval (fun i ↦ (g i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-! ## The sphere -/

private lemma continuous_evalRn (p : MvPolynomial (Fin n) ℝ) :
    Continuous fun x : Rn n ↦ MvPolynomial.eval (fun i ↦ x i) p :=
  (MvPolynomial.continuous_eval p).comp (by fun_prop)

private lemma isL2Space_sphere (k : ℕ) :
    IsL2Space (polySpace (sphere (0 : Rn n) 1) k) (volume : Measure (Rn n)).toSphere := by
  refine ⟨finiteDimensional_polySpace k, fun f hf ↦ ?_, fun f hf h ↦ ?_⟩
  · obtain ⟨p, -, rfl⟩ := mem_polySpace_iff.1 hf
    have hc : Continuous (polyFun (sphere (0 : Rn n) 1) p) :=
      (continuous_evalRn p).comp continuous_subtypeVal
    exact hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (Continuous.ae_eq_iff_eq _ (continuous_of_mem_polySpace hf) continuous_zero).1 h

/-- A linear isometry preserves the polynomials of degree at most `k` on the sphere. -/
private lemma comp_mem_polySpace_sphere (U : Rn n ≃ₗᵢ[ℝ] Rn n) {k : ℕ}
    {f : sphere (0 : Rn n) 1 → ℝ} (hf : f ∈ polySpace (sphere (0 : Rn n) 1) k)
    (V : sphere (0 : Rn n) 1 → sphere (0 : Rn n) 1)
    (hV : ∀ x, (V x : Rn n) = U x) : f ∘ V ∈ polySpace (sphere (0 : Rn n) 1) k := by
  obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
  let g : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦
    ∑ j, MvPolynomial.C (U (EuclideanSpace.single j 1) i) * MvPolynomial.X j
  have hg : ∀ i, (g i).totalDegree ≤ 1 := fun i ↦
    MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  refine mem_polySpace_iff.2 ⟨MvPolynomial.aeval g p, (totalDegree_aeval_le g hg p).trans hp, ?_⟩
  funext x
  rw [Function.comp_apply, polyFun_apply, polyFun_apply, eval_aeval, hV]
  congr 2
  funext i
  have hx := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (x : Rn n)
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hx
  conv_rhs => rw [← hx]
  simp [g, map_sum, mul_comm]

/-- The dimension of the polynomials of degree at most `k` on the sphere of `ℝᵈ⁺¹`. -/
private lemma dimPoly_sphere_le (d k : ℕ) :
    dimPoly (sphere (0 : Rn (d + 1)) 1) k ≤ 2 * (k + 1) ^ d := by
  let w : (Fin d → Fin (k + 1)) × Fin 2 → (sphere (0 : Rn (d + 1)) 1 → ℝ) := fun a x ↦
    (∏ i : Fin d, (x : Rn (d + 1)) i.castSucc ^ (a.1 i : ℕ)) *
      (x : Rn (d + 1)) (Fin.last d) ^ (a.2 : ℕ)
  have hle : polySpace (sphere (0 : Rn (d + 1)) 1) k ≤ Submodule.span ℝ (range w) := by
    intro f hf
    obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun β hβ ↦ ?_
    have hβk : ∑ i, β i ≤ k := by
      refine le_trans ?_ ((MvPolynomial.le_totalDegree hβ).trans hp)
      rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    rw [Fin.sum_univ_castSucc] at hβk
    set m := β (Fin.last d) / 2
    set ε : Fin 2 := ⟨β (Fin.last d) % 2, Nat.mod_lt _ two_pos⟩
    have hβm : β (Fin.last d) = 2 * m + (ε : ℕ) := (Nat.div_add_mod _ 2).symm
    set Q : MvPolynomial (Fin d) ℝ :=
      (∏ i, MvPolynomial.X i ^ β i.castSucc) * (1 - ∑ i, MvPolynomial.X i ^ 2) ^ m with hQ
    have hQd : Q.totalDegree ≤ k := by
      have h1 : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^
          β i.castSucc).totalDegree ≤ ∑ i : Fin d, β i.castSucc :=
        (MvPolynomial.totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_X_pow _ _).le)
      have h2 : (1 - ∑ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ 2).totalDegree
          ≤ 2 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
        exact MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
          (MvPolynomial.totalDegree_X_pow _ _).le
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h3 := (MvPolynomial.totalDegree_pow
        (1 - ∑ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ 2) m).trans
        (Nat.mul_le_mul_left m h2)
      omega
    have hfun : polyFun (sphere (0 : Rn (d + 1)) 1) (MvPolynomial.monomial β (p.coeff β)) =
        ∑ s ∈ Q.support, (p.coeff β * Q.coeff s) •
          (fun x : sphere (0 : Rn (d + 1)) 1 ↦
            (∏ i, (x : Rn (d + 1)) i.castSucc ^ s i) *
              (x : Rn (d + 1)) (Fin.last d) ^ (ε : ℕ)) := by
      funext x
      have hx : ∑ i, (x : Rn (d + 1)) i ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq]
        simp
      rw [Fin.sum_univ_castSucc] at hx
      have hQe : MvPolynomial.eval (fun i ↦ (x : Rn (d + 1)) i.castSucc) Q =
          (∏ i : Fin d, (x : Rn (d + 1)) i.castSucc ^ β i.castSucc) *
            ((x : Rn (d + 1)) (Fin.last d) ^ 2) ^ m := by
        simp only [hQ, map_mul, map_prod, map_pow, map_sub, map_one, map_sum,
          MvPolynomial.eval_X]
        congr 2
        linarith
      rw [polyFun_apply, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
        Fin.prod_univ_castSucc, hβm, pow_add, pow_mul, ← mul_assoc
          (∏ i : Fin d, (x : Rn (d + 1)) i.castSucc ^ β i.castSucc), ← hQe,
        MvPolynomial.eval_eq', Finset.sum_mul, Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hsk : ∀ i, s i < k + 1 := fun i ↦
      Nat.lt_succ_of_le
        ((Finsupp.le_degree i s).trans ((MvPolynomial.le_totalDegree hs).trans hQd))
    exact ⟨(fun i ↦ ⟨s i, hsk i⟩, ε), rfl⟩
  have : FiniteDimensional ℝ (Submodule.span ℝ (range w)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range w)
  refine (Submodule.finrank_mono hle).trans ((finrank_range_le_card w).trans ?_)
  simp [mul_comm]

/-- The values on the sphere of a polynomial of degree at most `k`, in terms of its norm in `L²`
of the sphere: the kernel of the sphere is constant, by invariance, and its integral is the
dimension. -/
theorem exists_sq_le_sphere (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ k →
      ∀ ξ : sphere (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ (ξ : Rn n) i) p ^ 2 ≤
        C * (k : ℝ) ^ (n - 1) *
          ∫ η, MvPolynomial.eval (fun i ↦ (η : Rn n) i) p ^ 2
            ∂(volume : Measure (Rn n)).toSphere := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set σ := (volume : Measure (Rn (d + 1))).toSphere with hσ
  have : Nonempty (sphere (0 : Rn (d + 1)) 1) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hσ0 : 0 < σ.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos σ univ_nonempty).ne' (measure_ne_top _ _)
  refine ⟨2 ^ (d + 1) / σ.real univ, by positivity, fun k hk p hp ξ ↦ ?_⟩
  have hL2 := isL2Space_sphere (n := d + 1) k
  rw [← hσ] at hL2
  obtain ⟨K, hK⟩ := exists_isKernel hL2
  -- the kernel is invariant under the linear isometries
  have hinv : ∀ (U : Rn (d + 1) ≃ₗᵢ[ℝ] Rn (d + 1))
      (V W : sphere (0 : Rn (d + 1)) 1 → sphere (0 : Rn (d + 1)) 1),
      (∀ x, (V x : Rn (d + 1)) = U x) → (∀ x, (W x : Rn (d + 1)) = U.symm x) →
      ∀ x, K (V x) (V x) = K x x := by
    intro U V W hV hW x
    have hVW : ∀ z, V (W z) = z := fun z ↦ Subtype.ext (by rw [hV, hW, U.apply_symm_apply])
    have hWV : ∀ z, W (V z) = z := fun z ↦ Subtype.ext (by rw [hW, hV, U.symm_apply_apply])
    have hVeq : V = Subtype.map U fun x hx ↦ by simpa using hx :=
      funext fun x ↦ Subtype.ext (hV x)
    have hVc : Continuous V := hVeq ▸ U.continuous.subtype_map _
    have hVm : MeasurePreserving V σ σ := by
      refine ⟨hVc.measurable, ?_⟩
      rw [hσ, hVeq, U.map_toSphere, U.measurePreserving.map_eq]
    have hWc : Continuous W := by
      have : W = Subtype.map U.symm fun x hx ↦ by simpa using hx :=
        funext fun x ↦ Subtype.ext (hW x)
      exact this ▸ U.symm.continuous.subtype_map _
    let e : sphere (0 : Rn (d + 1)) 1 ≃ᵐ sphere (0 : Rn (d + 1)) 1 :=
      { toEquiv := ⟨V, W, hWV, hVW⟩
        measurable_toFun := hVc.measurable
        measurable_invFun := hWc.measurable }
    have hK' : IsKernel (polySpace (sphere (0 : Rn (d + 1)) 1) k) σ fun a b ↦ K (V a) (V b) := by
      refine ⟨fun a ↦ comp_mem_polySpace_sphere U (hK.mem (V a)) V hV, fun f hf a ↦ ?_⟩
      have h1 : ∫ b, K (V a) (V b) * f b ∂σ = ∫ b, K (V a) (V b) * (f ∘ W) (V b) ∂σ := by
        simp only [Function.comp_apply, hWV]
      have h2 := hVm.integral_comp e.measurableEmbedding
        (fun z ↦ K (V a) z * (f ∘ W) z)
      rw [h1, h2, hK.reproducing (f ∘ W) (comp_mem_polySpace_sphere U.symm hf W hW),
        Function.comp_apply, hWV]
    exact congrFun (congrFun (hK'.unique hL2 hK) x) x
  have hconst : ∀ x, K x x = K ξ ξ := by
    intro x
    set U := (ℝ ∙ ((ξ : Rn (d + 1)) - x))ᗮ.reflection
    have hUx : U ξ = x := Submodule.reflection_sub (by simp)
    have hmem : ∀ z : sphere (0 : Rn (d + 1)) 1, U z ∈ sphere (0 : Rn (d + 1)) 1 := by simp
    have hmem' : ∀ z : sphere (0 : Rn (d + 1)) 1, U.symm z ∈ sphere (0 : Rn (d + 1)) 1 := by simp
    have h := hinv U (fun z ↦ ⟨U z, hmem z⟩) (fun z ↦ ⟨U.symm z, hmem' z⟩) (fun _ ↦ rfl)
      (fun _ ↦ rfl) ξ
    have : (⟨U ξ, hmem ξ⟩ : sphere (0 : Rn (d + 1)) 1) = x := Subtype.ext hUx
    rwa [this] at h
  have hdim : σ.real univ * K ξ ξ = dimPoly (sphere (0 : Rn (d + 1)) 1) k := by
    have h := hK.integral_diag hL2
    simp only [hconst] at h
    rwa [integral_const, smul_eq_mul] at h
  have hN : (dimPoly (sphere (0 : Rn (d + 1)) 1) k : ℝ) ≤ 2 ^ (d + 1) * (k : ℝ) ^ d := by
    have h1 : dimPoly (sphere (0 : Rn (d + 1)) 1) k ≤ 2 ^ (d + 1) * k ^ d := by
      refine (dimPoly_sphere_le d k).trans ?_
      rw [pow_succ', mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast h1
  have hKξ : K ξ ξ ≤ 2 ^ (d + 1) / σ.real univ * (k : ℝ) ^ d := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hσ0, hdim]
    exact hN
  have hmem : polyFun (sphere (0 : Rn (d + 1)) 1) p ∈ polySpace (sphere (0 : Rn (d + 1)) 1) k :=
    mem_polySpace_iff.2 ⟨p, hp, rfl⟩
  refine (hK.sq_le hL2 hmem ξ).trans ?_
  exact mul_le_mul_of_nonneg_right hKξ (integral_nonneg fun _ ↦ sq_nonneg _)

/-! ## The ball -/

/-- The one-variable bound at the centre of an interval. -/
private lemma sq_eval_le_of_interval {Ci : ℝ} {k : ℕ}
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

/-- The bound at the centre of a cube. -/
private lemma sq_eval_le_box {Ci : ℝ} (hCi0 : 0 ≤ Ci) {k : ℕ}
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
    set B' : Set (Fin m → ℝ) := Set.pi univ (fun i ↦ Icc (c' i - h) (c' i + h)) with hB'
    have hcont : Continuous fun w : ℝ × (Fin m → ℝ) ↦
        MvPolynomial.eval (Fin.cons w.1 w.2 : Fin (m + 1) → ℝ) p ^ 2 :=
      ((MvPolynomial.continuous_eval p).comp (by fun_prop)).pow 2
    have hint : IntegrableOn (fun w : ℝ × (Fin m → ℝ) ↦
        MvPolynomial.eval (Fin.cons w.1 w.2 : Fin (m + 1) → ℝ) p ^ 2)
        (Icc (c 0 - h) (c 0 + h) ×ˢ B') (volume.prod volume) :=
      hcont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    -- Fubini
    have hfub : ∫ z in Set.pi univ (fun i ↦ Icc (c i - h) (c i + h)),
          MvPolynomial.eval z p ^ 2 =
        ∫ t in Icc (c 0 - h) (c 0 + h),
          ∫ z' in B', MvPolynomial.eval (Fin.cons t z' : Fin (m + 1) → ℝ) p ^ 2 := by
      have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
      have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm ⁻¹'
          Set.pi univ (fun i ↦ Icc (c i - h) (c i + h)) = Icc (c 0 - h) (c 0 + h) ×ˢ B' := by
        ext w
        rw [mem_preimage, mem_univ_pi, Fin.forall_fin_succ, mem_prod, hB', mem_univ_pi]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
        rfl
      rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), hpre,
        ← setIntegral_prod _ hint]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
    -- the first variable
    set P : Polynomial ℝ := MvPolynomial.aeval
      (Fin.cons Polynomial.X (fun i ↦ Polynomial.C (c' i)) : Fin (m + 1) → Polynomial ℝ) p with hP
    have hPd : P.natDegree ≤ k := by
      refine (natDegree_aeval_le _ (fun i ↦ ?_) p).trans hp
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simp
    have hPe : ∀ t, P.eval t = MvPolynomial.eval (Fin.cons t c' : Fin (m + 1) → ℝ) p := by
      intro t
      rw [hP, polynomial_eval_aeval]
      congr 2
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    have h1 := sq_eval_le_of_interval hCi hPd (c 0) hh (t := 0) (by simp)
    rw [mul_zero, add_zero, hPe, ← hc] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.sqrt_one, one_mul, hPe] at h1
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at h1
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
        rw [eval_aeval]
        congr 2
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [hg]
      have := ih (MvPolynomial.aeval g p) ((totalDegree_aeval_le g hgd p).trans hp) c'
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

/-- The bound near the centre of the unit ball, from a cube inside the ball. -/
private lemma sq_eval_le_of_norm_le_half (hn : 1 ≤ n) {Ci : ℝ} (hCi0 : 0 ≤ Ci) {k : ℕ}
    (hCi : ∀ p : Polynomial ℝ, p.natDegree ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      √(1 - t ^ 2) * p.eval t ^ 2 ≤ Ci * k * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ k) {x : Rn n} (hx : ‖x‖ ≤ 1 / 2) :
    MvPolynomial.eval (fun i ↦ x i) p ^ 2 ≤ (Ci * (1 / (4 * √n))⁻¹) ^ n * (k : ℝ) ^ n *
      ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2 := by
  set h : ℝ := 1 / (4 * √n) with hh
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hh0 : 0 < h := by positivity
  have hint : IntegrableOn (fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) p ^ 2) (ball 0 1) :=
    (((continuous_evalRn p).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Rn n) 1)).mono_set ball_subset_closedBall
  have hbox := sq_eval_le_box hCi0 hCi hh0 n p hp (fun i ↦ x i)
  set B : Set (Fin n → ℝ) := Set.pi univ (fun i ↦ Icc (x i - h) (x i + h))
  have hsub : ∫ z in B, MvPolynomial.eval z p ^ 2 ≤
      ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2 := by
    have hmp := PiLp.volume_preserving_toLp (Fin n)
    have hme : MeasurableEmbedding (WithLp.toLp 2 : (Fin n → ℝ) → Rn n) :=
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    have hsub' : B ⊆ WithLp.toLp 2 ⁻¹' ball (0 : Rn n) 1 := by
      intro z hz
      rw [mem_preimage, mem_ball_zero_iff]
      have h1 : ‖(WithLp.toLp 2 z : Rn n) - x‖ ≤ 1 / 4 := by
        have h2 : ‖(WithLp.toLp 2 z : Rn n) - x‖ ^ 2 ≤ (1 / 4) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have h3 : ∀ i, ((WithLp.toLp 2 z : Rn n) - x) i ^ 2 ≤ h ^ 2 := by
            intro i
            have h4 := hz i (mem_univ i)
            rw [PiLp.sub_apply]
            exact sq_le_sq' (by simp only; linarith [h4.1]) (by simp only; linarith [h4.2])
          refine (Finset.sum_le_sum fun i _ ↦ h3 i).trans_eq ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hh,
            div_pow, mul_pow, Real.sq_sqrt hn0.le]
          field_simp
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h2
      have := norm_le_norm_sub_add (WithLp.toLp 2 z : Rn n) x
      linarith
    have h5 := hmp.setIntegral_preimage_emb hme
      (fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) p ^ 2) (ball 0 1)
    rw [← h5]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub')
    exact (hmp.integrableOn_comp_preimage hme).2 hint
  refine hbox.trans ?_
  rw [← mul_pow, mul_right_comm Ci]
  exact mul_le_mul_of_nonneg_left hsub (by positivity)

/-- Polar coordinates for the square of a polynomial on the unit ball. -/
private lemma integral_ball_eq_polar (hn : 1 ≤ n) (p : MvPolynomial (Fin n) ℝ) :
    ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2 =
      ∫ ρ in (0 : ℝ)..1, ρ ^ (n - 1) * ∫ u : sphere (0 : Rn n) 1,
        MvPolynomial.eval (fun i ↦ (ρ • (u : Rn n)) i) p ^ 2
          ∂(volume : Measure (Rn n)).toSphere := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hint : IntegrableOn (fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) p ^ 2) (ball 0 1) :=
    (((continuous_evalRn p).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Rn n) 1)).mono_set ball_subset_closedBall
  set G : Rn n → ℝ := (ball (0 : Rn n) 1).indicator
    fun y ↦ MvPolynomial.eval (fun i ↦ y i) p ^ 2 with hG
  have hGi : Integrable G := hint.integrable_indicator measurableSet_ball
  have h1 := TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := volume) G hGi
  rw [finrank_euclideanSpace_fin] at h1
  rw [← integral_indicator measurableSet_ball, ← hG, h1,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  rw [mem_Ioi] at hρ
  have hmem : ∀ u : sphere (0 : Rn n) 1, ρ • (u : Rn n) ∈ ball (0 : Rn n) 1 ↔ ρ < 1 := by
    intro u
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
      norm_eq_of_mem_sphere u, mul_one]
  by_cases h : ρ < 1
  · rw [indicator_of_mem (mem_Iio.2 h), smul_eq_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    exact indicator_of_mem ((hmem u).2 h) _
  · rw [indicator_of_notMem (by simpa using h), smul_eq_mul]
    refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_))
    exact indicator_of_notMem (mt (hmem u).1 h) _

/-- The bounds for the unit ball. -/
private lemma exists_sq_eval_le_unit_ball (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ k →
      ∀ x ∈ ball (0 : Rn n) 1,
        √(1 - ‖x‖) * MvPolynomial.eval (fun i ↦ x i) p ^ 2 ≤
            C * (k : ℝ) ^ n * ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2 ∧
          MvPolynomial.eval (fun i ↦ x i) p ^ 2 ≤
            C * (k : ℝ) ^ (n + 1) *
              ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2 := by
  obtain ⟨Ci, hCi0, hCi⟩ := exists_sq_eval_le_interval
  obtain ⟨Cs, hCs0, hCs⟩ := exists_sq_le_sphere hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set h : ℝ := 1 / (4 * √n)
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < h := by positivity
  set C1 : ℝ := (Ci * h⁻¹) ^ n
  set C2 : ℝ := Ci * (8 / 3) * 4 ^ (n - 1) * Cs with hC2
  refine ⟨C1 + C2, by positivity, fun k hk p hp x hx ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le one_pos hk1
  rw [mem_ball_zero_iff] at hx
  set I := ∫ y in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ y i) p ^ 2
  have : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  set v := MvPolynomial.eval (fun i ↦ x i) p ^ 2 with hv
  have hv0 : 0 ≤ v := sq_nonneg _
  have hsqrt1 : √(1 - ‖x‖) ≤ 1 := Real.sqrt_le_one.2 (by linarith [norm_nonneg x])
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hpow : (k : ℝ) ^ n ≤ (k : ℝ) ^ (n + 1) := pow_le_pow_right₀ hk1 (Nat.le_succ n)
  by_cases hcase : ‖x‖ ≤ 1 / 2
  · -- a cube inside the ball
    have hmain : v ≤ C1 * (k : ℝ) ^ n * I :=
      sq_eval_le_of_norm_le_half hn hCi0.le (fun q hq t ht ↦ (hCi k hk q hq t ht).1) p hp hcase
    have h1 : C1 * (k : ℝ) ^ n * I ≤ (C1 + C2) * (k : ℝ) ^ n * I := by
      gcongr
      linarith
    refine ⟨?_, hmain.trans (h1.trans ?_)⟩
    · exact (mul_le_of_le_one_left hv0 hsqrt1).trans (hmain.trans h1)
    · gcongr
  · -- along the radius
    rw [not_le] at hcase
    set ρ₀ := ‖x‖ with hρ₀
    have hρ0 : 0 < ρ₀ := by linarith
    have hη₀m : ρ₀⁻¹ • x ∈ sphere (0 : Rn n) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ0, ← hρ₀,
        inv_mul_cancel₀ hρ0.ne']
    set η₀ : sphere (0 : Rn n) 1 := ⟨ρ₀⁻¹ • x, hη₀m⟩
    set P : Polynomial ℝ := MvPolynomial.aeval
      (fun i ↦ Polynomial.C ((η₀ : Rn n) i) * Polynomial.X) p with hP
    have hPd : P.natDegree ≤ k :=
      (natDegree_aeval_le _ (fun i ↦ (Polynomial.natDegree_C_mul_le _ _).trans
        Polynomial.natDegree_X_le) p).trans hp
    have hPe : ∀ ρ : ℝ, P.eval ρ = MvPolynomial.eval (fun i ↦ (ρ • (η₀ : Rn n)) i) p := by
      intro ρ
      rw [hP, polynomial_eval_aeval]
      congr 2
      funext i
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact mul_comm _ _
    have hPv : v = P.eval ρ₀ ^ 2 := by
      rw [hv, hPe, show ρ₀ • (η₀ : Rn n) = x from smul_inv_smul₀ hρ0.ne' x]
    set t : ℝ := (ρ₀ - 5 / 8) / (3 / 8) with ht
    have hρt : 5 / 8 + 3 / 8 * t = ρ₀ := by rw [ht]; ring
    have htm : t ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> rw [ht]
      · rw [le_div_iff₀ (by norm_num)]; linarith
      · rw [div_le_one (by norm_num)]; linarith
    have hsqrt : √(1 - ρ₀) ≤ √(1 - t ^ 2) := by
      apply Real.sqrt_le_sqrt
      have : -(1 / 3) ≤ t := by
        rw [ht, le_div_iff₀ (by norm_num)]; linarith
      have h2 : 2 / 3 * (1 - t) ≤ (1 + t) * (1 - t) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith [htm.2])
      have : 1 - t = 8 / 3 * (1 - ρ₀) := by linarith
      nlinarith
    set J := ∫ ρ in (1 / 4 : ℝ)..1, P.eval ρ ^ 2 with hJ
    have : 0 ≤ J := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hrad : √(1 - ρ₀) * v ≤ Ci * (8 / 3) * k * J ∧ v ≤ Ci * (8 / 3) * (k : ℝ) ^ 2 * J := by
      have h38 : (0 : ℝ) < 3 / 8 := by norm_num
      constructor
      · have h1 := sq_eval_le_of_interval (fun q hq s hs ↦ (hCi k hk q hq s hs).1) hPd (5 / 8)
          h38 htm
        rw [hρt, ← hPv, show (5 / 8 : ℝ) - 3 / 8 = 1 / 4 by norm_num,
          show (5 / 8 : ℝ) + 3 / 8 = 1 by norm_num, ← hJ] at h1
        refine (mul_le_mul_of_nonneg_right hsqrt hv0).trans (h1.trans_eq ?_)
        ring
      · set Q : Polynomial ℝ := P.comp (Polynomial.C (5 / 8) + Polynomial.C (3 / 8) *
          Polynomial.X) with hQ
        have hQd : Q.natDegree ≤ k := by
          refine Polynomial.natDegree_comp_le.trans ?_
          have : (Polynomial.C (5 / 8 : ℝ) + Polynomial.C (3 / 8) *
              Polynomial.X).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
              ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
          exact ((Nat.mul_le_mul_left _ this).trans (mul_one _).le).trans hPd
        have hQe : ∀ s, Q.eval s = P.eval (5 / 8 + 3 / 8 * s) := fun s ↦ by
          simp only [hQ, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
        have h1 := (hCi k hk Q hQd t htm).2
        simp only [hQe] at h1
        rw [intervalIntegral.integral_comp_add_mul (fun s ↦ P.eval s ^ 2) h38.ne', smul_eq_mul,
          hρt, ← hPv, show (5 / 8 : ℝ) + 3 / 8 * -1 = 1 / 4 by norm_num,
          show (5 / 8 : ℝ) + 3 / 8 * 1 = 1 by norm_num, ← hJ] at h1
        exact h1.trans_eq (by ring)
    -- from the radius to the ball
    set F : ℝ → ℝ := fun ρ ↦ ∫ u : sphere (0 : Rn n) 1,
      MvPolynomial.eval (fun i ↦ (ρ • (u : Rn n)) i) p ^ 2
        ∂(volume : Measure (Rn n)).toSphere
    have hFc : Continuous F := by
      have h1 : Continuous fun w : ℝ × sphere (0 : Rn n) 1 ↦
          MvPolynomial.eval (fun i ↦ (w.1 • (w.2 : Rn n)) i) p ^ 2 :=
        ((continuous_evalRn p).comp (by fun_prop)).pow 2
      have := continuous_parametric_integral_of_continuous
        (μ := (volume : Measure (Rn n)).toSphere)
        (f := fun (ρ : ℝ) (u : sphere (0 : Rn n) 1) ↦
          MvPolynomial.eval (fun i ↦ (ρ • (u : Rn n)) i) p ^ 2) h1 isCompact_univ
      simpa only [setIntegral_univ] using this
    have hF0 : ∀ ρ, 0 ≤ F ρ := fun ρ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hpolar : I = ∫ ρ in (0 : ℝ)..1, ρ ^ (n - 1) * F ρ := integral_ball_eq_polar hn p
    have hsph : ∀ ρ : ℝ, P.eval ρ ^ 2 ≤ Cs * (k : ℝ) ^ (n - 1) * F ρ := by
      intro ρ
      set g : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ MvPolynomial.C ρ * MvPolynomial.X i with hg
      have hgd : ∀ i, (g i).totalDegree ≤ 1 := fun i ↦
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      have hge : ∀ u : Rn n, MvPolynomial.eval (fun i ↦ u i) (MvPolynomial.aeval g p) =
          MvPolynomial.eval (fun i ↦ (ρ • u) i) p := by
        intro u
        rw [eval_aeval]
        congr 2
        funext i
        simp [hg]
      have h1 := hCs k hk (MvPolynomial.aeval g p) ((totalDegree_aeval_le g hgd p).trans hp) η₀
      simp only [hge, ← hPe ρ] at h1
      exact h1
    have hJI : J ≤ 4 ^ (n - 1) * Cs * (k : ℝ) ^ (n - 1) * I := by
      have h1 : J ≤ ∫ ρ in (1 / 4 : ℝ)..1,
          (4 ^ (n - 1) * Cs * (k : ℝ) ^ (n - 1)) * (ρ ^ (n - 1) * F ρ) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun ρ hρ ↦ ?_
        have h2 : 1 ≤ (4 : ℝ) ^ (n - 1) * ρ ^ (n - 1) := by
          rw [← mul_pow]
          exact one_le_pow₀ (by linarith [hρ.1])
        refine (hsph ρ).trans ?_
        have h3 : 0 ≤ Cs * (k : ℝ) ^ (n - 1) * F ρ := mul_nonneg (by positivity) (hF0 ρ)
        refine (le_mul_of_one_le_left h3 h2).trans_eq ?_
        ring
      refine h1.trans ?_
      rw [intervalIntegral.integral_const_mul, hpolar]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) le_rfl ?_
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun ρ hρ ↦ ?_)
      exact mul_nonneg (pow_nonneg hρ.1.le _) (hF0 ρ)
    have hpn : (k : ℝ) * (k : ℝ) ^ (n - 1) = (k : ℝ) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    constructor
    · calc √(1 - ρ₀) * v ≤ Ci * (8 / 3) * k * J := hrad.1
        _ ≤ Ci * (8 / 3) * k * (4 ^ (n - 1) * Cs * (k : ℝ) ^ (n - 1) * I) := by gcongr
        _ = C2 * ((k : ℝ) * (k : ℝ) ^ (n - 1)) * I := by rw [hC2]; ring
        _ ≤ (C1 + C2) * (k : ℝ) ^ n * I := by
            rw [hpn]
            gcongr
            linarith
    · calc v ≤ Ci * (8 / 3) * (k : ℝ) ^ 2 * J := hrad.2
        _ ≤ Ci * (8 / 3) * (k : ℝ) ^ 2 * (4 ^ (n - 1) * Cs * (k : ℝ) ^ (n - 1) * I) := by gcongr
        _ = C2 * ((k : ℝ) * (k : ℝ) ^ (n - 1) * k) * I := by rw [hC2]; ring
        _ ≤ (C1 + C2) * (k : ℝ) ^ (n + 1) * I := by
            rw [hpn, ← pow_succ]
            gcongr
            linarith

/-- The upper bound for the ball of centre `a` and radius `r`, at a point at distance `d` from the
sphere. -/
theorem exists_sq_eval_le_ball (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ k →
      ∀ (a : Rn n) (r : ℝ), 0 < r → ∀ x ∈ ball a r,
        √((r - dist x a) / r) * MvPolynomial.eval (fun i ↦ x i) p ^ 2 ≤
            C * (k : ℝ) ^ n * (r ^ n)⁻¹ *
              ∫ y in ball a r, MvPolynomial.eval (fun i ↦ y i) p ^ 2 ∧
          MvPolynomial.eval (fun i ↦ x i) p ^ 2 ≤ C * (k : ℝ) ^ (n + 1) * (r ^ n)⁻¹ *
              ∫ y in ball a r, MvPolynomial.eval (fun i ↦ y i) p ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_sq_eval_le_unit_ball hn
  refine ⟨C, hC0, fun k hk p hp a r hr x hx ↦ ?_⟩
  set g : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦
    MvPolynomial.C (a i) + MvPolynomial.C r * MvPolynomial.X i with hg
  have hgd : ∀ i, (g i).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  set q := MvPolynomial.aeval g p with hq
  have hqd : q.totalDegree ≤ k := (totalDegree_aeval_le g hgd p).trans hp
  have hqe : ∀ y : Rn n, MvPolynomial.eval (fun i ↦ y i) q =
      MvPolynomial.eval (fun i ↦ (a + r • y) i) p := by
    intro y
    rw [hq, eval_aeval]
    congr 2
    funext i
    simp [hg]
  set y : Rn n := r⁻¹ • (x - a) with hy
  have hxy : a + r • y = x := by
    rw [hy, smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hny : ‖y‖ = dist x a / r := by
    rw [hy, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, dist_eq_norm, inv_mul_eq_div]
  have hym : y ∈ ball (0 : Rn n) 1 := by
    rw [mem_ball_zero_iff, hny, div_lt_one hr]
    exact hx
  -- change of variables
  have hint : ∫ z in ball (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ z i) q ^ 2 =
      (r ^ n)⁻¹ * ∫ z in ball a r, MvPolynomial.eval (fun i ↦ z i) p ^ 2 := by
    set G : Rn n → ℝ := (ball a r).indicator fun z ↦ MvPolynomial.eval (fun i ↦ z i) p ^ 2 with hG
    have h1 : (fun z : Rn n ↦ G (a + r • z)) =
        (ball (0 : Rn n) 1).indicator fun z ↦ MvPolynomial.eval (fun i ↦ z i) q ^ 2 := by
      funext z
      have hmem : a + r • z ∈ ball a r ↔ z ∈ ball (0 : Rn n) 1 := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, mem_ball_zero_iff, norm_smul,
          Real.norm_eq_abs, abs_of_pos hr, mul_lt_iff_lt_one_right hr]
      by_cases h : z ∈ ball (0 : Rn n) 1
      · rw [indicator_of_mem h, hG, indicator_of_mem (hmem.2 h), hqe]
      · rw [indicator_of_notMem h, hG, indicator_of_notMem (mt hmem.1 h)]
    have h2 := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n))
      (fun z ↦ G (a + z)) r (hR := hr.le)
    rw [h1, integral_indicator measurableSet_ball, integral_add_left_eq_self,
      finrank_euclideanSpace_fin, smul_eq_mul] at h2
    rw [h2, hG, integral_indicator measurableSet_ball]
  have h := hC k hk q hqd y hym
  rw [hint, hqe, hxy, hny] at h
  have h1 : (r - dist x a) / r = 1 - dist x a / r := by
    rw [sub_div, div_self hr.ne']
  rw [h1]
  constructor
  · exact h.1.trans_eq (by ring)
  · exact h.2.trans_eq (by ring)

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
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le one_pos hk1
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
    have h3 : 1 ≤ (n : ℝ) ^ (n + 1) * T := by
      have h4 : (k : ℝ) ^ (n + 1) ≤ (n : ℝ) ^ (n + 1) :=
        pow_le_pow_left₀ hk0.le (by exact_mod_cast hkn.le) _
      have h5 : 1 ≤ (n : ℝ) ^ (n + 1) * (1 / (k : ℝ) ^ (n + 1)) := by
        rw [mul_one_div, one_le_div (by positivity)]
        exact h4
      refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact le_add_of_nonneg_left (by positivity)
    calc volume.real Ω ≤ V * 1 := by rwa [mul_one]
      _ ≤ V * ((n : ℝ) ^ (n + 1) * T) := mul_le_mul_of_nonneg_left h3 hV0
      _ = C1 * T := by rw [hC1, mul_assoc]
      _ ≤ (C1 + C2) * T := by
          gcongr
          exact le_add_of_nonneg_right hC20.le
  -- orthonormal coordinates whose first vector is `-ν`
  set i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨e, he⟩ : ∃ e : OrthonormalBasis (Fin n) ℝ (Rn n), e i₀ = -ν := by
    have hon : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ -ν) := by
      refine ⟨fun _ ↦ show ‖-ν‖ = 1 by rw [norm_neg, hν],
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
    obtain ⟨e, he⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
    exact ⟨e, he i₀ rfl⟩
  set t : ℝ := 1 - d / R with ht
  have hdR1 : d / R ≤ 1 := (div_le_one hR).2 hdR
  have hdR0 : 0 ≤ d / R := div_nonneg hd0 hR.le
  have htm : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨p1, hp1d, hp1v, hp1i⟩ := hCp m hm0 t htm
  obtain ⟨p0, hp0d, hp0v, hp0i⟩ := hCp m hm0 0 (by simp)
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
  set f : Fin n → ℝ → ℝ := fun j u ↦
    if j = i₀ then p1.eval (1 - u / R) else p0.eval (u / R) with hf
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
  have hQd : Q.totalDegree ≤ k := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦
      (totalDegree_polynomial_aeval_le (P j) (L j) (hLd j)).trans (hPd j)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hm]
    exact Nat.mul_div_le k n
  have hQe : ∀ y : Rn n, MvPolynomial.eval (fun i ↦ y i) Q = ∏ j, f j (e.repr (y - b) j) := by
    intro y
    rw [hQ, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : MvPolynomial.eval (fun i ↦ y i) (Polynomial.aeval (L j) (P j)) =
        (P j).eval (MvPolynomial.eval (fun i ↦ y i) (L j)) := by
      rw [← MvPolynomial.aeval_eq_eval, ← Polynomial.coe_aeval_eq_eval]
      exact (Polynomial.aeval_algHom_apply (MvPolynomial.aeval fun i ↦ y i) (L j) (P j)).symm
    rw [h1]
    simp only [hP, hL, hf]
    split_ifs
    · rw [map_sub, map_one, map_mul, MvPolynomial.eval_C, hse, inv_mul_eq_div]
    · rw [map_mul, MvPolynomial.eval_C, hse, inv_mul_eq_div]
  refine ⟨Q, hQd, ?_, ?_⟩
  · rw [hQe]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have h1 : b - d • ν - b = d • e i₀ := by
      rw [he, smul_neg]
      abel
    have h2 : e.repr (b - d • ν - b) j = if j = i₀ then d else 0 := by
      rw [h1, map_smul, e.repr_self, PiLp.smul_apply, PiLp.single_apply]
      split_ifs <;> simp
    rw [h2]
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
  have hΩI : ∀ y ∈ Ω, ∀ j, e.repr (y - b) j ∈ I j := by
    intro y hy j
    obtain ⟨hy1, hy2⟩ := hsub y hy
    have h1 : |e.repr (y - b) j| ≤ R := by
      rw [e.repr_apply_apply]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [e.orthonormal.1 j, one_mul, ← dist_eq_norm]
      exact hy1
    simp only [hI]
    split_ifs with h
    · refine ⟨?_, (abs_le.1 h1).2⟩
      rw [h, e.repr_apply_apply, he, inner_neg_left, real_inner_comm]
      linarith
    · exact abs_le.1 h1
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
  have hprod : ∏ j, ∫ u in I j, f j u ^ 2 ≤ R ^ n * (A1 * A0 ^ (n - 1)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Finset.prod_congr rfl h0,
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [mul_pow, show R ^ n = R * R ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn]]
    ring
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
