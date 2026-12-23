/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Convex.Substitution
public import RealSampling.Hilbert.Kernel
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The kernel of the sphere

For the upper bound of Theorem 4 (Berman and Ortega-Cerdà) one needs the values on the unit
sphere of a polynomial of degree `k` in terms of its `L²` norm, `exists_sq_le_sphere`. By
invariance under the linear isometries the diagonal of the kernel is constant, and its integral is
the dimension of the space, which is `O(k ^ (n - 1))`. See `blueprint/M12_Convex.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {n : ℕ}

private lemma isL2Space_sphere (k : ℕ) :
    IsL2Space (polySpace (sphere (0 : Rn n) 1) k) (volume : Measure (Rn n)).toSphere := by
  refine ⟨finiteDimensional_polySpace k, fun f hf ↦ ?_, fun f hf h ↦ ?_⟩
  · obtain ⟨p, -, rfl⟩ := mem_polySpace_iff.1 hf
    have hc : Continuous (polyFun (sphere (0 : Rn n) 1) p) :=
      (continuous_eval_coord p).comp continuous_subtypeVal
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
  refine mem_polySpace_iff.2 ⟨MvPolynomial.aeval g p,
    (totalDegree_aeval_le hg p).trans ((one_mul _).le.trans hp), ?_⟩
  funext x
  rw [Function.comp_apply, polyFun_apply, polyFun_apply, eval_mvPolynomial_aeval, hV]
  congr 2
  funext i
  have hx := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (x : Rn n)
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hx
  conv_rhs => rw [← hx]
  simp [g, map_sum, mul_comm]

/-- The products `x'^α x_n^ε` on the sphere of `ℝᵈ⁺¹`, with `α i ≤ k` and `ε ≤ 1`. -/
private def sphereMonomial (d k : ℕ) (a : (Fin d → Fin (k + 1)) × Fin 2) :
    sphere (0 : Rn (d + 1)) 1 → ℝ := fun x ↦
  (∏ i : Fin d, (x : Rn (d + 1)) i.castSucc ^ (a.1 i : ℕ)) *
    (x : Rn (d + 1)) (Fin.last d) ^ (a.2 : ℕ)

/-- Modulo `x_n² = 1 - ∑_{i<n} x_i²`, a monomial of degree at most `k` is a combination of the
products `x'^α x_n^ε`. -/
private lemma monomial_sphere_mem_span {d k : ℕ} (β : Fin (d + 1) →₀ ℕ) (c : ℝ)
    (hβ : (β.sum fun _ e ↦ e) ≤ k) :
    polyFun (sphere (0 : Rn (d + 1)) 1) (MvPolynomial.monomial β c) ∈
      Submodule.span ℝ (range (sphereMonomial d k)) := by
  have hβk : ∑ i, β i ≤ k := by
    refine le_trans ?_ hβ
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
  have hfun : polyFun (sphere (0 : Rn (d + 1)) 1) (MvPolynomial.monomial β c) =
      ∑ s ∈ Q.support, (c * Q.coeff s) •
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

/-- The dimension of the polynomials of degree at most `k` on the sphere of `ℝᵈ⁺¹`. -/
private lemma dimPoly_sphere_le (d k : ℕ) :
    dimPoly (sphere (0 : Rn (d + 1)) 1) k ≤ 2 * (k + 1) ^ d := by
  let w := sphereMonomial d k
  have hle : polySpace (sphere (0 : Rn (d + 1)) 1) k ≤ Submodule.span ℝ (range w) := by
    intro f hf
    obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun β hβ ↦ monomial_sphere_mem_span β (p.coeff β) ?_
    exact (MvPolynomial.le_totalDegree hβ).trans hp
  have : FiniteDimensional ℝ (Submodule.span ℝ (range w)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range w)
  refine (Submodule.finrank_mono hle).trans ((finrank_range_le_card w).trans ?_)
  simp [mul_comm]

/-- The diagonal of the kernel of the sphere is invariant under the linear isometries. -/
private lemma kernel_sphere_isometry {d k : ℕ}
    {K : sphere (0 : Rn (d + 1)) 1 → sphere (0 : Rn (d + 1)) 1 → ℝ}
    (hK : IsKernel (polySpace (sphere (0 : Rn (d + 1)) 1) k)
      (volume : Measure (Rn (d + 1))).toSphere K)
    (U : Rn (d + 1) ≃ₗᵢ[ℝ] Rn (d + 1))
    (V W : sphere (0 : Rn (d + 1)) 1 → sphere (0 : Rn (d + 1)) 1)
    (hV : ∀ x, (V x : Rn (d + 1)) = U x) (hW : ∀ x, (W x : Rn (d + 1)) = U.symm x)
    (x : sphere (0 : Rn (d + 1)) 1) : K (V x) (V x) = K x x := by
  set σ := (volume : Measure (Rn (d + 1))).toSphere
  have hL2 : IsL2Space (polySpace (sphere (0 : Rn (d + 1)) 1) k) σ := isL2Space_sphere k
  have hVW : ∀ z, V (W z) = z := fun z ↦ Subtype.ext (by rw [hV, hW, U.apply_symm_apply])
  have hWV : ∀ z, W (V z) = z := fun z ↦ Subtype.ext (by rw [hW, hV, U.symm_apply_apply])
  have hVeq : V = Subtype.map U fun x hx ↦ by simpa using hx :=
    funext fun x ↦ Subtype.ext (hV x)
  have hVc : Continuous V := hVeq ▸ U.continuous.subtype_map _
  have hVm : MeasurePreserving V σ σ := by
    refine ⟨hVc.measurable, ?_⟩
    rw [hVeq, U.map_toSphere, U.measurePreserving.map_eq]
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

/-- The diagonal of the kernel of the sphere is constant. -/
private lemma kernel_sphere_diag_eq {d k : ℕ}
    {K : sphere (0 : Rn (d + 1)) 1 → sphere (0 : Rn (d + 1)) 1 → ℝ}
    (hK : IsKernel (polySpace (sphere (0 : Rn (d + 1)) 1) k)
      (volume : Measure (Rn (d + 1))).toSphere K)
    (x ξ : sphere (0 : Rn (d + 1)) 1) : K x x = K ξ ξ := by
  set U := (ℝ ∙ ((ξ : Rn (d + 1)) - x))ᗮ.reflection
  have hUx : U ξ = x := Submodule.reflection_sub (by simp)
  have hmem : ∀ z : sphere (0 : Rn (d + 1)) 1, U z ∈ sphere (0 : Rn (d + 1)) 1 := by simp
  have hmem' : ∀ z : sphere (0 : Rn (d + 1)) 1, U.symm z ∈ sphere (0 : Rn (d + 1)) 1 := by simp
  have h := kernel_sphere_isometry hK U (fun z ↦ ⟨U z, hmem z⟩) (fun z ↦ ⟨U.symm z, hmem' z⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ξ
  have : (⟨U ξ, hmem ξ⟩ : sphere (0 : Rn (d + 1)) 1) = x := Subtype.ext hUx
  rwa [this] at h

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
  have hconst : ∀ x, K x x = K ξ ξ := fun x ↦ kernel_sphere_diag_eq hK x ξ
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

end RealSampling
