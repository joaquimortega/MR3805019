/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Defs

/-!
# The spaces `H_k(M)`

Elementary properties of the restrictions of polynomials. See `blueprint/M01_Hilbert.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ} {M : Set (Rn m)}

theorem polyFun_apply (p : MvPolynomial (Fin m) ℝ) (x : M) :
    polyFun M p x = MvPolynomial.eval (fun i ↦ (x : Rn m) i) p := rfl

theorem polyFun_mul (p q : MvPolynomial (Fin m) ℝ) :
    polyFun M (p * q) = polyFun M p * polyFun M q := by
  ext x; simp [polyFun_apply]

/-- Substituting polynomials of degree `≤ D` multiplies the total degree at most by `D`. -/
theorem totalDegree_aeval_le {σ τ : Type*} {q : σ → MvPolynomial τ ℝ} {D : ℕ}
    (hq : ∀ i, (q i).totalDegree ≤ D) (f : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval q f).totalDegree ≤ D * f.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun α hα ↦
    (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ α.support, (q i ^ α i).totalDegree
      ≤ ∑ i ∈ α.support, D * α i := Finset.sum_le_sum fun i _ ↦
        (MvPolynomial.totalDegree_pow _ _).trans <| by
          rw [mul_comm D]
          exact Nat.mul_le_mul_left _ (hq i)
    _ = D * α.sum fun _ e ↦ e := by rw [Finsupp.sum, Finset.mul_sum]
    _ ≤ D * f.totalDegree := Nat.mul_le_mul_left _ (MvPolynomial.le_totalDegree hα)

theorem mem_polySpace_iff {k : ℕ} {f : M → ℝ} :
    f ∈ polySpace M k ↔ ∃ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k ∧ polyFun M p = f := by
  simp [polySpace, Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree]

instance finiteDimensional_polySpace (k : ℕ) : FiniteDimensional ℝ (polySpace M k) := by
  unfold polySpace
  infer_instance

theorem polySpace_mono : Monotone (polySpace M) := by
  intro j k hjk f hf
  obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
  exact mem_polySpace_iff.2 ⟨p, hp.trans hjk, rfl⟩

theorem const_mem_polySpace (c : ℝ) (k : ℕ) : (fun _ : M ↦ c) ∈ polySpace M k := by
  refine mem_polySpace_iff.2 ⟨MvPolynomial.C c, by simp, ?_⟩
  ext x; simp [polyFun_apply]

theorem mul_mem_polySpace {j k : ℕ} {f g : M → ℝ} (hf : f ∈ polySpace M j)
    (hg : g ∈ polySpace M k) : f * g ∈ polySpace M (j + k) := by
  obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
  obtain ⟨q, hq, rfl⟩ := mem_polySpace_iff.1 hg
  exact mem_polySpace_iff.2
    ⟨p * q, (MvPolynomial.totalDegree_mul p q).trans (add_le_add hp hq), polyFun_mul p q⟩

theorem coord_mem_polySpace (i : Fin m) : (fun x : M ↦ (x : Rn m) i) ∈ polySpace M 1 := by
  refine mem_polySpace_iff.2 ⟨MvPolynomial.X i, (MvPolynomial.totalDegree_X i).le, ?_⟩
  ext x; simp [polyFun_apply]

theorem continuous_of_mem_polySpace {k : ℕ} {f : M → ℝ} (hf : f ∈ polySpace M k) :
    Continuous f := by
  obtain ⟨p, -, rfl⟩ := mem_polySpace_iff.1 hf
  exact (MvPolynomial.continuous_eval p).comp <| continuous_pi fun i ↦
    (PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal

theorem dimPoly_pos (hM : M.Nonempty) (k : ℕ) : 0 < dimPoly M k := by
  obtain ⟨x, hx⟩ := hM
  have : Nontrivial (polySpace M k) := by
    refine ⟨⟨_, const_mem_polySpace 1 k⟩, 0, fun h ↦ ?_⟩
    exact one_ne_zero (congrFun (congrArg Subtype.val h) ⟨x, hx⟩)
  exact Module.finrank_pos

theorem dimPoly_mono : Monotone (dimPoly M) := by
  exact fun j k hjk ↦ Submodule.finrank_mono (polySpace_mono hjk)

end RealSampling
