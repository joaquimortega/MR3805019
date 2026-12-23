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
  sorry

theorem mem_polySpace_iff {k : ℕ} {f : M → ℝ} :
    f ∈ polySpace M k ↔ ∃ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k ∧ polyFun M p = f := by
  sorry

instance finiteDimensional_polySpace (k : ℕ) : FiniteDimensional ℝ (polySpace M k) := by
  sorry

theorem polySpace_mono : Monotone (polySpace M) := by
  sorry

theorem const_mem_polySpace (c : ℝ) (k : ℕ) : (fun _ : M ↦ c) ∈ polySpace M k := by
  sorry

theorem mul_mem_polySpace {j k : ℕ} {f g : M → ℝ} (hf : f ∈ polySpace M j)
    (hg : g ∈ polySpace M k) : f * g ∈ polySpace M (j + k) := by
  sorry

theorem coord_mem_polySpace (i : Fin m) : (fun x : M ↦ (x : Rn m) i) ∈ polySpace M 1 := by
  sorry

theorem continuous_of_mem_polySpace {k : ℕ} {f : M → ℝ} (hf : f ∈ polySpace M k) :
    Continuous f := by
  sorry

theorem dimPoly_pos (hM : M.Nonempty) (k : ℕ) : 0 < dimPoly M k := by
  sorry

theorem dimPoly_mono : Monotone (dimPoly M) := by
  sorry

end RealSampling
