/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Algebra
public import Pluripotential.Variety.Convergence
public import RealSampling.Algebra.HilbertFunction
public import RealSampling.Equilibrium
public import RealSampling.Extremal.LeviForm
public import RealSampling.Extremal.Proposition7
public import RealSampling.Hilbert.OffDiagonal

/-!
# The theorem of Berman, Boucksom and Witt Nyström on real algebraic varieties

The statement `BermanBoucksomWittNystrom`, which the main theorems use, is proved for every subset
`M` of `ℝᵐ`, every measure and every weight (`bermanBoucksomWittNystrom`). The convergence is
`Pluripotential.tendsto_bergmanOn` on the complexification `X` of `M`; here the objects of the paper
are compared with those of that theorem. See `blueprint/M18_Varieties.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The real polynomial with the real parts of the coefficients. -/
private noncomputable abbrev reCoeff (p : MvPolynomial (Fin m) ℂ) : MvPolynomial (Fin m) ℝ :=
  coeffPart Complex.reCLM.toLinearMap.toAddMonoidHom p

/-- The real polynomial with the imaginary parts of the coefficients. -/
private noncomputable abbrev imCoeff (p : MvPolynomial (Fin m) ℂ) : MvPolynomial (Fin m) ℝ :=
  coeffPart Complex.imCLM.toLinearMap.toAddMonoidHom p

/-- A complex polynomial is `re + i im`, with the real and imaginary parts of the coefficients. -/
private lemma polyEval_eq_re_add_im (p : MvPolynomial (Fin m) ℂ) (z : Cn m) :
    Pluripotential.polyEval p z =
      Pluripotential.polyEval (MvPolynomial.map (algebraMap ℝ ℂ) (reCoeff p)) z +
        Complex.I * Pluripotential.polyEval (MvPolynomial.map (algebraMap ℝ ℂ) (imCoeff p)) z := by
  have h : p = MvPolynomial.map (algebraMap ℝ ℂ) (reCoeff p) +
      MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (imCoeff p) := by
    ext d
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, reCoeff, imCoeff, coeff_coeffPart,
      Complex.coe_algebraMap]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  conv_lhs => rw [h]
  simp only [Pluripotential.polyEval, map_add, map_mul, MvPolynomial.eval_C]

/-- The value of a real polynomial at a real point. -/
private lemma polyEval_map_toCn (q : MvPolynomial (Fin m) ℝ) (x : Rn m) :
    Pluripotential.polyEval (MvPolynomial.map (algebraMap ℝ ℂ) q) (toCn x) =
      (MvPolynomial.eval (fun i ↦ x i) q : ℂ) :=
  (MvPolynomial.map_eval (algebraMap ℝ ℂ) (fun i ↦ x i) q).symm

/-- The value of a complex polynomial at a real point. -/
private lemma polyEval_toCn (p : MvPolynomial (Fin m) ℂ) (x : Rn m) :
    Pluripotential.polyEval p (toCn x) = (MvPolynomial.eval (fun i ↦ x i) (reCoeff p) : ℂ) +
      Complex.I * (MvPolynomial.eval (fun i ↦ x i) (imCoeff p) : ℂ) := by
  rw [polyEval_eq_re_add_im, polyEval_map_toCn, polyEval_map_toCn]

/-- A complex polynomial that vanishes on the real points of `M` vanishes on the
complexification. -/
private lemma polyEval_eq_zero_of_real {p : MvPolynomial (Fin m) ℂ}
    (hp : ∀ x ∈ M, Pluripotential.polyEval p (toCn x) = 0) {z : Cn m}
    (hz : z ∈ complexification M) : Pluripotential.polyEval p z = 0 := by
  have h0 (x : Rn m) (hx : x ∈ M) : MvPolynomial.eval (fun i ↦ x i) (reCoeff p) = 0 ∧
      MvPolynomial.eval (fun i ↦ x i) (imCoeff p) = 0 := by
    have h := hp x hx
    rw [polyEval_toCn, mul_comm] at h
    exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
  have h1 (q : MvPolynomial (Fin m) ℝ) (hq : q ∈ idealOf M) :
      Pluripotential.polyEval (MvPolynomial.map (algebraMap ℝ ℂ) q) z = 0 := by
    rw [Pluripotential.polyEval, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact hz q hq
  rw [polyEval_eq_re_add_im, h1 _ fun x hx ↦ (h0 x hx).1, h1 _ fun x hx ↦ (h0 x hx).2,
    mul_zero, add_zero]

/-- The complexification is the smallest complex algebraic set that contains `M`. -/
theorem complexification_eq_zariskiHull (M : Set (Rn m)) :
    complexification M = Pluripotential.zariskiHull (toCn '' M) := by
  refine Subset.antisymm (fun z hz p hp ↦ ?_) fun z hz q hq ↦ ?_
  · exact polyEval_eq_zero_of_real (fun x hx ↦ hp _ (mem_image_of_mem _ hx)) hz
  · have h := hz (MvPolynomial.map (algebraMap ℝ ℂ) q) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [polyEval_map_toCn, hq x hx, Complex.ofReal_zero])
    rwa [Pluripotential.polyEval, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at h

/-- The points of `M` belong to the complexification. -/
theorem toCn_mem_complexification {x : Rn m} (hx : x ∈ M) : toCn x ∈ complexification M := by
  rw [complexification_eq_zariskiHull]
  exact fun p hp ↦ hp _ (mem_image_of_mem _ hx)

/-- The complexification is closed. -/
theorem isClosed_complexification (M : Set (Rn m)) : IsClosed (complexification M) := by
  rw [complexification_eq_zariskiHull]
  simp only [Pluripotential.zariskiHull, ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_eq (Pluripotential.continuous_polyEval p) continuous_const

/-- The spaces of polynomials on the real points of `M`: a real basis of `H_k(M)` gives a complex
basis, so the dimensions are equal. -/
private lemma polyDim_image_toCn (M : Set (Rn m)) (k : ℕ) :
    Pluripotential.polyDim (toCn '' M) k = dimPoly M k := by
  set b := Module.finBasis ℝ (polySpace M k)
  choose q hq hqb using fun i ↦ mem_polySpace_iff.1 (b i).property
  set Q : Fin (Module.finrank ℝ (polySpace M k)) → MvPolynomial (Fin m) ℂ :=
    fun i ↦ MvPolynomial.map (algebraMap ℝ ℂ) (q i)
  set f : Fin (Module.finrank ℝ (polySpace M k)) → (toCn '' M → ℂ) :=
    fun i ↦ Pluripotential.evalOn (toCn '' M) (Q i)
  have hf (i) (x : M) : f i ⟨toCn x, mem_image_of_mem _ x.property⟩ = ((b i : M → ℝ) x : ℂ) := by
    rw [← hqb i]
    exact polyEval_map_toCn (q i) x
  have hli : LinearIndependent ℂ f := by
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    have hx (x : M) : ∑ j, c j * ((b j : M → ℝ) x : ℂ) = 0 := by
      simpa [hf] using congrFun hc ⟨toCn x, mem_image_of_mem _ x.property⟩
    have hpart (g : ℂ →L[ℝ] ℝ) : g (c i) = 0 := by
      refine Fintype.linearIndependent_iff.1 b.linearIndependent (fun j ↦ g (c j)) ?_ i
      refine Subtype.ext (funext fun x ↦ ?_)
      have h := congrArg g (hx x)
      have e (j) : c j * ((b j : M → ℝ) x : ℂ) = (b j : M → ℝ) x • c j := by
        rw [Complex.real_smul, mul_comm]
      simp only [e, map_sum, map_smul, map_zero, smul_eq_mul] at h
      simpa [mul_comm] using h
    exact Complex.ext (hpart Complex.reCLM) (hpart Complex.imCLM)
  have hspan : Submodule.span ℂ (range f) = Pluripotential.polySpaceOn (toCn '' M) k := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      refine Submodule.mem_map_of_mem ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 ?_)
      exact (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans (hq i)
    · rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hp
      have key (r : MvPolynomial (Fin m) ℝ) (hr : r.totalDegree ≤ k) :
          Pluripotential.evalOn (toCn '' M) (MvPolynomial.map (algebraMap ℝ ℂ) r) ∈
            Submodule.span ℂ (range f) := by
        set g : polySpace M k := ⟨polyFun M r, mem_polySpace_iff.2 ⟨r, hr, rfl⟩⟩
        have h : Pluripotential.evalOn (toCn '' M) (MvPolynomial.map (algebraMap ℝ ℂ) r) =
            ∑ i, (b.repr g i : ℂ) • f i := by
          funext y
          obtain ⟨_, x, hx, rfl⟩ := y
          have hg := congrArg (fun v : polySpace M k ↦ (v : M → ℝ) ⟨x, hx⟩) (b.sum_repr g)
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul] at hg
          refine (polyEval_map_toCn r x).trans ?_
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, hf _ ⟨x, hx⟩]
          exact_mod_cast hg.symm
        rw [h]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
      have h : Pluripotential.evalOn (toCn '' M) p =
          Pluripotential.evalOn (toCn '' M) (MvPolynomial.map (algebraMap ℝ ℂ) (reCoeff p)) +
            Complex.I •
              Pluripotential.evalOn (toCn '' M)
                (MvPolynomial.map (algebraMap ℝ ℂ) (imCoeff p)) :=
        funext fun y ↦ polyEval_eq_re_add_im p y
      rw [h]
      exact add_mem (key _ ((totalDegree_coeffPart_le _ p).trans hp))
        (Submodule.smul_mem _ _ (key _ ((totalDegree_coeffPart_le _ p).trans hp)))
  rw [Pluripotential.polyDim, ← hspan, finrank_span_eq_card hli, Fintype.card_fin, dimPoly]

/-- The real and the complex dimension of the spaces of polynomials are equal. -/
theorem polyDim_complexification (M : Set (Rn m)) (k : ℕ) :
    Pluripotential.polyDim (complexification M) k = dimPoly M k := by
  rw [complexification_eq_zariskiHull, Pluripotential.polyDim_zariskiHull, polyDim_image_toCn]

/-- The functions of the smooth class are in the Lelong class of the paper. -/
theorem mem_lelongBelow_of_mem_smoothClass {K : Set M} {φ : M → ℝ} {Φ : Cn m → ℝ}
    (hΦφ : ∀ x ∈ K, Φ (toCn x) = φ x) {v : Cn m → ℝ}
    (hv : v ∈ Pluripotential.smoothClass ((fun x : M ↦ toCn (x : Rn m)) '' K) Φ) :
    v ∈ lelongBelow K φ := by
  obtain ⟨hvs, ⟨Cu, hu⟩, ⟨Cl, hl⟩, hvK⟩ := hv
  have hon : Pluripotential.IsSmoothPshOn v univ :=
    ⟨hvs.contDiff.contDiffOn, fun z _ ↦ hvs.posSemidef z⟩
  refine ⟨⟨hvs.contDiff.continuous.upperSemicontinuous,
    fun z w ↦ hon.le_circle_integral isOpen_univ fun _ _ ↦ mem_univ _, ⟨-Cl, ?_⟩,
    ⟨Cu, fun z ↦ ?_⟩⟩, fun x hx ↦ ?_⟩
  · rintro _ ⟨z, rfl⟩
    have h0 : 0 ≤ Pluripotential.logWeight z :=
      Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
    linarith [hl z]
  · simpa [Pluripotential.logWeight] using hu z
  · exact (hvK _ (mem_image_of_mem _ hx)).le.trans_eq (hΦφ x hx)

/-- The inclusion of `M` in `ℂᵐ` is continuous. -/
theorem continuous_toCn_val :
    Continuous fun x : M ↦ toCn (x : Rn m) :=
  Pluripotential.continuous_toCn.comp continuous_subtypeVal

/-- `log (1 + (a + τ)²)` is at most `log (1 + a²)` plus a constant. -/
private lemma log_add_sq_le (a τ : ℝ) :
    Real.log (1 + (a + τ) ^ 2) ≤ Real.log (1 + a ^ 2) + Real.log (2 + 2 * τ ^ 2) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  nlinarith [sq_nonneg (a - τ), mul_nonneg (sq_nonneg a) (sq_nonneg τ)]

/-- A function of the Lelong class that is below `φ` on `K` is, after a small change, below a smooth
plurisubharmonic function of logarithmic growth that is smaller than `Φ` on the image of `K`. -/
private lemma exists_smooth_of_mem_lelongBelow {K : Set M} (hK : IsCompact K) {φ : M → ℝ}
    {Φ : Cn m → ℝ} (hΦ : Continuous Φ) (hΦφ : ∀ x ∈ K, Φ (toCn x) = φ x) {u : Cn m → ℝ}
    (hu : u ∈ lelongBelow K φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : Cn m → ℝ, Pluripotential.IsSmoothPsh w ∧ Pluripotential.HasLogGrowth 1 w ∧
      (∀ y ∈ (fun x : M ↦ toCn (x : Rn m)) '' K, w y < Φ y) ∧ ∀ z, u z - δ ≤ w z := by
  obtain ⟨hu, huK⟩ := hu
  set L := (fun x : M ↦ toCn (x : Rn m)) '' K
  have hL : IsCompact L := hK.image continuous_toCn_val
  set O : Set (Cn m × Cn m) := {q | u q.2 - Φ q.1 < δ / 2}
  have hO : IsOpen O := by
    have h : UpperSemicontinuous fun q : Cn m × Cn m ↦ u q.2 + -Φ q.1 :=
      (hu.upperSemicontinuous.comp continuous_snd).add
        (hΦ.comp continuous_fst).neg.upperSemicontinuous
    exact h.isOpen_preimage (δ / 2)
  have hdiag : (fun y ↦ (y, y)) '' L ⊆ O := by
    rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    change u (toCn x) - Φ (toCn x) < δ / 2
    rw [hΦφ x hx]
    linarith [huK x hx]
  obtain ⟨τ, hτ, hτO⟩ :=
    (hL.image (continuous_id.prodMk continuous_id)).exists_cthickening_subset_open hO hdiag
  obtain ⟨w, hw, hlevi, huw, hwB⟩ := hu.exists_smoothing hτ
  refine ⟨fun z ↦ w z - 3 * δ / 4, ⟨hw.sub contDiff_const, fun z ↦ ?_⟩, ?_, fun y hy ↦ ?_,
    fun z ↦ by linarith [huw z]⟩
  · have h2 : ContDiffAt ℝ 2 (fun z ↦ w z - 3 * δ / 4) z :=
      (hw.sub contDiff_const).contDiffAt.of_le (by norm_cast)
    refine (Pluripotential.posSemidef_complexHessian_iff h2).2 fun v ↦ ?_
    have hD : fderiv ℝ (fun z ↦ w z - 3 * δ / 4) = fderiv ℝ w :=
      funext fun _ ↦ fderiv_sub_const _
    have h := hlevi z v
    rw [Hormander.levi] at h
    rw [hD]
    linarith
  · obtain ⟨C, hC⟩ := hu.growth
    refine ⟨C + Real.log (2 + 2 * τ ^ 2) - 3 * δ / 4, fun z ↦ ?_⟩
    have h := hwB z (Real.log (1 + ‖z‖ ^ 2) + Real.log (2 + 2 * τ ^ 2) + C) fun y hy ↦ by
      have hn : ‖y‖ ≤ ‖z‖ + τ := by
        rw [mem_closedBall, dist_eq_norm] at hy
        linarith [norm_le_norm_add_norm_sub' y z]
      refine (hC y).trans (add_le_add_left (le_trans ?_ (log_add_sq_le _ _)) C)
      exact Real.log_le_log (by positivity) (by gcongr)
    rw [Pluripotential.logWeight, one_mul]
    linarith
  · have h := hwB y (Φ y + δ / 2) fun y' hy' ↦ by
      have h1 : (y, y') ∈ O := by
        refine hτO (mem_cthickening_of_dist_le _ (y, y) τ _ (mem_image_of_mem _ hy) ?_)
        rw [Prod.dist_eq, dist_self]
        exact max_le hτ.le hy'
      change u y' - Φ y < δ / 2 at h1
      linarith
    linarith

/-- On the complexification the extremal function is the supremum of the smooth class. The function
`Φ` is any continuous extension of the weight. -/
theorem extremal_eq_envelope {K : Set M} (hK : IsCompact K) {φ : M → ℝ}
    {Φ : Cn m → ℝ} (hΦ : Continuous Φ) (hΦφ : ∀ x ∈ K, Φ (toCn x) = φ x) {z : Cn m}
    (hz : ∃ B : ℝ, ∀ u ∈ lelongBelow K φ, u z ≤ B) :
    extremal K φ z = Pluripotential.envelope ((fun x : M ↦ toCn (x : Rn m)) '' K) Φ z := by
  obtain ⟨B, hB⟩ := hz
  set L := (fun x : M ↦ toCn (x : Rn m)) '' K
  have hL : IsCompact L := hK.image continuous_toCn_val
  have hne : (Pluripotential.smoothClass L Φ).Nonempty := Pluripotential.smoothClass_nonempty hL hΦ
  have hsub : ∀ v ∈ Pluripotential.smoothClass L Φ, v ∈ lelongBelow K φ :=
    fun v hv ↦ mem_lelongBelow_of_mem_smoothClass hΦφ hv
  have hbdd : BddAbove ((fun v : Cn m → ℝ ↦ v z) '' lelongBelow K φ) :=
    ⟨B, by rintro _ ⟨u, hu, rfl⟩; exact hB u hu⟩
  have hbdd' : BddAbove ((fun v : Cn m → ℝ ↦ v z) '' Pluripotential.smoothClass L Φ) :=
    hbdd.mono (image_mono hsub)
  obtain ⟨v, hv⟩ := hne
  refine le_antisymm (csSup_le ⟨_, mem_image_of_mem _ (hsub v hv)⟩ ?_)
    (csSup_le ⟨_, mem_image_of_mem _ hv⟩ ?_)
  · rintro _ ⟨u, hu, rfl⟩
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨w, hw, hwg, hwK, huw⟩ := exists_smooth_of_mem_lelongBelow hK hΦ hΦφ hu hδ
    obtain ⟨v', hv', hmax⟩ := Pluripotential.exists_max_le_smoothClass hL hΦ hw hwg hwK hv
    have h : v' z ≤ Pluripotential.envelope L Φ z := le_csSup hbdd' (mem_image_of_mem _ hv')
    have h' := (huw z).trans ((le_max_left _ _).trans (hmax z))
    linarith
  · rintro _ ⟨u, hu, rfl⟩
    exact le_csSup hbdd (mem_image_of_mem _ (hsub u hu))

/-- A regular chart of the paper is a holomorphic chart. -/
theorem IsRegularChart.isHolChart {X : Set (Cn m)} {W : Set (Cn n)} {F : Cn n → Cn m}
    {h : Cn m → Cn n} (H : IsRegularChart X W F h) : Pluripotential.IsHolChart X W F h :=
  ⟨H.isOpen, H.differentiableOn, H.injective_fderiv, H.exists_isOpen, H.continuousOn,
    H.leftInvOn⟩

/-- A holomorphic chart is a regular chart of the paper. -/
theorem isRegularChart_of_isHolChart {X : Set (Cn m)} {W : Set (Cn n)} {F : Cn n → Cn m}
    {h : Cn m → Cn n} (H : Pluripotential.IsHolChart X W F h) : IsRegularChart X W F h :=
  ⟨H.isOpen, H.differentiableOn, H.injective_fderiv, H.exists_isOpen, H.continuousOn,
    H.leftInvOn⟩

/-- The image of a chart of a closed set is a Borel set. -/
theorem measurableSet_image_chart {X : Set (Cn m)} (hX : IsClosed X) {W : Set (Cn n)}
    {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : Pluripotential.IsHolChart X W F h) :
    MeasurableSet (F '' W) := by
  obtain ⟨U, hU, hUF⟩ := hF.exists_isOpen
  rw [hUF]
  exact hX.measurableSet.inter hU.measurableSet

/-- The points of a closed set that are in no chart form a Borel set. -/
theorem measurableSet_not_chart {X : Set (Cn m)} (hX : IsClosed X) :
    MeasurableSet {y : Cn m | ¬ ∃ (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n),
      Pluripotential.IsHolChart X W F h ∧ y ∈ F '' W} := by
  set O : Set (Cn m) := ⋃₀ {U | IsOpen U ∧ ∃ (W : Set (Cn n)) (F : Cn n → Cn m)
    (h : Cn m → Cn n), Pluripotential.IsHolChart X W F h ∧ F '' W = X ∩ U}
  have hO : IsOpen O := isOpen_sUnion fun U hU ↦ hU.1
  have h : {y : Cn m | ∃ (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n),
      Pluripotential.IsHolChart X W F h ∧ y ∈ F '' W} = X ∩ O := by
    ext y
    constructor
    · rintro ⟨W, F, h, hF, hy⟩
      obtain ⟨U, hU, hUF⟩ := hF.exists_isOpen
      have hy' := hUF ▸ hy
      exact ⟨hy'.1, U, ⟨hU, W, F, h, hF, hUF⟩, hy'.2⟩
    · rintro ⟨hyX, U, ⟨-, W, F, h, hF, hUF⟩, hyU⟩
      exact ⟨W, F, h, hF, hUF ▸ ⟨hyX, hyU⟩⟩
  rw [← compl_ofPred, h]
  exact (hX.measurableSet.inter hO.measurableSet).compl

/-- The envelope of the class is locally bounded if the functions of the Lelong class are. -/
theorem isLocallyBoundedOn_of_lelongBelow {K : Set M} {φ : M → ℝ} {Φ : Cn m → ℝ}
    (hΦφ : ∀ x ∈ K, Φ (toCn x) = φ x)
    (hb : ∀ z ∈ complexification M, ∃ U ∈ 𝓝 z, ∃ B : ℝ, ∀ w ∈ U ∩ complexification M,
      ∀ u ∈ lelongBelow K φ, u w ≤ B) :
    Pluripotential.IsLocallyBoundedOn (complexification M)
      ((fun x : M ↦ toCn (x : Rn m)) '' K) Φ := by
  intro y hy
  obtain ⟨U, hU, B, hB⟩ := hb y hy
  exact ⟨U, hU, B, fun x hx v hv ↦ hB x hx v (mem_lelongBelow_of_mem_smoothClass hΦφ hv)⟩

/-- On the complexification the two regularized functions are equal. -/
theorem extremalReg_eq_envelopeReg {K : Set M} (hK : IsCompact K) {φ : M → ℝ}
    {Φ : Cn m → ℝ} (hΦ : Continuous Φ) (hΦφ : ∀ x ∈ K, Φ (toCn x) = φ x)
    (hb : ∀ z ∈ complexification M, ∃ U ∈ 𝓝 z, ∃ B : ℝ, ∀ w ∈ U ∩ complexification M,
      ∀ u ∈ lelongBelow K φ, u w ≤ B) {y : Cn m} (hy : y ∈ complexification M) :
    extremalReg K φ y = Pluripotential.envelopeReg (complexification M)
      ((fun x : M ↦ toCn (x : Rn m)) '' K) Φ y := by
  obtain ⟨U, hU, B, hB⟩ := hb y hy
  refine limsup_congr ?_
  filter_upwards [inter_mem_nhdsWithin (complexification M) (interior_mem_nhds.2 hU)] with w hw
  exact extremal_eq_envelope hK hΦ hΦφ ⟨B, fun u hu ↦ hB w ⟨interior_subset hw.2, hw.1⟩ u hu⟩

/-- The integral in a chart, for the image of a measure on `M`. -/
theorem setIntegral_map_chart {ν : Measure M} {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : Pluripotential.IsHolChart (complexification M) W F h) {f : Cn n → ℝ}
    (hf : Continuous f) :
    ∫ y in F '' W, f (h y) ∂(ν.map fun x : M ↦ toCn (x : Rn m)) =
      ∫ x in {x : M | toCn x ∈ F '' W}, f (h (toCn x)) ∂ν := by
  have hto : Measurable fun x : M ↦ toCn (x : Rn m) := continuous_toCn_val.measurable
  have hS := measurableSet_image_chart (isClosed_complexification M) hF
  have hg : AEStronglyMeasurable (fun y ↦ f (h y))
      ((ν.map fun x : M ↦ toCn (x : Rn m)).restrict (F '' W)) :=
    (hf.comp_continuousOn hF.continuousOn).aestronglyMeasurable hS
  rw [Measure.restrict_map hto hS] at hg ⊢
  exact integral_map hto.aemeasurable hg

/-- The image in `ℂᵐ` of the equilibrium measure of the paper. -/
theorem IsEquilibriumMeasure.isEquilibriumOn_map {K : Set M} (hK : IsCompact K) {φ : M → ℝ}
    {Φ : Cn m → ℝ} (hΦ : Continuous Φ) (hΦφ : ∀ x ∈ K, Φ (toCn x) = φ x) {ν : Measure M}
    (hν : IsEquilibriumMeasure n M K φ ν) :
    Pluripotential.IsLocallyBoundedOn (complexification M) ((fun x : M ↦ toCn (x : Rn m)) '' K) Φ ∧
      Pluripotential.IsEquilibriumOn n (complexification M)
        ((fun x : M ↦ toCn (x : Rn m)) '' K) Φ (ν.map fun x : M ↦ toCn (x : Rn m)) := by
  have hto : Measurable fun x : M ↦ toCn (x : Rn m) := continuous_toCn_val.measurable
  have hX := isClosed_complexification M
  have := hν.isFiniteMeasure
  refine ⟨isLocallyBoundedOn_of_lelongBelow hΦφ hν.locallyBounded,
    ⟨inferInstance, fun W F h hF ↦ ?_, ?_⟩⟩
  · intro Ω' w hΩ' hsub hw hanti hlim f hf hfc hfs
    have h1 := hν.isMongeAmpere W F h (isRegularChart_of_isHolChart hF) Ω' w hΩ' hsub
      (fun j ↦ ⟨(hw j).contDiffOn, (hw j).posSemidef⟩) hanti (fun z hz ↦ by
        have hzX : F z ∈ complexification M := by
          obtain ⟨U, -, hUF⟩ := hF.exists_isOpen
          exact (hUF ▸ mem_image_of_mem F (hsub hz) : F z ∈ complexification M ∩ U).1
        rw [Function.comp_apply, extremalReg_eq_envelopeReg hK hΦ hΦφ hν.locallyBounded hzX]
        exact hlim z hz) f hf hfc hfs
    beta_reduce
    rwa [setIntegral_map_chart hF hf]
  · rw [Measure.map_apply hto (measurableSet_not_chart hX)]
    refine measure_mono_null ?_ hν.singular
    intro x hx h'
    refine hx ?_
    obtain ⟨W, F, h, hF, hxF⟩ := h'
    exact ⟨W, F, h, hF.isHolChart, hxF⟩

/-- The image of the measure in `ℂᵐ` is nondegenerate on the complexification. -/
theorem isNondegenerateOn_map {μ : Measure M} {φ : M → ℝ} (hμ : IsWeightedMeasure M μ φ)
    (hS : IsCompact μ.support) :
    Pluripotential.IsNondegenerateOn (complexification M)
      ((fun x : M ↦ toCn (x : Rn m)) '' μ.support) (μ.map fun x : M ↦ toCn (x : Rn m)) := by
  have := hμ.isFiniteMeasure
  have hto : Measurable fun x : M ↦ toCn (x : Rn m) := continuous_toCn_val.measurable
  have hL := hS.image (continuous_toCn_val (M := M))
  refine ⟨inferInstance, hL, ?_, ?_, fun p hp z hz ↦ ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact toCn_mem_complexification x.property
  · rw [Measure.map_apply hto hL.measurableSet.compl]
    refine measure_mono_null ?_ Measure.measure_compl_support
    exact fun x hx h ↦ hx (mem_image_of_mem (fun y : M ↦ toCn (y : Rn m)) h)
  · have h := ae_of_ae_map hto.aemeasurable hp
    have h0 (q : MvPolynomial (Fin m) ℝ) (hq : polyFun M q =ᵐ[μ] 0) :
        ∀ x ∈ M, MvPolynomial.eval (fun i ↦ x i) q = 0 := fun x hx ↦
      congrFun (hμ.nondegenerate q hq) ⟨x, hx⟩
    have hre : ∀ x ∈ M, MvPolynomial.eval (fun i ↦ x i) (reCoeff p) = 0 := h0 _ (by
      filter_upwards [h] with x hx
      rw [polyEval_toCn, mul_comm] at hx
      simpa [polyFun_apply] using congrArg Complex.re hx)
    have him : ∀ x ∈ M, MvPolynomial.eval (fun i ↦ x i) (imCoeff p) = 0 := h0 _ (by
      filter_upwards [h] with x hx
      rw [polyEval_toCn, mul_comm] at hx
      simpa [polyFun_apply] using congrArg Complex.im hx)
    refine polyEval_eq_zero_of_real (fun x hx ↦ ?_) hz
    rw [polyEval_toCn, hre x hx, him x hx]
    simp

/-- The integral for the weighted measure. -/
private lemma integral_weightedMeasure_eq {μ : Measure M} {φ : M → ℝ} (hφ : Continuous φ) (k : ℕ)
    (f : M → ℝ) :
    ∫ x, f x ∂weightedMeasure μ φ k = ∫ x, f x * Real.exp (-(k * φ x)) ∂μ := by
  rw [weightedMeasure, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm]

/-- The integral of `|p|² e^{-kΦ}` for the image of the measure in `ℂᵐ`. -/
private lemma integral_sq_norm_map {μ : Measure M} {φ : M → ℝ} (hμ : IsWeightedMeasure M μ φ)
    {Φ : Cn m → ℝ} (hΦ : Continuous Φ) (hΦφ : ∀ x ∈ μ.support, Φ (toCn x) = φ x) {k : ℕ}
    {p : MvPolynomial (Fin m) ℂ} (hp : p.totalDegree ≤ k) :
    ∫ z, ‖Pluripotential.polyEval p z‖ ^ 2 * Real.exp (-(k * Φ z))
        ∂(μ.map fun x : M ↦ toCn (x : Rn m)) =
      (∫ x, polyFun M (reCoeff p) x ^ 2 ∂weightedMeasure μ φ k) +
        ∫ x, polyFun M (imCoeff p) x ^ 2 ∂weightedMeasure μ φ k := by
  have hL := hμ.isL2Space k k
  have hmem (q : MvPolynomial (Fin m) ℝ) (hq : q.totalDegree ≤ p.totalDegree) :
      polyFun M q ∈ polySpace M k := mem_polySpace_iff.2 ⟨q, hq.trans hp, rfl⟩
  have hre := hmem _ (totalDegree_coeffPart_le Complex.reCLM.toLinearMap.toAddMonoidHom p)
  have him := hmem _ (totalDegree_coeffPart_le Complex.imCLM.toLinearMap.toAddMonoidHom p)
  have hc : Continuous fun z : Cn m ↦
      ‖Pluripotential.polyEval p z‖ ^ 2 * Real.exp (-(k * Φ z)) :=
    ((Pluripotential.continuous_polyEval p).norm.pow 2).mul (by fun_prop)
  rw [integral_map continuous_toCn_val.measurable.aemeasurable hc.aestronglyMeasurable,
    ← integral_add (hL.memLp _ hre).integrable_sq (hL.memLp _ him).integrable_sq,
    integral_weightedMeasure_eq hμ.continuous]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae] with x hx
  rw [hΦφ x hx, Complex.sq_norm, polyEval_toCn, mul_comm Complex.I, Complex.normSq_add_mul_I,
    polyFun_apply, polyFun_apply]

/-- The Bernstein–Markov property for the image of the measure in `ℂᵐ`. -/
theorem hasBernsteinMarkov_map {μ : Measure M} {φ : M → ℝ} {K : ℕ → M → M → ℝ}
    (hBM : BernsteinMarkov μ φ K) (hμ : IsWeightedMeasure M μ φ) (hK : IsPolyKernel M μ φ K)
    {Φ : Cn m → ℝ} (hΦ : Continuous Φ) (hΦφ : ∀ x ∈ μ.support, Φ (toCn x) = φ x) :
    Pluripotential.HasBernsteinMarkov (μ.map fun x : M ↦ toCn (x : Rn m))
      ((fun x : M ↦ toCn (x : Rn m)) '' μ.support) Φ := by
  intro ε hε
  obtain ⟨C, hC⟩ := hBM ε hε
  refine ⟨C, fun k _ p hp ↦ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hL := hμ.isL2Space k k
  have key (q : MvPolynomial (Fin m) ℝ) (hq : q.totalDegree ≤ p.totalDegree) :
      polyFun M q x ^ 2 * Real.exp (-(k * φ x)) ≤
        C * Real.exp (ε * k) * ∫ y, polyFun M q y ^ 2 ∂weightedMeasure μ φ k := by
    have h := (hK k).sq_le hL (mem_polySpace_iff.2 ⟨q, hq.trans hp, rfl⟩) x
    refine (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hC k x hx) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [integral_sq_norm_map hμ hΦ hΦφ hp, mul_add, hΦφ x hx, Complex.sq_norm, polyEval_toCn,
    mul_comm Complex.I, Complex.normSq_add_mul_I, add_mul]
  exact add_le_add (key _ (totalDegree_coeffPart_le Complex.reCLM.toLinearMap.toAddMonoidHom p))
    (key _ (totalDegree_coeffPart_le Complex.imCLM.toLinearMap.toAddMonoidHom p))

/-- The reproducing kernel on the diagonal is the sum of the squares of the elements of an
orthonormal basis for the image of the measure in `ℂᵐ`. -/
private lemma diag_eq_sum_sq {μ : Measure M} {φ : M → ℝ} {K : ℕ → M → M → ℝ}
    (hμ : IsWeightedMeasure M μ φ) (hK : IsPolyKernel M μ φ K) (hS : IsCompact μ.support)
    {Φ : Cn m → ℝ} (hΦ : Continuous Φ) (hΦφ : ∀ x ∈ μ.support, Φ (toCn x) = φ x) {k : ℕ}
    {e : Fin (Pluripotential.polyDim (complexification M) k) → MvPolynomial (Fin m) ℂ}
    (he : Pluripotential.IsONBOn (complexification M) (μ.map fun x : M ↦ toCn (x : Rn m)) Φ k e)
    (x : M) : K k x x = ∑ i, ‖Pluripotential.polyEval (e i) (toCn x)‖ ^ 2 := by
  have hadm := (isNondegenerateOn_map hμ hS).isAdmissibleOn hΦ k
  have hL := hμ.isL2Space k k
  have hx := toCn_mem_complexification x.property
  have hsum : Pluripotential.bergmanOn Φ k e (toCn x) =
      (∑ i, ‖Pluripotential.polyEval (e i) (toCn x)‖ ^ 2) * Real.exp (-(k * Φ (toCn x))) := rfl
  refine le_antisymm ?_ ?_
  · obtain ⟨q, hq, hqK⟩ := mem_polySpace_iff.1 ((hK k).mem x)
    have hdeg : (MvPolynomial.map (algebraMap ℝ ℂ) q).totalDegree ≤ k :=
      (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hq
    have h := he.sq_norm_le hadm hdeg hx
    have hint : ∫ z, ‖Pluripotential.polyEval (MvPolynomial.map (algebraMap ℝ ℂ) q) z‖ ^ 2 *
          Real.exp (-(k * Φ z)) ∂(μ.map fun x : M ↦ toCn (x : Rn m)) = K k x x := by
      have hre : reCoeff (MvPolynomial.map (algebraMap ℝ ℂ) q) = q := by
        ext d
        simp [reCoeff, coeff_coeffPart, MvPolynomial.coeff_map]
      have him : imCoeff (MvPolynomial.map (algebraMap ℝ ℂ) q) = 0 := by
        ext d
        simp [imCoeff, coeff_coeffPart, MvPolynomial.coeff_map]
      rw [integral_sq_norm_map hμ hΦ hΦφ hdeg, hre, him, hqK, (hK k).diag_eq x]
      simp
    rw [hint, hsum, polyEval_map_toCn, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ← polyFun_apply (M := M) q x, hqK, mul_right_comm] at h
    have h' := le_of_mul_le_mul_right h (Real.exp_pos _)
    rcases ((hK k).diag_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · rw [sq] at h'
      exact le_of_mul_le_mul_right h' h0
  · have h := he.bergmanOn_le hadm (y := toCn x)
      (mul_nonneg ((hK k).diag_nonneg x) (Real.exp_nonneg (-(k * Φ (toCn x))))) fun p hp ↦ ?_
    · rw [hsum] at h
      exact le_of_mul_le_mul_right h (Real.exp_pos _)
    have key (q : MvPolynomial (Fin m) ℝ) (hq : q.totalDegree ≤ p.totalDegree) :
        polyFun M q x ^ 2 ≤ K k x x * ∫ y, polyFun M q y ^ 2 ∂weightedMeasure μ φ k :=
      (hK k).sq_le hL (mem_polySpace_iff.2 ⟨q, hq.trans hp, rfl⟩) x
    rw [integral_sq_norm_map hμ hΦ hΦφ hp, mul_right_comm, Complex.sq_norm, polyEval_toCn,
      mul_comm Complex.I, Complex.normSq_add_mul_I]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    rw [mul_add]
    exact add_le_add (key _ (totalDegree_coeffPart_le Complex.reCLM.toLinearMap.toAddMonoidHom p))
      (key _ (totalDegree_coeffPart_le Complex.imCLM.toLinearMap.toAddMonoidHom p))

/-- A continuous function on a compact subset of `M` extends from `ℂᵐ`, with compact support. -/
theorem exists_extension_toCn {S : Set M} (hS : IsCompact S) (hne : S.Nonempty) {f : M → ℝ}
    (hf : Continuous f) :
    ∃ F : Cn m → ℝ, Continuous F ∧ HasCompactSupport F ∧ ∀ x ∈ S, F (toCn x) = f x := by
  set T : Set (Rn m) := Subtype.val '' S
  have hT : IsCompact T := hS.image continuous_subtypeVal
  have hTM : T ⊆ M := Subtype.coe_image_subset M S
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hT.isClosed
    ⟨fun t : T ↦ f ⟨t, hTM t.property⟩, hf.comp (continuous_subtypeVal.subtype_mk _)⟩
  set L : Set (Cn m) := toCn '' T
  have hL : IsCompact L := hT.image Pluripotential.continuous_toCn
  have hLne : L.Nonempty := (hne.image _).image _
  refine ⟨fun z ↦ g (Pluripotential.reCn z) * max 0 (1 - infDist z L),
    (g.continuous.comp Pluripotential.reCn.continuous).mul
      (continuous_const.max (continuous_const.sub (continuous_infDist_pt L))), ?_, fun x hx ↦ ?_⟩
  · refine HasCompactSupport.intro (hL.cthickening (r := 1)) fun z hz ↦ ?_
    have h : 1 < infDist z L := by
      by_contra! h
      refine hz ?_
      obtain ⟨y, hy, hd⟩ := hL.exists_infDist_eq_dist hLne z
      exact mem_cthickening_of_dist_le z y 1 L hy (hd ▸ h)
    rw [max_eq_left (by linarith), mul_zero]
  · have hxT : (x : Rn m) ∈ T := mem_image_of_mem _ hx
    have h1 : Pluripotential.reCn (toCn (x : Rn m)) = x := Pluripotential.reCn_toCn _
    have h2 : infDist (toCn (x : Rn m)) L = 0 := infDist_zero_of_mem (mem_image_of_mem _ hxT)
    have h3 : g (x : Rn m) = f x := DFunLike.congr_fun hg ⟨x, hxT⟩
    simp [h1, h2, h3]

/-- The set of real points of `ℂᵐ` is measurable. -/
theorem measurableSet_range_toCn :
    MeasurableSet (range (Pluripotential.toCn : Rn m → Cn m)) := by
  have h : range (Pluripotential.toCn : Rn m → Cn m) =
      {z | Pluripotential.toCn (Pluripotential.reCn z) = z} := by
    refine Subset.antisymm ?_ fun z hz ↦ ⟨_, hz⟩
    rintro _ ⟨x, rfl⟩
    exact congrArg Pluripotential.toCn (Pluripotential.reCn_toCn x)
  rw [h]
  exact (isClosed_eq (Pluripotential.continuous_toCn.comp Pluripotential.reCn.continuous)
    continuous_id).measurableSet

/-- The complexification of a variety with a chart of dimension `n` is a branched covering. -/
theorem exists_isCover_of_chart (hdim : HasAlgebraicDimLE n M) (hM : M.Nonempty) {W : Set (Cn n)}
    {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : IsRegularChart (complexification M) W F h)
    (hW : W.Nonempty) :
    ∃ (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) (d : ℕ),
      Pluripotential.IsCover (complexification M) π D d := by
  obtain ⟨C, hC⟩ := hasAlgebraicDimLE_iff.1 hdim
  have hF' := hF.isHolChart
  rw [complexification_eq_zariskiHull] at hF' ⊢
  exact Pluripotential.exists_isCover (hM.image _)
    ⟨C, fun k hk ↦ by rw [polyDim_image_toCn]; exact hC k hk⟩ hF' hW

/-- The complexification of a variety with an equilibrium measure is a branched covering. -/
theorem exists_isCover_complexification (hdim : HasAlgebraicDimLE n M) {K : Set M}
    {φ : M → ℝ} {ν : Measure M} (hν : IsEquilibriumMeasure n M K φ ν) :
    ∃ (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) (d : ℕ),
      Pluripotential.IsCover (complexification M) π D d := by
  obtain ⟨x, W, F, h, hF, hx⟩ : ∃ (x : M) (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n),
      IsRegularChart (complexification M) W F h ∧ toCn x ∈ F '' W := by
    by_contra h0
    refine hν.ne_zero (Measure.measure_univ_eq_zero.1 (measure_mono_null (fun x _ ↦ ?_)
      hν.singular))
    exact fun ⟨W, F, h, hF⟩ ↦ h0 ⟨x, W, F, h, hF⟩
  exact exists_isCover_of_chart hdim ⟨x, x.property⟩ hF (image_nonempty.1 ⟨_, hx⟩)

/-- The support of a weighted measure with an equilibrium measure is not empty. -/
theorem support_nonempty {μ ν : Measure M} {φ : M → ℝ}
    (hν : IsEquilibriumMeasure n M μ.support φ ν) : μ.support.Nonempty := by
  obtain ⟨x, -⟩ : (univ : Set M).Nonempty := by
    refine ne_empty_iff_nonempty.1 fun h ↦ hν.ne_zero (Measure.measure_univ_eq_zero.1 ?_)
    rw [h, measure_empty]
  refine ne_empty_iff_nonempty.1 fun h ↦ ?_
  obtain ⟨U, hU, B, hB⟩ := hν.locallyBounded _ (toCn_mem_complexification x.property)
  have hconst : (fun _ : Cn m ↦ max B 0 + 1) ∈ lelongBelow μ.support φ := by
    refine ⟨⟨upperSemicontinuous_const, fun _ _ ↦ ?_, ⟨max B 0 + 1, ?_⟩,
      ⟨max B 0 + 1, fun z ↦ ?_⟩⟩, fun y hy ↦ ?_⟩
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        inv_mul_cancel_left₀ Real.two_pi_pos.ne']
    · rintro _ ⟨_, rfl⟩
      exact le_rfl
    · exact le_add_of_nonneg_left (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))
    · rw [h] at hy
      exact hy.elim
  have h1 := hB _ ⟨mem_of_mem_nhds hU, toCn_mem_complexification x.property⟩ _ hconst
  linarith [le_max_left B 0]

/-- The support of a weighted measure is compact. -/
theorem IsWeightedMeasure.isCompact_support {μ : Measure M} {φ : M → ℝ}
    (hμ : IsWeightedMeasure M μ φ) : IsCompact μ.support := by
  obtain ⟨T, hT, hT0⟩ := hμ.exists_isCompact
  exact hT.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed hT.isClosed (mem_ae_iff.2 hT0))

/-- The image in `ℂᵐ` of a measure on `M` is carried by the real points. -/
theorem map_toCn_compl_range (ν : Measure M) :
    (ν.map fun x : M ↦ toCn (x : Rn m)) (range (Pluripotential.toCn : Rn m → Cn m))ᶜ = 0 := by
  rw [Measure.map_apply continuous_toCn_val.measurable measurableSet_range_toCn.compl]
  exact measure_mono_null (t := ∅) (fun x hx ↦ hx (mem_range_self _)) measure_empty

/-- **Theorem of Berman, Boucksom and Witt Nyström** on real algebraic varieties, which may be
singular and reducible, for every weighted measure with the Bernstein–Markov property. -/
theorem bermanBoucksomWittNystrom (n : ℕ) (M : Set (Rn m)) (μ : Measure M) (φ : M → ℝ)
    (K : ℕ → M → M → ℝ) : BermanBoucksomWittNystrom n M μ φ K := by
  intro hdim hμ hK hBM ν hν f hf _
  have := hμ.isFiniteMeasure
  have := hν.isFiniteMeasure
  have hS := hμ.isCompact_support
  have hne := support_nonempty hν
  have hto : Measurable fun x : M ↦ toCn (x : Rn m) := continuous_toCn_val.measurable
  obtain ⟨Φ, hΦ, -, hΦφ⟩ := exists_extension_toCn hS hne hμ.continuous
  obtain ⟨F, hF, hFc, hFf⟩ := exists_extension_toCn hS hne hf
  obtain ⟨π, D, d, hX⟩ := exists_isCover_complexification hdim hν
  have hnd := isNondegenerateOn_map hμ hS
  choose e he using fun k ↦ (hnd.isAdmissibleOn hΦ k).exists_isONBOn
  obtain ⟨hb, heq⟩ := hν.isEquilibriumOn_map hS hΦ hΦφ
  obtain ⟨hcar, hlim⟩ := Pluripotential.tendsto_bergmanOn hX hnd
    (image_subset_iff.2 fun x _ ↦ mem_range_self _) hΦ hb
    (hasBernsteinMarkov_map hBM hμ hK hΦ hΦφ) (fun k _ ↦ he k) heq (map_toCn_compl_range ν)
  have h := hlim F hF hFc
  have hνS : ∀ᵐ x ∂ν, x ∈ μ.support := by
    rw [Measure.map_apply hto (hS.image continuous_toCn_val).measurableSet.compl] at hcar
    refine measure_mono_null ?_ hcar
    rintro x hx ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext ((Pluripotential.reCn_toCn _).symm.trans
      ((congrArg Pluripotential.reCn hyx).trans (Pluripotential.reCn_toCn _)))
    exact hx (this ▸ hy)
  have hreal : (ν.map fun x : M ↦ toCn (x : Rn m)).real univ = (ν univ).toReal := by
    rw [measureReal_def, Measure.map_apply hto MeasurableSet.univ, preimage_univ]
  have hint : ∫ y, F y ∂(ν.map fun x : M ↦ toCn (x : Rn m)) = ∫ x, f x ∂ν := by
    rw [integral_map hto.aemeasurable hF.aestronglyMeasurable]
    exact integral_congr_ae (hνS.mono hFf)
  rw [hreal, hint, ← ENNReal.toReal_inv, ← smul_eq_mul, ← integral_smul_measure] at h
  refine h.congr fun k ↦ ?_
  have hB : Continuous (Pluripotential.bergmanOn Φ k (e k)) :=
    (continuous_finsetSum _ fun i _ ↦
      (Pluripotential.continuous_polyEval (e k i)).norm.pow 2).mul (by fun_prop)
  have hm := integral_map (μ := μ) hto.aemeasurable
    (f := fun z ↦ F z * Pluripotential.bergmanOn Φ k (e k) z) (hF.mul hB).aestronglyMeasurable
  rw [hm, integral_weightedMeasure_eq hμ.continuous]
  refine congrArg₂ (· * ·) (by rw [polyDim_complexification]) (integral_congr_ae ?_)
  filter_upwards [show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae] with x hx
  rw [hFf x hx, diag_eq_sum_sq hμ hK hS hΦ hΦφ (he k) x, Pluripotential.bergmanOn, hΦφ x hx,
    mul_assoc]

end RealSampling
