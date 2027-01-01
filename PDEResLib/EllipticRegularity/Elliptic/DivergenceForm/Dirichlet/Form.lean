import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.WeakInequality
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Zero
import PDEResLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-!
# The bilinear form of an elliptic equation on `H¹₀(Ω)`

The form `∫ ⟪A ∇u, ∇v⟫ + (b·∇u) v` with bounded measurable coefficients is bounded on `H¹₀(Ω)` and
satisfies Gårding's inequality, for every open set `Ω`. It is used for the Dirichlet problem, and
on almost every time slice for the Cauchy–Dirichlet problem.

## Main definitions

* `diffCLM Ω`: the weak differential as a bounded linear map from `H¹₀(Ω)` to `L²(Ω)`.
* `testH1Zero φ`: a test function as an element of `H¹₀(Ω)`.

## Main results

* `exists_dirichletForm`: the form is bounded.
* `garding_dirichletForm`: **Gårding's inequality**.
* `norm_h1Zero_le`: the norm of `H¹₀(Ω)` in terms of `‖u‖₂` and `‖∇u‖₂`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Section 8.2.
-/

open MeasureTheory TopologicalSpace Filter Set Module
open scoped ENNReal Topology Distributions

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E} {b : E → E}
  {lam Lam B : ℝ}

/-- Multilinear maps of one variable as linear maps. -/
private def curryCLM : FrobeniusMultilinear E ℝ 1 →L[ℝ] E →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (FrobeniusMultilinear.continuousLinearEquiv E ℝ 1).toContinuousLinearMap

variable (Ω) in
/-- The weak differential as a bounded linear map from `H¹₀(Ω)` to `L²(Ω)`. -/
def diffCLM : H1Zero volume Ω ℝ →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (volume.restrict (Ω : Set E)) :=
  (curryCLM.compLpL 2 (volume.restrict (Ω : Set E))).comp
    ((WkpSpace.derivLpCLM ℝ volume Ω 2 1 ℝ 1 le_rfl).comp (WkpZero volume Ω 2 1 ℝ).subtypeL)

/-- `diffCLM Ω u` is the weak differential of `u`. -/
theorem coeFn_diffCLM (u : H1Zero volume Ω ℝ) :
    diffCLM Ω u =ᵐ[volume.restrict (Ω : Set E)]
      weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) := by
  have h := ContinuousLinearMap.coeFn_compLp (curryCLM (E := E))
    (WkpSpace.derivLp 1 le_rfl (u : WkpSpace volume Ω 2 1 ℝ))
  refine EventuallyEq.trans h ?_
  filter_upwards [WkpSpace.coeFn_derivLp 1 le_rfl (u : WkpSpace volume Ω 2 1 ℝ)] with x hx
  exact congrArg (curryCLM (E := E)) hx

/-- Elements of `H¹₀(Ω)` are functions in `H¹₀(Ω)`. -/
theorem memWkpZero_coe (u : H1Zero volume Ω ℝ) :
    MemWkpZero volume Ω 2 1 (u : WkpSpace volume Ω 2 1 ℝ) := mem_WkpZero_iff.1 u.property

/-- A test function as an element of `H¹₀(Ω)`. -/
def testH1Zero (φ : 𝓓(Ω, ℝ)) : H1Zero volume Ω ℝ :=
  ⟨testFunctionToWkpSpace volume Ω 2 1 ℝ φ, testFunctionToWkpSpace_mem_WkpZero φ⟩

/-- `testH1Zero φ` is the function `φ`. -/
theorem coeFn_testH1Zero (φ : 𝓓(Ω, ℝ)) :
    (testH1Zero φ : WkpSpace volume Ω 2 1 ℝ) =ᵐ[volume.restrict (Ω : Set E)] φ :=
  coeFn_testFunctionToWkpSpace φ

/-- The weak differential of `testH1Zero φ` is the differential of `φ`. -/
theorem weakFDeriv_testH1Zero (φ : 𝓓(Ω, ℝ)) :
    weakFDeriv volume Ω (testH1Zero φ : WkpSpace volume Ω 2 1 ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fderiv ℝ φ :=
  (weakFDeriv_congr_ae (coeFn_testH1Zero φ)).trans
    (hasWeakFDeriv_of_contDiff (φ.contDiff.of_le (by simp))).weakFDeriv_ae_eq

/-- The norm of `H¹₀(Ω)` is at most `‖u‖₂ + √n ‖∇u‖₂`. -/
theorem norm_h1Zero_le (u : H1Zero volume Ω ℝ) :
    ‖u‖ ≤ (eLpNorm (u : WkpSpace volume Ω 2 1 ℝ) 2 (volume.restrict (Ω : Set E))).toReal +
      √(finrank ℝ E) * (eLpNorm (weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ)) 2
        (volume.restrict (Ω : Set E))).toReal := by
  set ν := volume.restrict (Ω : Set E)
  set w : E → ℝ := ((u : WkpSpace volume Ω 2 1 ℝ) : E → ℝ) with hw
  have hwW : MemWkp volume Ω 2 1 w := (memWkpZero_coe u).memWkp
  have h2 := WkpSpace.norm_le_sum_eLpNorm (u : WkpSpace volume Ω 2 1 ℝ)
  rw [Fin.sum_univ_two] at h2
  refine h2.trans_eq ?_
  rw [eLpNorm_weakFDeriv]
  have h3 : eLpNorm (weakIteratedFDeriv volume Ω 0 w) 2 ν = eLpNorm w 2 ν :=
    eLpNorm_congr_norm_ae (hwW.memLp_weakIteratedFDeriv (Nat.zero_le _)).aestronglyMeasurable
      hwW.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [weakIteratedFDeriv_zero_apply, LinearIsometryEquiv.norm_map])
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Real.sqrt_one, one_mul]
  rw [← h3]

/-- **The form of the equation on `H¹₀(Ω)`**: `B(u, v) = ∫ ⟪A ∇u, ∇v⟫ + (b·∇u) v` is bounded. -/
theorem exists_dirichletForm (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) :
    ∃ a : H1Zero volume Ω ℝ →L[ℝ] H1Zero volume Ω ℝ →L[ℝ] ℝ, ∀ u v : H1Zero volume Ω ℝ, a u v =
      ∫ x in Ω, (weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x
          (A x (weakGrad Ω (u : WkpSpace volume Ω 2 1 ℝ) x)) +
        (v : WkpSpace volume Ω 2 1 ℝ) x *
          weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x (b x)) := by
  set ν := volume.restrict (Ω : Set E)
  have hAL : MemLp A ∞ ν := memLp_top_of_bound hA.aestronglyMeasurable Lam hA.upper
  have hbL : MemLp b ∞ ν := memLp_top_of_bound hb B hB
  set R : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  -- multiplication by the coefficients
  set MA := ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL ν ∞ 2 2 (hAL.toLp A)).comp
    ((R.compLpL 2 ν).comp (diffCLM Ω)) with hMA
  set Mb := ((ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ).holderL ν ∞ 2 2
    (hbL.toLp b)).comp (diffCLM Ω) with hMb
  have hMA' (u : H1Zero volume Ω ℝ) : MA u =ᵐ[ν]
      fun x ↦ A x (weakGrad Ω (u : WkpSpace volume Ω 2 1 ℝ) x) := by
    refine (ContinuousLinearMap.coeFn_holder _ _ _).trans ?_
    filter_upwards [hAL.coeFn_toLp, ContinuousLinearMap.coeFn_compLp R (diffCLM Ω u),
      coeFn_diffCLM u] with x h1 h2 h3
    have h4 : (R.compLpL 2 ν (diffCLM Ω u)) x = weakGrad Ω (u : WkpSpace volume Ω 2 1 ℝ) x :=
      h2.trans (congrArg R h3)
    rw [h1]
    exact congrArg (A x) h4
  have hMb' (u : H1Zero volume Ω ℝ) : Mb u =ᵐ[ν]
      fun x ↦ weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x (b x) := by
    refine (ContinuousLinearMap.coeFn_holder _ _ _).trans ?_
    filter_upwards [hbL.coeFn_toLp, coeFn_diffCLM u] with x h1 h2
    exact congrArg₂ (fun (a : E) (c : E →L[ℝ] ℝ) ↦ c a) h1 h2
  set P : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  set Q : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  set a₁ := (((P.lpPairing ν 2 2).comp MA).flip.comp (diffCLM Ω)).flip
  set a₂ := (((Q.lpPairing ν 2 2).comp Mb).flip.comp (HkZero.toLpCLM ℝ volume Ω 1 ℝ)).flip
  refine ⟨a₁ + a₂, fun u v ↦ ?_⟩
  have h1 : a₁ u v = ∫ x, weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x
      (A x (weakGrad Ω (u : WkpSpace volume Ω 2 1 ℝ) x)) ∂ν := by
    refine (P.lpPairing_eq_integral _ _).trans (integral_congr_ae ?_)
    filter_upwards [hMA' u, coeFn_diffCLM v] with x h2 h3
    exact congrArg₂ (fun (a : E) (c : E →L[ℝ] ℝ) ↦ c a) h2 h3
  have h2 : a₂ u v = ∫ x, (v : WkpSpace volume Ω 2 1 ℝ) x *
      weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x (b x) ∂ν := by
    refine (Q.lpPairing_eq_integral _ _).trans (integral_congr_ae ?_)
    filter_upwards [hMb' u] with x h3
    exact (congrArg (· * (v : WkpSpace volume Ω 2 1 ℝ) x) h3).trans (mul_comm _ _)
  have hu := (memWkpZero_coe u).memWkp
  have hv := (memWkpZero_coe v).memWkp
  have h3 : Integrable (fun x ↦ weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x
      (A x (weakGrad Ω (u : WkpSpace volume Ω 2 1 ℝ) x))) ν :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1
      (hv.memLp_weakFDeriv le_rfl) (hA.memLp_flux hu))
  have h4 : Integrable (fun x ↦ (v : WkpSpace volume Ω 2 1 ℝ) x *
      weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x (b x)) ν :=
    hv.memLp.integrable_mul (memLp_drift hb hB hu)
  rw [add_apply, add_apply, h1, h2, integral_add h3 h4]

/-- **Gårding's inequality** for the form of the equation. -/
theorem garding_dirichletForm (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (u : H1Zero volume Ω ℝ) :
    min (lam / 2) 1 / (2 * (1 + finrank ℝ E)) * ‖u‖ ^ 2 ≤
      (∫ x in Ω, (weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x
          (A x (weakGrad Ω (u : WkpSpace volume Ω 2 1 ℝ) x)) +
        (u : WkpSpace volume Ω 2 1 ℝ) x *
          weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x (b x))) +
        (B ^ 2 / (2 * lam) + 1) * ‖HkZero.toLpCLM ℝ volume Ω 1 ℝ u‖ ^ 2 := by
  have hlam := hA.lam_pos
  set ν := volume.restrict (Ω : Set E)
  set w : E → ℝ := ((u : WkpSpace volume Ω 2 1 ℝ) : E → ℝ) with hw
  have hwW : MemWkp volume Ω 2 1 w := (memWkpZero_coe u).memWkp
  have hDL := hwW.memLp_weakFDeriv le_rfl
  have hI1 : Integrable (fun x ↦ ‖weakFDeriv volume Ω w x‖ ^ 2) ν :=
    hDL.integrable_norm_pow two_ne_zero
  have hI2 : Integrable (fun x ↦ w x ^ 2) ν := hwW.memLp.integrable_sq
  -- the norms as integrals
  have hN0 : ‖HkZero.toLpCLM ℝ volume Ω 1 ℝ u‖ ^ 2 = ∫ x, w x ^ 2 ∂ν := by
    rw [L2Convergence.integral_sq_eq_sq_toReal_eLpNorm_two hwW.memLp, HkZero.toLpCLM_apply,
      Lp.norm_def]
  have hN : ‖u‖ ^ 2 ≤ 2 * (1 + finrank ℝ E) *
      ((∫ x, w x ^ 2 ∂ν) + ∫ x, ‖weakFDeriv volume Ω w x‖ ^ 2 ∂ν) := by
    have h1 : ‖u‖ ≤ (eLpNorm w 2 ν).toReal +
        √(finrank ℝ E) * (eLpNorm (weakFDeriv volume Ω w) 2 ν).toReal := norm_h1Zero_le u
    rw [L2Convergence.integral_sq_eq_sq_toReal_eLpNorm_two hwW.memLp,
      L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two hDL]
    set p := (eLpNorm w 2 ν).toReal
    set s := (eLpNorm (weakFDeriv volume Ω w) 2 ν).toReal
    have hn : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
    have h4 : √(finrank ℝ E : ℝ) ^ 2 = finrank ℝ E := Real.sq_sqrt hn
    have h5 : ‖u‖ ^ 2 ≤ (p + √(finrank ℝ E) * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h6 : 0 ≤ (finrank ℝ E : ℝ) * p ^ 2 := by positivity
    calc ‖u‖ ^ 2 ≤ (p + √(finrank ℝ E) * s) ^ 2 := h5
      _ ≤ 2 * p ^ 2 + 2 * (√(finrank ℝ E) ^ 2 * s ^ 2) := by
          linarith [sq_nonneg (p - √(finrank ℝ E) * s)]
      _ ≤ _ := by
          rw [h4]
          linarith [sq_nonneg s]
  -- the pointwise inequality
  have hlow : (lam / 2) * (∫ x, ‖weakFDeriv volume Ω w x‖ ^ 2 ∂ν) -
      B ^ 2 / (2 * lam) * ∫ x, w x ^ 2 ∂ν ≤
      ∫ x, (weakFDeriv volume Ω w x (A x (weakGrad Ω w x)) +
        w x * weakFDeriv volume Ω w x (b x)) ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hI1.const_mul _) (hI2.const_mul _)]
    refine integral_mono_ae ((hI1.const_mul _).sub (hI2.const_mul _))
      ((memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hDL
        (hA.memLp_flux hwW))).add (hwW.memLp.integrable_mul (memLp_drift hb hB hwW))) ?_
    filter_upwards [hA.lower, hB] with x h1 h2
    have h3 := h1 (weakGrad Ω w x)
    rw [real_inner_comm, inner_weakGrad, norm_weakGrad] at h3
    set G := ‖weakFDeriv volume Ω w x‖
    have hG : 0 ≤ G := norm_nonneg _
    have h4 : |w x * weakFDeriv volume Ω w x (b x)| ≤ |w x| * (G * B) := by
      rw [abs_mul]
      gcongr
      refine (Real.norm_eq_abs _).symm.trans_le (((weakFDeriv volume Ω w x).le_opNorm _).trans ?_)
      gcongr
    have h5 : |w x| * (G * B) ≤ lam / 2 * G ^ 2 + B ^ 2 / (2 * lam) * w x ^ 2 := by
      have h6 : 0 ≤ (lam * G - B * |w x|) ^ 2 / (2 * lam) := by positivity
      have h7 : (lam * G - B * |w x|) ^ 2 / (2 * lam) =
          lam / 2 * G ^ 2 + B ^ 2 / (2 * lam) * w x ^ 2 - |w x| * (G * B) := by
        rw [← sq_abs (w x)]
        field_simp
        ring
      linarith
    have h8 := (abs_le.1 h4).1
    change lam / 2 * G ^ 2 - B ^ 2 / (2 * lam) * w x ^ 2 ≤ _
    linarith
  rw [hN0]
  set X := ∫ x, w x ^ 2 ∂ν
  set Y := ∫ x, ‖weakFDeriv volume Ω w x‖ ^ 2 ∂ν
  have hX : 0 ≤ X := integral_nonneg fun x ↦ by positivity
  have hY : 0 ≤ Y := integral_nonneg fun x ↦ by positivity
  set m := min (lam / 2) 1
  have hm : 0 < m := lt_min (by positivity) one_pos
  have hn : (0 : ℝ) < 2 * (1 + finrank ℝ E) := by positivity
  have h1 : m / (2 * (1 + finrank ℝ E)) * ‖u‖ ^ 2 ≤ m * (X + Y) := by
    calc _ ≤ m / (2 * (1 + finrank ℝ E)) * (2 * (1 + finrank ℝ E) * (X + Y)) := by gcongr
      _ = _ := by field_simp
  have h2 : m * X ≤ X := mul_le_of_le_one_left hX (min_le_right _ _)
  have h3 : m * Y ≤ lam / 2 * Y := mul_le_mul_of_nonneg_right (min_le_left _ _) hY
  linarith

end EllipticRegularity
