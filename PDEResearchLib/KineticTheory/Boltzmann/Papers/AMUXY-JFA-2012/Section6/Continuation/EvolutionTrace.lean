import PDEResearchLib.Toolkit.PDE.LinearEvolution.Duality.EnergyEstimate
import PDEResearchLib.Toolkit.PDE.WeakSolutions.TestedWeakForm

/-!
# Time traces in the weak evolution equation

A weak solution of the framework equation on `(0, T)` has a trace: for every test vector `w`, the
scalar function `t ↦ ⟨u(t), w⟩` is a time primitive of the dual-valued derivative
`F(t) − b(t)(u(t), ·) − σ(·, u(t))`, with initial value `⟨u₀, w⟩`. This file extracts the trace by
testing with separated functions `θ(t) w` and fixes one full-measure set of trace times for all test
vectors, which is the starting point of the continuation argument.

## Main results

* `weakSolutionDeriv`: the dual-valued time derivative of the trace.
* `weakSolution_tensor_test`: the weak equation on separated tests.
* `ae_eq_weakSolutionTrace_primitive`: the trace as a time primitive.
* `integral_tracePrimitive_endpoint`: the endpoint formula for primitives.
-/

open Filter MeasureTheory PDEResLib Set TopologicalSpace TimeDependent
open scoped RealInnerProductSpace

noncomputable section

namespace PDEResLib.LinearEvolutionData

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : LinearEvolutionData V W H)

/-- The derivative of the energy trace, in the dual of the test space. -/
def weakSolutionDeriv (F : ℝ → StrongDual ℝ W) (u : ℝ → W) (t : ℝ) : StrongDual ℝ V :=
  (F t).comp P.incVW + P.skewForm.flip (P.incWH (u t)) - P.gardingForm t (u t)

variable {F : ℝ → StrongDual ℝ W} {u : ℝ → W} {u₀ : H}

/-- A time `L²` field of operators applied to a time `L²` field is integrable. -/
theorem integrable_clm_apply_of_memLp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℝ} {A : ℝ → E →L[ℝ] F} {f : ℝ → E}
    (hA : MemLp A 2 μ) (hf : MemLp f 2 μ) : Integrable (fun t => A t (f t)) μ := by
  have hNorm : Integrable (fun t => ‖A t‖ * ‖f t‖) μ := hA.norm.integrable_mul hf.norm
  have hM : AEStronglyMeasurable (fun t => A t (f t)) μ :=
    Continuous.comp_aestronglyMeasurable₂
      (g := fun (a : E →L[ℝ] F) (f : E) => a f)
      (continuous_fst.clm_apply continuous_snd) hA.1 hf.1
  exact hNorm.mono' hM (ae_of_all _ fun t => (A t).le_opNorm (f t))

/-- The dual-valued trace derivative is integrable on `(0, T)`. -/
theorem integrable_weakSolutionDeriv (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ) :
    IntegrableOn (P.weakSolutionDeriv F u) (Ioo 0 P.T) := by
  let L : StrongDual ℝ W →L[ℝ] StrongDual ℝ V := (ContinuousLinearMap.compL ℝ V W ℝ).flip P.incVW
  have h₁ : MemLp (fun t => (F t).comp P.incVW) 2 P.μ := L.comp_memLp' hF
  have h₂ : MemLp (fun t => P.skewForm.flip (P.incWH (u t))) 2 P.μ :=
    (P.skewForm.flip.comp P.incWH).comp_memLp' hu
  have hB : Integrable (fun t => P.gardingForm t (u t)) P.μ :=
    integrable_clm_apply_of_memLp P.memLp_gardingForm hu
  exact ((h₁.integrable one_le_two).add (h₂.integrable one_le_two)).sub hB

/-- Test the weak equation against a scalar time function times a fixed
test vector to read off one scalar component of the evolution trace. -/
theorem weakSolution_tensor_test (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ)
    (h : P.IsWeakSolution u₀ F u) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (hηT : ∀ t, P.T ≤ t → η t = 0) (v : V) :
    -∫ t in Ioo 0 P.T, P.gelfand.j (P.incWH (u t)) v * deriv η t =
      η 0 * P.gelfand.j u₀ v + ∫ t in Ioo 0 P.T, P.weakSolutionDeriv F u t v * η t := by
  let q (t : ℝ) := P.gelfand.j (P.incWH (u t)) v
  let w (t : ℝ) := P.weakSolutionDeriv F u t v
  let f (t : ℝ) := F t (P.incVW v)
  have hηd := (contDiff_one_iff_deriv.1 hη).1
  have htest : (fun t => η t • v) ∈ backwardTests V P.T :=
    ⟨hη.smul contDiff_const, fun t ht => by simp [hηT t ht]⟩
  have e := h _ htest
  have hd (t : ℝ) : deriv (fun t => η t • v) t = deriv η t • v :=
    ((hηd t).hasDerivAt.smul_const v).deriv
  have hqi : IntegrableOn (fun t => q t * deriv η t) (Ioo 0 P.T) :=
    IntegrableOn.mul_continuousOn_of_subset
      ((((P.gelfand.j.comp P.incWH).comp_memLp' hu).integrable
        one_le_two).apply_continuousLinearMap v)
      (contDiff_one_iff_deriv.1 hη).2.continuousOn measurableSet_Ioo isCompact_Icc
        Ioo_subset_Icc_self
  have hwi : IntegrableOn (fun t => w t * η t) (Ioo 0 P.T) :=
    IntegrableOn.mul_continuousOn_of_subset
      ((P.integrable_weakSolutionDeriv hF hu).apply_continuousLinearMap v)
      hη.continuous.continuousOn measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have hfi : IntegrableOn (fun t => f t * η t) (Ioo 0 P.T) :=
    IntegrableOn.mul_continuousOn_of_subset
      ((hF.integrable one_le_two).apply_continuousLinearMap (P.incVW v))
      hη.continuous.continuousOn measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have hLeft : (∫ t in Ioo 0 P.T, (-⟪P.incWH (u t), P.ι (deriv (fun t => η t • v) t)⟫ -
      P.skewForm (η t • v) (P.incWH (u t)) + P.gardingForm t (u t) (η t • v))) =
      ∫ t in Ioo 0 P.T, f t * η t - q t * deriv η t - w t * η t := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hd, f, q, w, weakSolutionDeriv, GelfandTriple.j_apply, gelfand_ι,
      map_smul, inner_smul_right, smul_apply, smul_eq_mul, sub_apply, add_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
    ring
  have hRight : P.dataFunctional u₀ F (fun t => η t • v) =
      η 0 * P.gelfand.j u₀ v + ∫ t in Ioo 0 P.T, f t * η t := by
    simp only [dataFunctional, GelfandTriple.j_apply, gelfand_ι, map_smul, inner_smul_right,
      smul_eq_mul, f]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
  have hSplit : (∫ t in Ioo 0 P.T, f t * η t - q t * deriv η t - w t * η t) =
      (∫ t in Ioo 0 P.T, f t * η t) - (∫ t in Ioo 0 P.T, q t * deriv η t) -
        ∫ t in Ioo 0 P.T, w t * η t :=
    (integral_sub (hfi.sub hqi) hwi).trans
      (congrArg (· - ∫ t in Ioo 0 P.T, w t * η t) (integral_sub hfi hqi))
  rw [hLeft, hRight, hSplit] at e
  linarith

/-- The weak equation on a finite interval supplies a common trace time
for every test in the evolution test space. The trace is the dual-valued
time primitive with the prescribed initial value. -/
theorem ae_eq_weakSolutionTrace_primitive (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ)
    (h : P.IsWeakSolution u₀ F u) :
    ∀ᵐ t ∂P.μ, P.gelfand.j (P.incWH (u t)) =
      P.gelfand.j u₀ + ∫ s in 0..t, P.weakSolutionDeriv F u s := by
  let q (t : ℝ) := P.gelfand.j (P.incWH (u t))
  let w := P.weakSolutionDeriv F u
  let J := InnerProductSpace.toDual ℝ V
  let R := J.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hq : IntegrableOn q (Ioo 0 P.T) :=
    ((P.gelfand.j.comp P.incWH).comp_memLp' hu).integrable one_le_two
  have hw := P.integrable_weakSolutionDeriv hF hu
  have hpair (l : StrongDual ℝ V) (v : V) : ⟪R l, v⟫ = l v := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
    exact congrArg (fun l : StrongDual ℝ V => l v) (J.apply_symm_apply l)
  have ht := ae_eq_add_intervalIntegral_of_forall_weak_initial
    (S := (univ : Set V)) (by simp) (R.integrable_comp hq) (R.integrable_comp hw)
    (q₀ := R (P.gelfand.j u₀)) (fun v _ η hη hηT => by
      simpa only [hpair, q, w] using
        P.weakSolution_tensor_test hF hu h (hη.of_le (by simp)) hηT v)
  filter_upwards [ht, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hwI : IntervalIntegrable w volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le htI.1.le).mpr
      (hw.mono_set (Ioo_subset_Ioo_right htI.2.le))
  rw [R.intervalIntegral_comp_comm hwI, ← map_add] at ht
  exact J.symm.injective ht

/-- Testing a dual-valued time primitive up to any time in the closed interval
gives its initial pairing minus its pairing at the upper endpoint. -/
theorem integral_tracePrimitive_endpoint
    {u : ℝ → W} {F : ℝ → StrongDual ℝ W} {q₀ : StrongDual ℝ V}
    (hw : IntegrableOn (P.weakSolutionDeriv F u) (Ioo 0 P.T))
    (hPrim : ∀ᵐ τ ∂P.μ, P.gelfand.j (P.incWH (u τ)) =
      q₀ + ∫ σ in 0..τ, P.weakSolutionDeriv F u σ)
    {t : ℝ} (ht : t ∈ Icc 0 P.T) {η : ℝ → V} (hη : ContDiff ℝ 1 η) :
    (∫ τ in 0..t, P.adjointDual η τ (u τ) - F τ (P.incVW (η τ))) =
      q₀ (η 0) - (q₀ + ∫ τ in 0..t, P.weakSolutionDeriv F u τ) (η t) := by
  let w := P.weakSolutionDeriv F u
  let J (t : ℝ) := q₀ + ∫ s in 0..t, w s
  let B : StrongDual ℝ V →L[ℝ] V →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ).flip
  have hw' : IntegrableOn w (Icc 0 P.T) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact hw
  have hI (r : ℝ) (hr : r ∈ Icc 0 P.T) : IntervalIntegrable w volume 0 r :=
    (hw'.mono_set (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable
  have hJ (r : ℝ) (hr : r ∈ Icc 0 P.T) (s : ℝ) (hs : s ∈ Icc 0 P.T) :
      J s - J r = ∫ τ in r..s, w τ := by
    unfold J
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (hI s hs) (hI r hr)]
  obtain ⟨hηd, hηc⟩ := contDiff_one_iff_deriv.1 hη
  have hi : IntegrableOn (deriv η) (Ioo 0 P.T) :=
    (hηc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hηP (r : ℝ) (_ : r ∈ Icc 0 P.T) (s : ℝ) (_ : s ∈ Icc 0 P.T) :
      η s - η r = ∫ τ in r..s, deriv η τ :=
    (intervalIntegral.integral_deriv_eq_sub (fun _ _ => hηd _) (hηc.intervalIntegrable _ _)).symm
  have hEq := integral_eq_sub_of_bilinear B hw hi hJ hηP (left_mem_Icc.2 P.T_pos.le) ht
  have he : (∫ τ in 0..t, P.adjointDual η τ (u τ) - F τ (P.incVW (η τ))) =
      -(∫ τ in 0..t, B (w τ) (η τ) + B (J τ) (deriv η τ)) := by
    rw [intervalIntegral_eq_setIntegral_Ioo ht.1, intervalIntegral_eq_setIntegral_Ioo ht.1,
      ← integral_neg]
    apply integral_congr_ae
    have hsub : volume.restrict (Ioo 0 t) ≤ P.μ :=
      Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
    filter_upwards [ae_mono hsub hPrim] with τ hτ
    change _ = -(w τ (η τ) + J τ (deriv η τ))
    rw [← show P.gelfand.j (P.incWH (u τ)) = J τ from hτ, adjointDual_apply]
    simp only [w, weakSolutionDeriv, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, GelfandTriple.j_apply, gelfand_ι]
    ring
  rw [he, hEq]
  change -(J t (η t) - J 0 (η 0)) = _
  rw [neg_sub]
  simp only [J, intervalIntegral.integral_same, add_zero]
  rfl

end PDEResLib.LinearEvolutionData
