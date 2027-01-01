import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Dirichlet.Form
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Equation.Translation
import PDEResLib.Galerkin.Parabolic.Form
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The time-dependent form of a parabolic equation

The equation `∂ₜu − ∇·(A ∇u) + b·∇u = 0` on `(T₀, T₁) × Ω` with zero boundary values is an evolution
equation for the Gelfand triple `H¹₀(Ω) ⊂ L²(Ω) ⊂ H⁻¹(Ω)`.

## Main definitions

* `h1Triple Ω`: the Gelfand triple `H¹₀(Ω) ⊂ L²(Ω)`.

## Main results

* `IsEllipticCoeff.exists_stronglyMeasurable`: the coefficients are a.e. equal to coefficients
  that are measurable and elliptic at every point.
* `exists_parabolicForm`: the form `∫ ⟪A(t) ∇u, ∇v⟫ + (b(t)·∇u) v` satisfies the assumptions of the
  abstract existence theorem.

## References

* L. C. Evans, *Partial Differential Equations*, American Mathematical Society, 2010, Section 7.1.
-/

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal Topology Distributions

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- Test functions are dense in `L²(Ω)`. -/
private theorem denseRange_toLpCLM (Ω : Opens E) :
    DenseRange (HkZero.toLpCLM ℝ volume Ω 1 ℝ) := by
  set ν := volume.restrict (Ω : Set E)
  have h :
      (LinearMap.range (HkZero.toLpCLM ℝ volume Ω 1 ℝ).toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro f hf
    refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_memLp_restrict (Lp.memLp f) one_le_two) fun g hg hgc hgΩ ↦ ?_
    set φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgΩ⟩
    have h1 := (Submodule.mem_orthogonal _ _).1 hf _ (LinearMap.mem_range_self _ (testH1Zero φ))
    rw [L2.inner_def] at h1
    have h2 : ∀ x ∉ (Ω : Set E), g x • (f : E → ℝ) x = 0 := fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgΩ h), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h2, ← h1]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_testH1Zero φ] with x hx
    have h3 : (HkZero.toLpCLM ℝ volume Ω 1 ℝ (testH1Zero φ) : E → ℝ) x = g x := hx
    change _ = inner ℝ ((HkZero.toLpCLM ℝ volume Ω 1 ℝ (testH1Zero φ) : E → ℝ) x) _
    rw [h3]
    simp [mul_comm]
  have h2 := (Submodule.dense_iff_topologicalClosure_eq_top).2 h
  rwa [LinearMap.coe_range] at h2

/-- **The Gelfand triple** `H¹₀(Ω) ⊂ L²(Ω)`. -/
def h1Triple (Ω : Opens E) :
    GelfandTriple (H1Zero volume Ω ℝ) (Lp ℝ 2 (volume.restrict (Ω : Set E))) where
  ι := HkZero.toLpCLM ℝ volume Ω 1 ℝ
  injective u v h := Subtype.ext (WkpSpace.ext (by simpa only [HkZero.toLpCLM_apply] using h))
  denseRange := denseRange_toLpCLM Ω

/-- Coefficients that are elliptic at every point. -/
theorem IsEllipticCoeff.of_forall {Q : Opens (ℝ × E)} {lam Lam B : ℝ} {A : ℝ × E → E →L[ℝ] E}
    {b : ℝ × E → E} (hlam : 0 < lam) (hA : StronglyMeasurable A) (hb : StronglyMeasurable b)
    (hlow : ∀ z ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) (hup : ∀ z, ‖A z‖ ≤ Lam)
    (hB : ∀ z, ‖b z‖ ≤ B) : IsEllipticCoeff Q lam Lam B A b :=
  ⟨hlam, hA.aestronglyMeasurable, .of_forall hlow, .of_forall hup, hb.aestronglyMeasurable,
    .of_forall hB, (norm_nonneg _).trans (hB (0, 0))⟩

/-- **Regularization of the coefficients**: elliptic coefficients are a.e. equal to coefficients
that are strongly measurable and elliptic at every point. -/
theorem IsEllipticCoeff.exists_stronglyMeasurable {Q : Opens (ℝ × E)} {lam Lam B : ℝ}
    {A : ℝ × E → E →L[ℝ] E} {b : ℝ × E → E} (h : IsEllipticCoeff Q lam Lam B A b) :
    ∃ (A' : ℝ × E → E →L[ℝ] E) (b' : ℝ × E → E), StronglyMeasurable A' ∧ StronglyMeasurable b' ∧
      (∀ z ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A' z ξ) ξ) ∧ (∀ z, ‖A' z‖ ≤ max lam Lam) ∧
      (∀ z, ‖b' z‖ ≤ B) ∧ A =ᵐ[volume.restrict Q] A' ∧ b =ᵐ[volume.restrict Q] b' := by
  classical
  have hlam := h.lam_pos
  set A₀ := h.aestronglyMeasurable.mk A
  set b₀ := h.aestronglyMeasurable_drift.mk b
  have hA₀ : StronglyMeasurable A₀ := h.aestronglyMeasurable.stronglyMeasurable_mk
  have hb₀ : StronglyMeasurable b₀ := h.aestronglyMeasurable_drift.stronglyMeasurable_mk
  set K : Set (E →L[ℝ] E) := {T | (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (T ξ) ξ) ∧ ‖T‖ ≤ Lam} with hK
  have hKc : IsClosed K := by
    have h1 (ξ : E) : IsClosed {T : E →L[ℝ] E | lam * ‖ξ‖ ^ 2 ≤ inner ℝ (T ξ) ξ} :=
      isClosed_le continuous_const
        ((ContinuousLinearMap.apply ℝ E ξ).continuous.inner continuous_const)
    have h2 : IsClosed {T : E →L[ℝ] E | ‖T‖ ≤ Lam} := isClosed_le continuous_norm continuous_const
    have h3 := (isClosed_iInter h1).inter h2
    rwa [← ofPred_forall] at h3
  have hmA : MeasurableSet (A₀ ⁻¹' K) := by
    borelize (E →L[ℝ] E)
    exact hA₀.measurable hKc.measurableSet
  have hmb : MeasurableSet {z : ℝ × E | ‖b₀ z‖ ≤ B} :=
    (hb₀.norm.measurable : Measurable fun z ↦ ‖b₀ z‖) measurableSet_Iic
  refine ⟨(A₀ ⁻¹' K).piecewise A₀ fun _ ↦ lam • ContinuousLinearMap.id ℝ E,
    {z : ℝ × E | ‖b₀ z‖ ≤ B}.piecewise b₀ 0, hA₀.piecewise hmA stronglyMeasurable_const,
    hb₀.piecewise hmb stronglyMeasurable_zero, fun z ξ ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, ?_, ?_⟩
  · by_cases hz : z ∈ A₀ ⁻¹' K
    · rw [piecewise_eq_of_mem _ _ _ hz]
      exact hz.1 ξ
    · rw [piecewise_eq_of_notMem _ _ _ hz]
      simp [real_inner_smul_left]
  · by_cases hz : z ∈ A₀ ⁻¹' K
    · rw [piecewise_eq_of_mem _ _ _ hz]
      exact hz.2.trans (le_max_right _ _)
    · rw [piecewise_eq_of_notMem _ _ _ hz, norm_smul, Real.norm_of_nonneg hlam.le]
      exact (mul_le_of_le_one_right hlam.le ContinuousLinearMap.norm_id_le).trans (le_max_left _ _)
  · by_cases hz : z ∈ {z : ℝ × E | ‖b₀ z‖ ≤ B}
    · rw [piecewise_eq_of_mem _ _ _ hz]
      exact hz
    · rw [piecewise_eq_of_notMem _ _ _ hz]
      simpa using h.bound_nonneg
  · filter_upwards [h.aestronglyMeasurable.ae_eq_mk, h.lower, h.upper] with z h1 h2 h3
    have hz : z ∈ A₀ ⁻¹' K := by
      rw [mem_preimage, show A₀ z = A z from h1.symm]
      exact ⟨h2, h3⟩
    rw [piecewise_eq_of_mem _ _ _ hz]
    exact h1
  · filter_upwards [h.aestronglyMeasurable_drift.ae_eq_mk, h.drift_le] with z h1 h2
    have hz : z ∈ {z : ℝ × E | ‖b₀ z‖ ≤ B} := by
      change ‖b₀ z‖ ≤ B
      rwa [show b₀ z = b z from h1.symm]
    rw [piecewise_eq_of_mem _ _ _ hz]
    exact h1

/-- The `L²` norm of a function with `‖g‖ ≤ c ‖f‖`. -/
private theorem toReal_eLpNorm_le_mul {X G₁ G₂ : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup G₁] [NormedAddCommGroup G₂] {f : X → G₁} {g : X → G₂} {c : ℝ}
    (hf : MemLp f 2 ν) (hg : AEStronglyMeasurable g ν) (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂ν, ‖g x‖ ≤ c * ‖f x‖) :
    (eLpNorm g 2 ν).toReal ≤ c * (eLpNorm f 2 ν).toReal := by
  have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hg h 2
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h2

/-- **The time-dependent form** of `−∇·(A ∇u) + b·∇u` on `H¹₀(Ω)`, for coefficients that are
elliptic at every point: it is measurable in time, bounded, and satisfies Gårding's inequality. -/
theorem exists_parabolicForm {lam Lam B : ℝ} (hlam : 0 < lam) {A : ℝ × E → E →L[ℝ] E}
    {b : ℝ × E → E} (hA : StronglyMeasurable A) (hb : StronglyMeasurable b)
    (hlow : ∀ z ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ) (hup : ∀ z, ‖A z‖ ≤ Lam)
    (hB : ∀ z, ‖b z‖ ≤ B) (Ω : Opens E) :
    ∃ (a : ℝ → H1Zero volume Ω ℝ →L[ℝ] H1Zero volume Ω ℝ →L[ℝ] ℝ) (M θ γ : ℝ),
      AbstractGalerkin.ParabolicForm (h1Triple Ω) a M θ γ ∧
      ∀ t (u v : H1Zero volume Ω ℝ), a t u v =
        ∫ x in Ω, (weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x
            (A (t, x) (gradOf (weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x))) +
          (v : WkpSpace volume Ω 2 1 ℝ) x *
            weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x (b (t, x))) := by
  have hell (t : ℝ) : EllipticRegularity.IsEllipticCoeff Ω lam Lam fun x ↦ A (t, x) :=
    ⟨hlam, (hA.comp_measurable measurable_prodMk_left).aestronglyMeasurable,
      .of_forall fun x ↦ hlow _, .of_forall fun x ↦ hup _⟩
  have hbt (t : ℝ) : AEStronglyMeasurable (fun x ↦ b (t, x)) (volume.restrict (Ω : Set E)) :=
    (hb.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hBt (t : ℝ) : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b (t, x)‖ ≤ B := .of_forall fun x ↦ hB _
  choose a ha using fun t ↦ exists_dirichletForm (hell t) (hbt t) (hBt t)
  set ν := volume.restrict (Ω : Set E)
  have hDN (u : H1Zero volume Ω ℝ) :
      (eLpNorm (weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ)) 2 ν).toReal ≤
        ‖diffCLM Ω‖ * ‖u‖ := by
    rw [← eLpNorm_congr_ae (coeFn_diffCLM u), ← Lp.norm_def]
    exact (diffCLM Ω).le_opNorm u
  have hN (u : H1Zero volume Ω ℝ) :
      (eLpNorm (u : WkpSpace volume Ω 2 1 ℝ) 2 ν).toReal ≤ ‖u‖ := by
    rw [WkpSpace.coeFn_def, ← Lp.norm_def]
    exact WkpSpace.norm_toLp_le _
  refine ⟨a, ‖diffCLM Ω‖ * (Lam * ‖diffCLM Ω‖) + B * ‖diffCLM Ω‖,
    min (lam / 2) 1 / (2 * (1 + Module.finrank ℝ E)), B ^ 2 / (2 * lam) + 1, ⟨fun u v ↦ ?_,
    fun t u v ↦ ?_, fun t v ↦ ?_, ?_⟩, ha⟩
  · -- measurability in time
    simp only [ha]
    have hF : StronglyMeasurable fun z : ℝ × E ↦ diffCLM Ω v z.2 (A z (gradOf (diffCLM Ω u z.2))) +
        (v : WkpSpace volume Ω 2 1 ℝ) z.2 * diffCLM Ω u z.2 (b z) := by
      have h1 (w : H1Zero volume Ω ℝ) : StronglyMeasurable fun z : ℝ × E ↦ diffCLM Ω w z.2 :=
        (Lp.stronglyMeasurable _).comp_measurable measurable_snd
      have h2 : StronglyMeasurable fun z : ℝ × E ↦ (v : WkpSpace volume Ω 2 1 ℝ) z.2 :=
        (Lp.stronglyMeasurable (v : WkpSpace volume Ω 2 1 ℝ).toLp).comp_measurable measurable_snd
      have h3 : StronglyMeasurable fun z : ℝ × E ↦ gradOf (diffCLM Ω u z.2) :=
        (InnerProductSpace.toDual ℝ E).symm.continuous.comp_stronglyMeasurable (h1 u)
      have h4 := isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable (hA.prodMk h3)
      have h5 := isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable ((h1 v).prodMk h4)
      have h6 := isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable ((h1 u).prodMk hb)
      exact h5.add (h2.mul h6)
    convert (hF.integral_prod_right' (ν := ν)).measurable using 2 with t
    refine integral_congr_ae ?_
    filter_upwards [coeFn_diffCLM v, coeFn_diffCLM u] with x h1 h2
    rw [h1, h2]
    rfl
  · -- the bound
    have hu := (memWkpZero_coe u).memWkp
    have hv := (memWkpZero_coe v).memWkp
    have hDu := hu.memLp_weakFDeriv le_rfl
    have hDv := hv.memLp_weakFDeriv le_rfl
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, 0))
    have hL0 : 0 ≤ Lam := (norm_nonneg _).trans (hup (0, 0))
    have h1 := (hell t).memLp_flux hu
    have h2 := memLp_drift (hbt t) (hBt t) hu
    have n1 : (eLpNorm (fun x ↦ A (t, x) (weakGrad Ω (u : WkpSpace volume Ω 2 1 ℝ) x)) 2 ν).toReal ≤
        Lam * (‖diffCLM Ω‖ * ‖u‖) := by
      refine (toReal_eLpNorm_le_mul hDu h1.aestronglyMeasurable hL0 (.of_forall fun x ↦ ?_)).trans
        (mul_le_mul_of_nonneg_left (hDN u) hL0)
      rw [← norm_weakGrad]
      exact (A (t, x)).le_of_opNorm_le (hup _) _
    have n2 : (eLpNorm (fun x ↦ weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x (b (t, x))) 2
        ν).toReal ≤ B * (‖diffCLM Ω‖ * ‖u‖) := by
      refine (toReal_eLpNorm_le_mul hDu h2.aestronglyMeasurable hB0 (.of_forall fun x ↦ ?_)).trans
        (mul_le_mul_of_nonneg_left (hDN u) hB0)
      rw [mul_comm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
    have k1 := abs_integral_bilin_le (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))
      ContinuousLinearMap.norm_id_le hDv h1
    have k2 := abs_integral_bilin_le (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hv.memLp h2
    rw [ha]
    have i1 : Integrable (fun x ↦ weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x
        (A (t, x) (weakGrad Ω (u : WkpSpace volume Ω 2 1 ℝ) x))) ν :=
      memLp_one_iff_integrable.1
        ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hDv h1)
    refine (congrArg abs (integral_add i1 (hv.memLp.integrable_mul h2))).trans_le
      ((abs_add_le _ _).trans ?_)
    calc _ ≤ ‖diffCLM Ω‖ * ‖v‖ * (Lam * (‖diffCLM Ω‖ * ‖u‖)) +
          ‖v‖ * (B * (‖diffCLM Ω‖ * ‖u‖)) := by
          refine add_le_add (k1.trans ?_) (k2.trans ?_)
          · exact mul_le_mul (hDN v) n1 ENNReal.toReal_nonneg (by positivity)
          · exact mul_le_mul (hN v) n2 ENNReal.toReal_nonneg (by positivity)
      _ = _ := by ring
  · rw [ha, sub_le_iff_le_add]
    exact garding_dirichletForm (hell t) (hbt t) (hBt t) v
  · exact div_pos (lt_min (half_pos hlam) one_pos) (by positivity)

end EllipticRegularity.Parabolic
