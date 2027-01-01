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
* `inner_eq_integral_mul_of_ae_eq`: the inner product of `L²` in terms of representatives.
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

/-- `⟪v, w⟫ = ∫ f g` in `L²(ν)` for functions `f` and `g` that represent `v` and `w`. -/
theorem inner_eq_integral_mul_of_ae_eq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {v w : Lp ℝ 2 ν} {f g : X → ℝ} (hf : v =ᵐ[ν] f) (hg : w =ᵐ[ν] g) :
    inner ℝ v w = ∫ x, f x * g x ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x h1 h2
  simp [h1, h2, mul_comm]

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
    have h2 : ∀ x ∉ (Ω : Set E), g x • (f : E → ℝ) x = 0 := fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgΩ h), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h2, ← h1]
    exact (inner_eq_integral_mul_of_ae_eq (coeFn_testH1Zero φ) .rfl).symm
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
  borelize (E →L[ℝ] E)
  have hK : IsClosed
      {T : E →L[ℝ] E | (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (T ξ) ξ) ∧ ‖T‖ ≤ max lam Lam} := by
    have h1 (ξ : E) : IsClosed {T : E →L[ℝ] E | lam * ‖ξ‖ ^ 2 ≤ inner ℝ (T ξ) ξ} :=
      isClosed_le continuous_const
        ((ContinuousLinearMap.apply ℝ E ξ).continuous.inner continuous_const)
    rw [ofPred_and, ofPred_forall]
    exact (isClosed_iInter h1).inter (isClosed_le continuous_norm continuous_const)
  have hid : ‖lam • ContinuousLinearMap.id ℝ E‖ ≤ max lam Lam := by
    rw [norm_smul, Real.norm_of_nonneg h.lam_pos.le]
    exact (mul_le_of_le_one_right h.lam_pos.le ContinuousLinearMap.norm_id_le).trans
      (le_max_left _ _)
  obtain ⟨A', hA', hAK, hAA⟩ := h.aestronglyMeasurable.exists_stronglyMeasurable_range_subset
    hK.measurableSet ⟨_, fun ξ ↦ by simp [real_inner_smul_left], hid⟩
    (by filter_upwards [h.lower, h.upper] with z h1 h2 using ⟨h1, h2.trans (le_max_right _ _)⟩)
  obtain ⟨b', hb', hbB, hbb⟩ :=
    h.aestronglyMeasurable_drift.exists_stronglyMeasurable_range_subset
      (measurableSet_le measurable_norm measurable_const) ⟨0, by simpa using h.bound_nonneg⟩
      h.drift_le
  exact ⟨A', b', hA', hb', fun z ↦ (hAK z).1, fun z ↦ (hAK z).2, hbB, hAA, hbb⟩

/-- The `L²` norm of a function with `‖g‖ ≤ c ‖f‖`. -/
private theorem toReal_eLpNorm_le_mul {X G₁ G₂ : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup G₁] [NormedAddCommGroup G₂] {f : X → G₁} {g : X → G₂} {c : ℝ}
    (hf : MemLp f 2 ν) (hg : AEStronglyMeasurable g ν) (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂ν, ‖g x‖ ≤ c * ‖f x‖) :
    (eLpNorm g 2 ν).toReal ≤ c * (eLpNorm f 2 ν).toReal := by
  have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hg h 2
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h2

/-- **The bound of the form** of the equation: for `‖A‖ ≤ Lam` and `|b| ≤ B` it is at most
`D (Lam D + B) ‖u‖ ‖v‖` on `H¹₀(Ω)`, where `D` is the norm of the weak differential. -/
private theorem abs_integral_form_le {lam Lam B : ℝ} {A : E → E →L[ℝ] E} {b : E → E}
    (hA : EllipticRegularity.IsEllipticCoeff Ω lam Lam A) (hL : 0 ≤ Lam)
    (hb : AEStronglyMeasurable b (volume.restrict Ω)) (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (u v : H1Zero volume Ω ℝ) :
    |∫ x in Ω, (weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x
        (A x (weakGrad Ω (u : WkpSpace volume Ω 2 1 ℝ) x)) +
      (v : WkpSpace volume Ω 2 1 ℝ) x *
        weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x (b x))| ≤
      (‖diffCLM Ω‖ * (Lam * ‖diffCLM Ω‖) + B * ‖diffCLM Ω‖) * ‖u‖ * ‖v‖ := by
  set ν := volume.restrict (Ω : Set E)
  have hDN (u : H1Zero volume Ω ℝ) :
      (eLpNorm (weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ)) 2 ν).toReal ≤
        ‖diffCLM Ω‖ * ‖u‖ := by
    rw [← eLpNorm_congr_ae (coeFn_diffCLM u), ← Lp.norm_def]
    exact (diffCLM Ω).le_opNorm u
  have hN : (eLpNorm (v : WkpSpace volume Ω 2 1 ℝ) 2 ν).toReal ≤ ‖v‖ := by
    rw [WkpSpace.coeFn_def, ← Lp.norm_def]
    exact WkpSpace.norm_toLp_le _
  have hu := (memWkpZero_coe u).memWkp
  have hv := (memWkpZero_coe v).memWkp
  have hDu := hu.memLp_weakFDeriv le_rfl
  have hDv := hv.memLp_weakFDeriv le_rfl
  have h1 := hA.memLp_flux hu
  have h2 := memLp_drift hb hB hu
  have n1 := (toReal_eLpNorm_le_mul hDu h1.aestronglyMeasurable hL (hA.upper.mono fun x hx ↦ by
    rw [← norm_weakGrad]
    exact (A x).le_of_opNorm_le hx _)).trans (mul_le_mul_of_nonneg_left (hDN u) hL)
  have n2 := (toReal_eLpNorm_le_mul hDu h2.aestronglyMeasurable hB0 (hB.mono fun x hx ↦ by
    rw [mul_comm]
    exact ContinuousLinearMap.le_opNorm_of_le _ hx)).trans (mul_le_mul_of_nonneg_left (hDN u) hB0)
  have k1 := abs_integral_bilin_le (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))
    ContinuousLinearMap.norm_id_le hDv h1
  have k2 := abs_integral_bilin_le (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hv.memLp h2
  refine (congrArg abs (integral_add (memLp_one_iff_integrable.1
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hDv h1))
      (hv.memLp.integrable_mul h2))).trans_le ((abs_add_le _ _).trans ?_)
  calc _ ≤ ‖diffCLM Ω‖ * ‖v‖ * (Lam * (‖diffCLM Ω‖ * ‖u‖)) +
        ‖v‖ * (B * (‖diffCLM Ω‖ * ‖u‖)) :=
        add_le_add (k1.trans (mul_le_mul (hDN v) n1 ENNReal.toReal_nonneg (by positivity)))
          (k2.trans (mul_le_mul hN n2 ENNReal.toReal_nonneg (by positivity)))
    _ = _ := by ring

/-- **Measurability in time of the form** of the equation, for measurable coefficients. -/
private theorem measurable_integral_form {A : ℝ × E → E →L[ℝ] E} {b : ℝ × E → E}
    (hA : StronglyMeasurable A) (hb : StronglyMeasurable b) (u v : H1Zero volume Ω ℝ) :
    Measurable fun t ↦ ∫ x in Ω, (weakFDeriv volume Ω (v : WkpSpace volume Ω 2 1 ℝ) x
        (A (t, x) (gradOf (weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x))) +
      (v : WkpSpace volume Ω 2 1 ℝ) x *
        weakFDeriv volume Ω (u : WkpSpace volume Ω 2 1 ℝ) x (b (t, x))) := by
  have h1 (w : H1Zero volume Ω ℝ) : StronglyMeasurable fun z : ℝ × E ↦ diffCLM Ω w z.2 :=
    (Lp.stronglyMeasurable _).comp_measurable measurable_snd
  have h2 : StronglyMeasurable fun z : ℝ × E ↦ (v : WkpSpace volume Ω 2 1 ℝ) z.2 :=
    (Lp.stronglyMeasurable (v : WkpSpace volume Ω 2 1 ℝ).toLp).comp_measurable measurable_snd
  have h3 : StronglyMeasurable fun z : ℝ × E ↦ gradOf (diffCLM Ω u z.2) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_stronglyMeasurable (h1 u)
  have h4 := isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable (hA.prodMk h3)
  have h5 := isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable ((h1 v).prodMk h4)
  have h6 := isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable ((h1 u).prodMk hb)
  convert ((h5.add (h2.mul h6)).integral_prod_right' (ν := volume.restrict (Ω : Set E))).measurable
    using 2 with t
  refine integral_congr_ae ?_
  filter_upwards [coeFn_diffCLM v, coeFn_diffCLM u] with x h1 h2
  rw [Pi.add_apply, Pi.mul_apply, h1, h2]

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
  refine ⟨a, ‖diffCLM Ω‖ * (Lam * ‖diffCLM Ω‖) + B * ‖diffCLM Ω‖,
    min (lam / 2) 1 / (2 * (1 + Module.finrank ℝ E)), B ^ 2 / (2 * lam) + 1, ⟨fun u v ↦ ?_,
    fun t u v ↦ ?_, fun t v ↦ ?_, ?_⟩, ha⟩
  · simp only [ha]
    exact measurable_integral_form hA hb u v
  · rw [ha]
    exact abs_integral_form_le (hell t) ((norm_nonneg _).trans (hup (0, 0))) (hbt t)
      ((norm_nonneg _).trans (hB (0, 0))) (hBt t) u v
  · rw [ha, sub_le_iff_le_add]
    exact garding_dirichletForm (hell t) (hbt t) (hBt t) v
  · exact div_pos (lt_min (half_pos hlam) one_pos) (by positivity)

end EllipticRegularity.Parabolic
