import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.UrysohnsLemma
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.Restriction
import PDEResLib.EllipticRegularity.Elliptic.Schauder.HessianTrace
import PDEResLib.Toolkit.FunctionSpaces.Holder.SegmentAverage

/-!
# Divergences of continuous fields in the weak sense

For continuous fields `P` and functions `g`, the identity `−∇·P = g` in the weak sense. Weak
solutions of elliptic equations with a `C¹` representative `v` satisfy it with the flux
`P = A ∇v − F`. In this form the equation can be translated, so that difference quotients of the
flux are again divergence free up to an average of `g`.

## Main definitions

* `IsWeakNegDiv Ω P g`: the identity `−∇·P = g`, tested with smooth functions.
* `vectorDiv P`: the pointwise divergence of a vector field.

## Main results

* `IsWeakSolution.isWeakNegDiv`, `isWeakSolution_of_isWeakNegDiv`: the relation to weak solutions.
* `IsWeakNegDiv.diffQuot`: the identity for the difference quotients.
* `IsWeakNegDiv.neg_vectorDiv_eq`: the pointwise identity for `C¹` fields.
-/

open MeasureTheory TopologicalSpace Set Module
open scoped ENNReal Distributions Topology ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The pointwise **divergence** `∑_i ⟪e_i, ∂_i P⟫` of a vector field. -/
def vectorDiv (P : E → E) (x : E) : ℝ :=
  ∑ i, inner ℝ (stdOrthonormalBasis ℝ E i) (fderiv ℝ P x (stdOrthonormalBasis ℝ E i))

variable [MeasurableSpace E] [BorelSpace E] {Ω T : Opens E} {P F : E → E} {g f u v : E → ℝ}
  {A : E → E →L[ℝ] E} {b : E → E}

/-- The identity **`−∇·P = g`** on `Ω` in the weak sense: `∫ Dφ(P) = ∫ g φ` for every test
function. -/
def IsWeakNegDiv (Ω : Opens E) (P : E → E) (g : E → ℝ) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ), ∫ x, fderiv ℝ φ x (P x) = ∫ x, g x * φ x

/-- A function which is continuous on `Ω` and vanishes outside a compact subset is integrable. -/
theorem integrable_of_continuousOn_of_eq_zero {q : E → ℝ} (hq : ContinuousOn q Ω) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (h0 : ∀ x ∉ K, q x = 0) : Integrable q := by
  have h1 : IntegrableOn q K := (hq.mono hKΩ).integrableOn_compact hK
  have h2 : IntegrableOn q univ := h1.of_forall_sdiff_eq_zero MeasurableSet.univ
    fun x hx ↦ h0 x hx.2
  rwa [integrableOn_univ] at h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Outside its support a test function and its differential vanish. -/
theorem fderiv_eq_zero_of_notMem_tsupport {φ : E → ℝ} {x : E} (hx : x ∉ tsupport φ) :
    fderiv ℝ φ x = 0 :=
  Function.notMem_support.1 fun h ↦ hx (support_fderiv_subset ℝ h)

/-- Products of a function continuous on `Ω` with test functions are integrable. -/
theorem integrable_mul_testFunction (hg : ContinuousOn g Ω) (φ : 𝓓(Ω, ℝ)) :
    Integrable fun x ↦ g x * φ x :=
  integrable_of_continuousOn_of_eq_zero (hg.mul φ.contDiff.continuous.continuousOn)
    φ.hasCompactSupport φ.tsupport_subset fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]

/-- Pairings of a field continuous on `Ω` with the differential of test functions are
integrable. -/
theorem integrable_fderiv_testFunction_apply (hP : ContinuousOn P Ω) (φ : 𝓓(Ω, ℝ)) :
    Integrable fun x ↦ fderiv ℝ φ x (P x) :=
  integrable_of_continuousOn_of_eq_zero
    ((φ.contDiff.continuous_fderiv (by simp)).continuousOn.clm_apply hP) φ.hasCompactSupport
    φ.tsupport_subset fun x hx ↦ by simp [fderiv_eq_zero_of_notMem_tsupport hx]

/-- **The flux of a weak solution.** If a weak solution of `−∇·(A ∇u) + b·∇u = f − ∇·F` has a `C¹`
representative `v`, then `−∇·(A ∇v − F) = f − b·∇v`. -/
theorem IsWeakSolution.isWeakNegDiv (h : IsWeakSolution Ω A b f F u)
    (huv : u =ᵐ[volume.restrict (Ω : Set E)] v) (hv : ContDiffOn ℝ 1 v Ω) (hA : ContinuousOn A Ω)
    (hb : ContinuousOn b Ω) (hf : ContinuousOn f Ω) (hF : ContinuousOn F Ω) :
    IsWeakNegDiv Ω (fun x ↦ A x (dualVector E (fderiv ℝ v x)) - F x)
      (fun x ↦ f x - fderiv ℝ v x (b x)) := by
  intro φ
  have hDv : ContinuousOn (fderiv ℝ v) Ω := hv.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  have hP : ContinuousOn (fun x ↦ A x (dualVector E (fderiv ℝ v x))) Ω :=
    hA.clm_apply ((dualVector E).continuous.comp_continuousOn hDv)
  have i1 := integrable_fderiv_testFunction_apply hP φ
  have i2 := integrable_fderiv_testFunction_apply hF φ
  have i3 := integrable_mul_testFunction hf φ
  have i4 := integrable_mul_testFunction (hDv.clm_apply hb) φ
  have h1 := (h.congr_ae huv).2 φ
  have h2 : weakForm Ω A b v φ =
      ∫ x in Ω, (fderiv ℝ φ x (A x (dualVector E (fderiv ℝ v x))) + fderiv ℝ v x (b x) * φ x) := by
    refine integral_congr_ae ?_
    filter_upwards [(hasWeakFDeriv_of_contDiffOn (μ := volume) hv).weakFDeriv_ae_eq] with x hx
    simp only [weakGrad, hx, dualVector_apply]
  have h0 : ∀ x ∉ (Ω : Set E), φ x = 0 ∧ fderiv ℝ φ x = 0 := fun x hx ↦
    have h3 : x ∉ tsupport φ := fun h ↦ hx (φ.tsupport_subset h)
    ⟨image_eq_zero_of_notMem_tsupport h3, fderiv_eq_zero_of_notMem_tsupport h3⟩
  rw [h2, dataForm, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h0 x hx],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h0 x hx],
    integral_add i1 i4, integral_add i3 i2] at h1
  simp only [map_sub, sub_mul]
  rw [integral_sub i1 i2, integral_sub i3 i4]
  linarith

/-- A `C¹` function in `H¹` whose flux satisfies `−∇·(A ∇w − F) = 0` is a weak solution. -/
theorem isWeakSolution_of_isWeakNegDiv {w : E → ℝ} (hw : ContDiffOn ℝ 1 w Ω)
    (hm : MemWkp volume Ω 2 1 w) (hA : ContinuousOn A Ω) (hF : ContinuousOn F Ω)
    (h : IsWeakNegDiv Ω (fun x ↦ A x (dualVector E (fderiv ℝ w x)) - F x) 0) :
    IsWeakSolution Ω A 0 0 F w := by
  refine ⟨hm, fun φ ↦ ?_⟩
  have hP : ContinuousOn (fun x ↦ A x (dualVector E (fderiv ℝ w x))) Ω :=
    hA.clm_apply ((dualVector E).continuous.comp_continuousOn
      (hw.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl))
  have h0 : ∀ x ∉ (Ω : Set E), fderiv ℝ φ x = 0 := fun x hx ↦
    fderiv_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)
  have h1 := h φ
  simp only [map_sub, Pi.zero_apply, zero_mul, integral_zero] at h1
  rw [integral_sub (integrable_fderiv_testFunction_apply hP φ)
    (integrable_fderiv_testFunction_apply hF φ), sub_eq_zero] at h1
  have h2 : weakForm Ω A 0 w φ = ∫ x in Ω, fderiv ℝ φ x (A x (dualVector E (fderiv ℝ w x))) := by
    refine integral_congr_ae ?_
    filter_upwards [(hasWeakFDeriv_of_contDiffOn (μ := volume) hw).weakFDeriv_ae_eq] with x hx
    simp [weakGrad, hx, dualVector_apply]
  rw [h2, dataForm, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h0 x hx],
    h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E))
      fun x hx ↦ by simp [h0 x hx]]
  simp

/-- **The identity for the difference quotients.** If `−∇·P = g` on `Ω`, then the difference
quotient of `P`, corrected by the average of `g` over the segment in the direction `v`, is
divergence free on every open set whose segments stay in `Ω`. -/
theorem IsWeakNegDiv.diffQuot (h : IsWeakNegDiv Ω P g) (hP : ContinuousOn P Ω)
    (hg : ContinuousOn g Ω) {t : ℝ} {w : E} (ht : t ≠ 0)
    (hT : ∀ x ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, x + s • t • w ∈ Ω) :
    IsWeakNegDiv T (fun x ↦ diffQuot t w P x + segmentAverage (t • w) g x • w) 0 := by
  intro φ
  have hTΩ : T ≤ Ω := fun x hx ↦ by simpa using hT x hx 0 (by simp)
  have hTw : ∀ x ∈ T, x + t • w ∈ Ω := fun x hx ↦ by simpa using hT x hx 1 (by simp)
  -- the segments over the support of the test function
  set K : Set E := (fun p : ℝ × E ↦ p.2 + p.1 • t • w) '' (Icc (0 : ℝ) 1 ×ˢ tsupport φ) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod φ.hasCompactSupport).image (by fun_prop)
  have hKΩ : K ⊆ Ω := by
    rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    exact hT x (φ.tsupport_subset hx) s hs
  obtain ⟨χ, hχ1, hχc, hχΩ, -⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hKc Ω.isOpen hKΩ
  set G : E → ℝ := fun x ↦ χ x * g x with hG
  have hGK : ∀ x ∈ tsupport φ, ∀ s ∈ Icc (0 : ℝ) 1, G (x + s • t • w) = g (x + s • t • w) :=
    fun x hx s hs ↦ by
      have h1 : χ (x + s • t • w) = 1 := hχ1 ⟨(s, x), ⟨hs, hx⟩, rfl⟩
      simp [hG, h1]
  have hGcont : Continuous G := by
    refine continuous_of_tsupport fun x hx ↦ ?_
    have h1 : x ∈ (Ω : Set E) := hχΩ (tsupport_mul_subset_left hx)
    exact χ.continuous.continuousAt.mul (hg.continuousAt (Ω.isOpen.mem_nhds h1))
  have hGc : HasCompactSupport G := HasCompactSupport.mul_right hχc
  -- the equation tested with the translate and with the test function itself
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : 𝓓(Ω, ℝ), ∀ x, φ₀ x = φ x :=
    ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hTΩ⟩, fun _ ↦ rfl⟩
  have hφ₀' : (φ₀ : E → ℝ) = φ := funext hφ₀
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : 𝓓(Ω, ℝ), ∀ x, φ₁ x = φ (x + -(t • w)) :=
    ⟨⟨fun x ↦ φ (x + -(t • w)), φ.contDiff.comp (contDiff_id.add contDiff_const),
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-(t • w))), fun x hx ↦ by
        have h1 := hTw _ (φ.tsupport_subset (tsupport_comp_subset_preimage φ
          (continuous_id.add continuous_const : Continuous fun y : E ↦ y + -(t • w)) hx))
        simpa using h1⟩, fun _ ↦ rfl⟩
  have hφ₁' : ∀ x, fderiv ℝ φ₁ (x + t • w) = fderiv ℝ φ x := fun x ↦ by
    have h1 : (φ₁ : E → ℝ) = fun x ↦ φ (x + -(t • w)) := funext hφ₁
    rw [h1, fderiv_comp_add_right]
    simp
  have e0 := h φ₀
  have e1 := h φ₁
  rw [← integral_add_right_eq_self _ (t • w),
    ← integral_add_right_eq_self (fun x ↦ g x * φ₁ x) (t • w)] at e1
  simp only [hφ₁', hφ₁, add_neg_cancel_right] at e1
  rw [hφ₀'] at e0
  have hPw : ContinuousOn (fun x ↦ P (x + t • w)) T :=
    hP.comp (by fun_prop) fun x hx ↦ hTw x hx
  have hgw : ContinuousOn (fun x ↦ g (x + t • w)) T :=
    hg.comp (by fun_prop) fun x hx ↦ hTw x hx
  have i1 := integrable_fderiv_testFunction_apply hPw φ
  have i0 := integrable_fderiv_testFunction_apply (hP.mono hTΩ) φ
  have j1 := integrable_mul_testFunction hgw φ
  have j0 := integrable_mul_testFunction (hg.mono hTΩ) φ
  have h3 := integral_translate_sub_mul (μ := volume) hGcont hGc
    (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 φ) φ.hasCompactSupport (t • w)
  have h4 : ∫ x, (G (x + t • w) - G x) * φ x = ∫ x, (g (x + t • w) - g x) * φ x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ tsupport φ
    · have h5 := hGK x hx 1 (by simp)
      have h6 := hGK x hx 0 (by simp)
      simp only [one_smul, zero_smul, add_zero] at h5 h6
      simp only [h5, h6]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have h5 : ∀ x, segmentAverage (t • w) G x * fderiv ℝ φ x (t • w) =
      t * (segmentAverage (t • w) g x * fderiv ℝ φ x w) := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · have h6 : segmentAverage (t • w) G x = segmentAverage (t • w) g x := by
        refine intervalIntegral.integral_congr fun s hs ↦ hGK x hx s ?_
        rwa [uIcc_of_le zero_le_one] at hs
      rw [h6, map_smul, smul_eq_mul]
      ring
    · simp [fderiv_eq_zero_of_notMem_tsupport hx]
  rw [h4, integral_congr_ae (ae_of_all _ h5), integral_const_mul] at h3
  simp only [sub_mul] at h3
  rw [integral_sub j1 j0, ← e1, ← e0, ← integral_sub i1 i0] at h3
  -- the average term is integrable
  have i2 : Integrable fun x ↦ segmentAverage (t • w) g x * fderiv ℝ φ x w := by
    have hGa : Continuous (segmentAverage (t • w) G) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      simp only [Function.uncurry_def]
      fun_prop
    have h6 : Integrable fun x ↦ segmentAverage (t • w) G x * fderiv ℝ φ x (t • w) :=
      (hGa.mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.fderiv_apply ℝ _).mul_left
    refine (h6.const_mul t⁻¹).congr (ae_of_all _ fun x ↦ ?_)
    simp only [h5]
    field_simp
  have i3 : Integrable fun x ↦ t⁻¹ * (fderiv ℝ φ x (P (x + t • w)) - fderiv ℝ φ x (P x)) :=
    (i1.sub i0).const_mul _
  have h6 : ∀ x, fderiv ℝ φ x (PDEResLib.diffQuot t w P x + segmentAverage (t • w) g x • w) =
      t⁻¹ * (fderiv ℝ φ x (P (x + t • w)) - fderiv ℝ φ x (P x)) +
        segmentAverage (t • w) g x * fderiv ℝ φ x w := fun x ↦ by
    simp [PDEResLib.diffQuot]
  simp only [h6, Pi.zero_apply, zero_mul, integral_zero]
  rw [integral_add i3 i2, integral_const_mul, h3]
  field_simp
  ring

/-- **The pointwise identity.** If `−∇·P = g` in the weak sense, with `P` of class `C¹` and `g`
continuous, then the identity holds at every point. -/
theorem IsWeakNegDiv.neg_vectorDiv_eq (h : IsWeakNegDiv Ω P g) (hP : ContDiffOn ℝ 1 P Ω)
    (hg : ContinuousOn g Ω) : ∀ x ∈ Ω, -vectorDiv P x = g x := by
  set e := stdOrthonormalBasis ℝ E with he
  have hDP : ContinuousOn (fderiv ℝ P) Ω := hP.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  have hPi : ∀ i, ContDiffOn ℝ 1 (fun x ↦ inner ℝ (e i) (P x)) Ω := fun i ↦
    (innerSL ℝ (e i)).contDiff.comp_contDiffOn hP
  have hDPi : ∀ i, ∀ x ∈ Ω, fderiv ℝ (fun x ↦ inner ℝ (e i) (P x)) x (e i) =
      inner ℝ (e i) (fderiv ℝ P x (e i)) := fun i x hx ↦ by
    have h1 := (hP.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    exact congrArg (fun L ↦ L (e i)) ((innerSL ℝ (e i)).hasFDerivAt.comp x h1.hasFDerivAt).fderiv
  have hci : ∀ i, ContinuousOn (fun x ↦ inner ℝ (e i) (fderiv ℝ P x (e i))) Ω := fun i ↦
    (innerSL ℝ (e i)).continuous.comp_continuousOn (hDP.clm_apply continuousOn_const)
  have hdc : ContinuousOn (vectorDiv P) Ω := continuousOn_finsetSum _ fun i _ ↦ hci i
  -- integration by parts
  have hibp : ∀ φ : 𝓓(Ω, ℝ), ∫ x, fderiv ℝ φ x (P x) = -∫ x, vectorDiv P x * φ x := fun φ ↦ by
    have h0 : ∀ x ∉ (Ω : Set E), φ x = 0 ∧ fderiv ℝ φ x = 0 := fun x hx ↦
      have h3 : x ∉ tsupport φ := fun h ↦ hx (φ.tsupport_subset h)
      ⟨image_eq_zero_of_notMem_tsupport h3, fderiv_eq_zero_of_notMem_tsupport h3⟩
    have h1 : ∀ i, ∫ x, fderiv ℝ φ x (e i) * inner ℝ (e i) (P x) =
        -∫ x, inner ℝ (e i) (fderiv ℝ P x (e i)) * φ x := fun i ↦ by
      have h2 := ((hasWeakFDeriv_of_contDiffOn (μ := volume) (hPi i)).2 (e i)).2.2 φ
      have h3 : ∫ x in Ω, fderiv ℝ φ x (e i) * inner ℝ (e i) (P x) =
          -∫ x in Ω, φ x * fderiv ℝ (fun x ↦ inner ℝ (e i) (P x)) x (e i) := h2
      have h4 : ∫ x in Ω, φ x * fderiv ℝ (fun x ↦ inner ℝ (e i) (P x)) x (e i) =
          ∫ x in Ω, inner ℝ (e i) (fderiv ℝ P x (e i)) * φ x :=
        setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
          simp only [hDPi i x hx, mul_comm]
      rw [h4, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h0 x hx],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [h0 x hx]] at h3
      exact h3
    have i1 : ∀ i, Integrable fun x ↦ fderiv ℝ φ x (e i) * inner ℝ (e i) (P x) := fun i ↦ by
      have h4 := integrable_fderiv_testFunction_apply (P := fun x ↦ inner ℝ (e i) (P x) • e i)
        ((hPi i).continuousOn.smul continuousOn_const) φ
      refine h4.congr (ae_of_all _ fun x ↦ ?_)
      simp [mul_comm]
    have h5 : ∀ x, fderiv ℝ φ x (P x) = ∑ i, fderiv ℝ φ x (e i) * inner ℝ (e i) (P x) :=
      fun x ↦ by
        conv_lhs => rw [← e.sum_repr' (P x)]
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    simp only [h5, vectorDiv, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ ↦ i1 i,
      integral_finsetSum _ fun i _ ↦ integrable_mul_testFunction (hci i) φ,
      Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_neg_distrib]
  -- the fundamental lemma
  have hq : ContinuousOn (fun x ↦ vectorDiv P x + g x) Ω := hdc.add hg
  have hae := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hq.locallyIntegrableOn Ω.isOpen.measurableSet) fun ψ hψ hψc hψΩ ↦ by
      have h1 := h ⟨ψ, hψ, hψc, hψΩ⟩
      rw [hibp] at h1
      have h2 : ∫ x, ψ x • (vectorDiv P x + g x) =
          (∫ x, vectorDiv P x * ψ x) + ∫ x, g x * ψ x := by
        have j1 : Integrable fun x ↦ vectorDiv P x * ψ x :=
          integrable_mul_testFunction hdc ⟨ψ, hψ, hψc, hψΩ⟩
        have j2 : Integrable fun x ↦ g x * ψ x :=
          integrable_mul_testFunction hg ⟨ψ, hψ, hψc, hψΩ⟩
        rw [← integral_add j1 j2]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        change ψ x * (vectorDiv P x + g x) = vectorDiv P x * ψ x + g x * ψ x
        ring
      have h3 : -∫ x, vectorDiv P x * ψ x = ∫ x, g x * ψ x := h1
      rw [h2, ← h3]
      ring
  have heq : EqOn (fun x ↦ vectorDiv P x + g x) 0 Ω :=
    Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' Ω.isOpen.measurableSet).2 hae)
      Ω.isOpen hq continuousOn_const
  intro x hx
  have h1 : vectorDiv P x + g x = 0 := heq hx
  linarith

end EllipticRegularity
