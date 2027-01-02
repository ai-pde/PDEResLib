import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.Restriction
import PDEResLib.EllipticRegularity.Elliptic.Schauder.HessianTrace
import PDEResLib.Toolkit.FunctionSpaces.Holder.SegmentAverage

/-!
# Divergences in the weak sense

For fields `P` and functions `g`, the identity `−∇·P = g` in the weak sense. Weak
solutions of elliptic equations with a `C¹` representative `v` satisfy it with the flux
`P = A ∇v − F`. In this form the equation can be translated, so that difference quotients of the
flux are again divergence free up to an average of `g`.

## Main definitions

* `IsWeakNegDiv Ω P g`: the identity `−∇·P = g`, tested with smooth functions.
* `vectorDiv P`: the pointwise divergence of a vector field.

## Main results

* `IsWeakSolution.isWeakNegDiv`, `isWeakSolution_of_isWeakNegDiv_drift`: the relation to weak
  solutions.
* `isWeakSolution_of_contDiffOn`: a `C²` function is a weak solution of
  `−∇·(A₀ ∇u) = −tr(A₀ D²u)`.
* `isWeakNegDiv_of_contDiffOn`: integration by parts for `C¹` fields.
* `IsWeakNegDiv.diffQuot_of_locallyIntegrableOn`: the identity for the difference quotients, with
  `IsWeakNegDiv.diffQuot` for continuous fields.
* `IsWeakNegDiv.neg_vectorDiv_eq`: the pointwise identity for `C¹` fields.
-/

open MeasureTheory TopologicalSpace Set Module
open scoped ENNReal Distributions Topology ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-! ### The identity in the weak sense -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω T : Opens E}
  {P : E → E} {g : E → ℝ}

/-- The identity **`−∇·P = g`** on `Ω` in the weak sense: `∫ Dφ(P) = ∫ g φ` for every test
function. -/
def IsWeakNegDiv (Ω : Opens E) (P : E → E) (g : E → ℝ) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ), ∫ x, fderiv ℝ φ x (P x) = ∫ x, g x * φ x

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A function which is continuous on `Ω` and vanishes outside a compact subset is integrable. -/
theorem integrable_of_continuousOn_of_eq_zero {q : E → ℝ} (hq : ContinuousOn q Ω) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (h0 : ∀ x ∉ K, q x = 0) : Integrable q :=
  ((hq.mono hKΩ).integrableOn_compact hK).integrable_of_forall_notMem_eq_zero h0

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- Outside its support a test function and its differential vanish. -/
theorem fderiv_eq_zero_of_notMem_tsupport {φ : E → ℝ} {x : E} (hx : x ∉ tsupport φ) :
    fderiv ℝ φ x = 0 :=
  Function.notMem_support.1 fun h ↦ hx (support_fderiv_subset ℝ h)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- Products of a function integrable on the support of a test function with this test function are
integrable. -/
theorem integrable_mul_of_integrableOn_tsupport {φ : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hg : IntegrableOn g (tsupport φ)) :
    Integrable fun x ↦ g x * φ x := by
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero
    (Integrable.mul_bdd hg hφ.aestronglyMeasurable (ae_of_all _ hC))
    fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- Pairings of a field integrable on the support of a test function with the differential of this
test function are integrable. -/
theorem integrable_fderiv_apply_of_integrableOn_tsupport {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hP : IntegrableOn P (tsupport φ)) :
    Integrable fun x ↦ fderiv ℝ φ x (P x) := by
  have hD : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (hφc.fderiv ℝ).exists_bound_of_continuous hD
  have h1 : IntegrableOn (fun x ↦ fderiv ℝ φ x (P x)) (tsupport φ) :=
    (Integrable.norm hP).const_mul C |>.mono'
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
        hD.aestronglyMeasurable.restrict hP.1)
      (ae_of_all _ fun x ↦ (fderiv ℝ φ x).le_of_opNorm_le (hC x) _)
  exact h1.integrable_of_forall_notMem_eq_zero fun x hx ↦ by
    simp [fderiv_eq_zero_of_notMem_tsupport hx]

omit [FiniteDimensional ℝ E] in
/-- Products of a function continuous on `Ω` with test functions are integrable. -/
theorem integrable_mul_testFunction (hg : ContinuousOn g Ω) (φ : 𝓓(Ω, ℝ)) :
    Integrable fun x ↦ g x * φ x :=
  integrable_mul_of_integrableOn_tsupport φ.contDiff.continuous φ.hasCompactSupport
    ((hg.mono φ.tsupport_subset).integrableOn_compact φ.hasCompactSupport)

/-- Pairings of a field continuous on `Ω` with the differential of test functions are
integrable. -/
theorem integrable_fderiv_testFunction_apply (hP : ContinuousOn P Ω) (φ : 𝓓(Ω, ℝ)) :
    Integrable fun x ↦ fderiv ℝ φ x (P x) :=
  integrable_fderiv_apply_of_integrableOn_tsupport (φ.contDiff.of_le (by simp))
    φ.hasCompactSupport ((hP.mono φ.tsupport_subset).integrableOn_compact φ.hasCompactSupport)

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- Restriction to a smaller open set. -/
theorem IsWeakNegDiv.mono (h : IsWeakNegDiv Ω P g) (hTΩ : T ≤ Ω) : IsWeakNegDiv T P g := fun φ ↦
  h ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hTΩ⟩

/-- **The difference quotients of a globally integrable field.** Let `P` and `g` be integrable, and
let `∫ Dφ(P) = ∫ g φ` hold for `φ` and for its translate by `t w`. Then the difference quotient of
`P`, corrected by the average of `g` over the segment in the direction `t w`, satisfies
`∫ Dφ(δP + ḡ w) = 0`. -/
theorem integral_fderiv_diffQuot_add_segmentAverage {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hP : Integrable P) (hg : Integrable g) {t : ℝ} {w : E} (ht : t ≠ 0)
    (h0 : ∫ x, fderiv ℝ φ x (P x) = ∫ x, g x * φ x)
    (h1 : ∫ x, fderiv ℝ φ x (P (x + t • w)) = ∫ x, g (x + t • w) * φ x) :
    ∫ x, fderiv ℝ φ x (diffQuot t w P x + segmentAverage (t • w) g x • w) = 0 := by
  have hI {Q : E → E} (hQ : Integrable Q) :=
    integrable_fderiv_apply_of_integrableOn_tsupport hφ hφc hQ.integrableOn
  have hJ {k : E → ℝ} (hk : Integrable k) :=
    integrable_mul_of_integrableOn_tsupport hφ.continuous hφc hk.integrableOn
  have hPt := hP.comp_add_right (t • w)
  have h3 := integral_translate_sub_mul (μ := volume) hg hφ hφc (t • w)
  simp only [sub_mul] at h3
  rw [integral_sub (hJ (hg.comp_add_right (t • w))) (hJ hg), ← h1, ← h0,
    ← integral_sub (hI hPt) (hI hP)] at h3
  have i3 : Integrable fun x ↦ segmentAverage (t • w) g x * fderiv ℝ φ x (t • w) := by
    simpa only [map_smul, smul_eq_mul] using
      hI ((integrable_segmentAverage hg (t • w)).smul_const (t • w))
  have h4 := integral_add ((hI hPt).sub (hI hP)) i3
  simp only [Pi.sub_apply] at h4
  rw [h3, neg_add_cancel] at h4
  refine (mul_eq_zero.1 ?_).resolve_left ht
  rw [← integral_const_mul, ← h4]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [PDEResLib.diffQuot, map_add, map_smul, map_sub, smul_eq_mul]
  field_simp

/-- **The identity for the difference quotients**, for fields which are only locally integrable. If
`−∇·P = g` on `Ω`, then the difference quotient of `P`, corrected by the average of `g` over the
segment in the direction `v`, is divergence free on every open set whose segments stay in `Ω`. -/
theorem IsWeakNegDiv.diffQuot_of_locallyIntegrableOn (h : IsWeakNegDiv Ω P g)
    (hP : LocallyIntegrableOn P Ω) (hg : LocallyIntegrableOn g Ω) {t : ℝ} {w : E} (ht : t ≠ 0)
    (hT : ∀ x ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, x + s • t • w ∈ Ω) :
    IsWeakNegDiv T (fun x ↦ diffQuot t w P x + segmentAverage (t • w) g x • w) 0 := by
  intro φ
  have hTΩ : T ≤ Ω := fun x hx ↦ by simpa using hT x hx 0 (by simp)
  have hTw : ∀ x ∈ T, x + t • w ∈ Ω := fun x hx ↦ by simpa using hT x hx 1 (by simp)
  have hφc := φ.hasCompactSupport
  -- the segments over the support of the test function
  set K : Set E := (fun p : ℝ × E ↦ p.2 + p.1 • t • w) '' (Icc (0 : ℝ) 1 ×ˢ tsupport φ) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod hφc).image (by fun_prop)
  have hKΩ : K ⊆ Ω := by
    rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    exact hT x (φ.tsupport_subset hx) s hs
  have hKs : ∀ x ∈ tsupport φ, ∀ s ∈ Icc (0 : ℝ) 1, x + s • t • w ∈ K := fun x hx s hs ↦
    ⟨(s, x), ⟨hs, hx⟩, rfl⟩
  have hK0 : ∀ x ∈ tsupport φ, x ∈ K := fun x hx ↦ by simpa using hKs x hx 0 (by simp)
  have hK1 : ∀ x ∈ tsupport φ, x + t • w ∈ K := fun x hx ↦ by simpa using hKs x hx 1 (by simp)
  -- the fields matter only on the support of the test function
  have hcongr {Q Q' : E → E} {k k' : E → ℝ} (hQ : ∀ x ∈ tsupport φ, Q x = Q' x ∧ k x = k' x)
      (h1 : ∫ x, fderiv ℝ φ x (Q x) = ∫ x, k x * φ x) :
      ∫ x, fderiv ℝ φ x (Q' x) = ∫ x, k' x * φ x := by
    convert h1 using 3 with x x
    · by_cases hx : x ∈ tsupport φ
      · rw [(hQ x hx).1]
      · simp [fderiv_eq_zero_of_notMem_tsupport hx]
    · by_cases hx : x ∈ tsupport φ
      · rw [(hQ x hx).2]
      · simp [image_eq_zero_of_notMem_tsupport hx]
  -- the equation tested with the test function and with its translate
  have e0 := h ⟨φ, φ.contDiff, hφc, φ.tsupport_subset.trans hTΩ⟩
  have e1 := h ⟨fun x ↦ φ (x + -(t • w)), φ.contDiff.comp (contDiff_id.add contDiff_const),
    hφc.comp_homeomorph (Homeomorph.addRight (-(t • w))), fun x hx ↦ by
      simpa using hTw _ (φ.tsupport_subset (tsupport_comp_subset_preimage φ
        (continuous_id.add continuous_const : Continuous fun y : E ↦ y + -(t • w)) hx))⟩
  rw [← integral_add_right_eq_self _ (t • w),
    ← integral_add_right_eq_self (fun x ↦ g x * _) (t • w)] at e1
  have hD : ∀ x, fderiv ℝ (fun y ↦ φ (y + -(t • w))) (x + t • w) = fderiv ℝ φ x := fun x ↦ by
    simp [fderiv_comp_add_right]
  change ∫ x, fderiv ℝ (fun y ↦ φ (y + -(t • w))) (x + t • w) (P (x + t • w)) =
    ∫ x, g (x + t • w) * φ (x + t • w + -(t • w)) at e1
  simp only [hD, add_neg_cancel_right] at e1
  have key := integral_fderiv_diffQuot_add_segmentAverage (P := K.indicator P)
    (g := K.indicator g) (φ.contDiff.of_le (by simp)) hφc
    ((integrable_indicator_iff hKc.measurableSet).2 (hP.integrableOn_compact_subset hKΩ hKc))
    ((integrable_indicator_iff hKc.measurableSet).2 (hg.integrableOn_compact_subset hKΩ hKc)) ht
    (hcongr (Q' := K.indicator P) (k' := K.indicator g) (fun x hx ↦ by simp [hK0 x hx]) e0)
    (hcongr (Q' := fun x ↦ K.indicator P (x + t • w)) (k' := fun x ↦ K.indicator g (x + t • w))
      (fun x hx ↦ by simp [hK1 x hx]) e1)
  refine hcongr (k := 0) (fun x hx ↦ ⟨?_, rfl⟩) (key.trans (by simp))
  have h6 : segmentAverage (t • w) (K.indicator g) x = segmentAverage (t • w) g x :=
    intervalIntegral.integral_congr fun s hs ↦
      indicator_of_mem (hKs x hx s (by rwa [uIcc_of_le zero_le_one] at hs)) g
  simp only [PDEResLib.diffQuot, h6, indicator_of_mem (hK0 x hx), indicator_of_mem (hK1 x hx)]

/-- The identity for the difference quotients, for continuous fields. -/
theorem IsWeakNegDiv.diffQuot (h : IsWeakNegDiv Ω P g) (hP : ContinuousOn P Ω)
    (hg : ContinuousOn g Ω) {t : ℝ} {w : E} (ht : t ≠ 0)
    (hT : ∀ x ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, x + s • t • w ∈ Ω) :
    IsWeakNegDiv T (fun x ↦ diffQuot t w P x + segmentAverage (t • w) g x • w) 0 :=
  h.diffQuot_of_locallyIntegrableOn (hP.locallyIntegrableOn Ω.isOpen.measurableSet)
    (hg.locallyIntegrableOn Ω.isOpen.measurableSet) ht hT

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The function `g` in `−∇·P = g` matters only on `Ω`. -/
theorem IsWeakNegDiv.congr_right {k : E → ℝ} (h : IsWeakNegDiv Ω P g) (hgk : EqOn g k Ω) :
    IsWeakNegDiv Ω P k := fun φ ↦ by
  refine (h φ).trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  by_cases hx : x ∈ (Ω : Set E)
  · simp only [hgk hx]
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]

/-- **Uniqueness.** If `−∇·P = g` and `−∇·P = k` in the weak sense, with continuous functions `g`
and `k`, then `g = k` on `Ω`. -/
theorem IsWeakNegDiv.eqOn {k : E → ℝ} (h : IsWeakNegDiv Ω P g) (h' : IsWeakNegDiv Ω P k)
    (hg : ContinuousOn g Ω) (hk : ContinuousOn k Ω) : EqOn g k Ω := by
  have h1 := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    ((hg.sub hk).locallyIntegrableOn Ω.isOpen.measurableSet) fun ψ hψ hψc hψΩ ↦ by
      let φ : 𝓓(Ω, ℝ) := ⟨ψ, hψ, hψc, hψΩ⟩
      have h2 := integral_sub (integrable_mul_testFunction hg φ) (integrable_mul_testFunction hk φ)
      rw [← h φ, ← h' φ, sub_self] at h2
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_)) h2
      simp only [smul_eq_mul, ← sub_mul]
      exact mul_comm _ _
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' Ω.isOpen.measurableSet).2
    (h1.mono fun x hx hxΩ ↦ sub_eq_zero.1 (hx hxΩ))) Ω.isOpen hg hk

end General

/-! ### Elliptic equations and the pointwise divergence -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The pointwise **divergence** `∑_i ⟪e_i, ∂_i P⟫` of a vector field. -/
def vectorDiv (P : E → E) (x : E) : ℝ :=
  ∑ i, inner ℝ (stdOrthonormalBasis ℝ E i) (fderiv ℝ P x (stdOrthonormalBasis ℝ E i))

variable [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {P F : E → E} {g f u v : E → ℝ}
  {A : E → E →L[ℝ] E} {b : E → E}

/-- Outside `Ω` a test function and its differential vanish. -/
theorem testFunction_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
    (φ : 𝓓(Ω, ℝ)) {x : E} (hx : x ∉ (Ω : Set E)) : φ x = 0 ∧ fderiv ℝ φ x = 0 :=
  have h : x ∉ tsupport φ := fun h ↦ hx (φ.tsupport_subset h)
  ⟨image_eq_zero_of_notMem_tsupport h, fderiv_eq_zero_of_notMem_tsupport h⟩

/-- The two sides of the weak formulation for a `C¹` function `v` and continuous data: their
difference is `∫ Dφ(A ∇v − F) − ∫ (f − b·∇v) φ`. -/
theorem weakForm_sub_dataForm_of_contDiffOn (hv : ContDiffOn ℝ 1 v Ω) (hA : ContinuousOn A Ω)
    (hb : ContinuousOn b Ω) (hf : ContinuousOn f Ω) (hF : ContinuousOn F Ω) (φ : 𝓓(Ω, ℝ)) :
    weakForm Ω A b v φ - dataForm Ω f F φ =
      (∫ x, fderiv ℝ φ x (A x (dualVector E (fderiv ℝ v x)) - F x)) -
        ∫ x, (f x - fderiv ℝ v x (b x)) * φ x := by
  have hDv : ContinuousOn (fderiv ℝ v) Ω := hv.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  have i1 : Integrable fun x ↦ fderiv ℝ φ x (A x (dualVector E (fderiv ℝ v x))) :=
    integrable_fderiv_testFunction_apply
      (hA.clm_apply ((dualVector E).continuous.comp_continuousOn hDv)) φ
  have i2 := integrable_fderiv_testFunction_apply hF φ
  have i3 := integrable_mul_testFunction hf φ
  have i4 := integrable_mul_testFunction (hDv.clm_apply hb) φ
  have h2 : weakForm Ω A b v φ =
      ∫ x in Ω, (fderiv ℝ φ x (A x (dualVector E (fderiv ℝ v x))) + fderiv ℝ v x (b x) * φ x) := by
    refine integral_congr_ae ?_
    filter_upwards [(hasWeakFDeriv_of_contDiffOn (μ := volume) hv).weakFDeriv_ae_eq] with x hx
    simp only [weakGrad, hx, dualVector_apply]
  rw [h2, dataForm, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [testFunction_eq_zero φ hx],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [testFunction_eq_zero φ hx]]
  simp only [map_sub, sub_mul]
  rw [integral_add i1 i4, integral_add i3 i2, integral_sub i1 i2, integral_sub i3 i4]
  ring

/-- **The flux of a weak solution.** If a weak solution of `−∇·(A ∇u) + b·∇u = f − ∇·F` has a `C¹`
representative `v`, then `−∇·(A ∇v − F) = f − b·∇v`. -/
theorem IsWeakSolution.isWeakNegDiv (h : IsWeakSolution Ω A b f F u)
    (huv : u =ᵐ[volume.restrict (Ω : Set E)] v) (hv : ContDiffOn ℝ 1 v Ω) (hA : ContinuousOn A Ω)
    (hb : ContinuousOn b Ω) (hf : ContinuousOn f Ω) (hF : ContinuousOn F Ω) :
    IsWeakNegDiv Ω (fun x ↦ A x (dualVector E (fderiv ℝ v x)) - F x)
      (fun x ↦ f x - fderiv ℝ v x (b x)) := fun φ ↦ by
  rw [← sub_eq_zero, ← weakForm_sub_dataForm_of_contDiffOn hv hA hb hf hF, sub_eq_zero]
  exact (h.congr_ae huv).2 φ

/-- A `C¹` function `w` in `H¹` with `−∇·(A ∇w − F) = f − b·∇w` is a weak solution. -/
theorem isWeakSolution_of_isWeakNegDiv_drift {w : E → ℝ} (hw : ContDiffOn ℝ 1 w Ω)
    (hm : MemWkp volume Ω 2 1 w) (hA : ContinuousOn A Ω) (hb : ContinuousOn b Ω)
    (hf : ContinuousOn f Ω) (hF : ContinuousOn F Ω)
    (h : IsWeakNegDiv Ω (fun x ↦ A x (dualVector E (fderiv ℝ w x)) - F x)
      (fun x ↦ f x - fderiv ℝ w x (b x))) : IsWeakSolution Ω A b f F w := by
  refine ⟨hm, fun φ ↦ ?_⟩
  rw [← sub_eq_zero, weakForm_sub_dataForm_of_contDiffOn hw hA hb hf hF, sub_eq_zero]
  exact h φ

/-- A `C¹` function in `H¹` whose flux satisfies `−∇·(A ∇w − F) = 0` is a weak solution. -/
theorem isWeakSolution_of_isWeakNegDiv {w : E → ℝ} (hw : ContDiffOn ℝ 1 w Ω)
    (hm : MemWkp volume Ω 2 1 w) (hA : ContinuousOn A Ω) (hF : ContinuousOn F Ω)
    (h : IsWeakNegDiv Ω (fun x ↦ A x (dualVector E (fderiv ℝ w x)) - F x) 0) :
    IsWeakSolution Ω A 0 0 F w :=
  isWeakSolution_of_isWeakNegDiv_drift hw hm hA continuousOn_const continuousOn_const hF
    (by convert h using 2; simp)

/-- **Integration by parts.** A `C¹` field `P` satisfies `−∇·P = g` in the weak sense, where `g` is
the negative of the pointwise divergence. -/
theorem isWeakNegDiv_of_contDiffOn (hP : ContDiffOn ℝ 1 P Ω) :
    IsWeakNegDiv Ω P fun x ↦ -vectorDiv P x := by
  set e := stdOrthonormalBasis ℝ E with he
  have hPi : ∀ i, ContDiffOn ℝ 1 (fun x ↦ inner ℝ (e i) (P x)) Ω := fun i ↦
    (innerSL ℝ (e i)).contDiff.comp_contDiffOn hP
  have hci : ∀ i, ContinuousOn (fun x ↦ inner ℝ (e i) (fderiv ℝ P x (e i))) Ω := fun i ↦
    (innerSL ℝ (e i)).continuous.comp_continuousOn
      ((hP.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const)
  intro φ
  have h1 : ∀ i, ∫ x, fderiv ℝ φ x (inner ℝ (e i) (P x) • e i) =
      -∫ x, inner ℝ (e i) (fderiv ℝ P x (e i)) * φ x := fun i ↦ by
    have h2 : ∫ x in Ω, fderiv ℝ φ x (e i) * inner ℝ (e i) (P x) =
        -∫ x in Ω, φ x * fderiv ℝ (fun x ↦ inner ℝ (e i) (P x)) x (e i) :=
      ((hasWeakFDeriv_of_contDiffOn (μ := volume) (hPi i)).2 (e i)).2.2 φ
    have h3 : ∫ x in Ω, φ x * fderiv ℝ (fun x ↦ inner ℝ (e i) (P x)) x (e i) =
        ∫ x in Ω, inner ℝ (e i) (fderiv ℝ P x (e i)) * φ x :=
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
        have h1 := (hP.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
        have h4 := ((innerSL ℝ (e i)).hasFDerivAt.comp x h1.hasFDerivAt).fderiv
        exact (congrArg (φ x * · (e i)) h4).trans (mul_comm _ _)
    rw [h3, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [testFunction_eq_zero φ hx],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [testFunction_eq_zero φ hx]] at h2
    simpa only [map_smul, smul_eq_mul, mul_comm] using h2
  have h5 : ∀ x, fderiv ℝ φ x (P x) = ∑ i, fderiv ℝ φ x (inner ℝ (e i) (P x) • e i) := fun x ↦ by
    rw [← map_sum, e.sum_repr' (P x)]
  simp only [h5, vectorDiv, neg_mul, integral_neg, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ integrable_fderiv_testFunction_apply
      (P := fun x ↦ inner ℝ (e i) (P x) • e i)
      ((hPi i).continuousOn.smul continuousOn_const) φ,
    integral_finsetSum _ fun i _ ↦ integrable_mul_testFunction (hci i) φ,
    Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_neg_distrib]

/-- **From the non-divergence form to the divergence form.** For a constant matrix `A₀`, a function
`u ∈ C²(Ω) ∩ H¹(Ω)` is a weak solution of `−∇·(A₀ ∇u) = −tr(A₀ D²u)`. -/
theorem isWeakSolution_of_contDiffOn {u : E → ℝ} (A₀ : E →L[ℝ] E) (hu : ContDiffOn ℝ 2 u Ω)
    (hm : MemWkp volume Ω 2 1 u) :
    IsWeakSolution Ω (fun _ ↦ A₀) 0 (fun x ↦ -hessianTrace A₀ (fderiv ℝ (fderiv ℝ u) x)) 0 u := by
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen Ω.isOpen (by norm_num)
  have hT : ContinuousOn (fun x ↦ -hessianTrace A₀ (fderiv ℝ (fderiv ℝ u) x)) Ω :=
    (continuous_finsetSum _ fun i _ ↦ by fun_prop : Continuous (hessianTrace A₀)).neg
      |>.comp_continuousOn (hu1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  refine isWeakSolution_of_isWeakNegDiv_drift (hu.of_le one_le_two) hm continuousOn_const
    continuousOn_const hT continuousOn_const ?_
  simp only [Pi.zero_apply, map_zero, sub_zero]
  refine (isWeakNegDiv_of_contDiffOn
    ((A₀.comp (dualVector E)).contDiff.comp_contDiffOn hu1)).congr_right fun x hx ↦ ?_
  have h1 := ((hu1.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  change -∑ i, inner ℝ _ (fderiv ℝ (A₀.comp (dualVector E) ∘ fderiv ℝ u) x _) = _
  rw [((A₀.comp (dualVector E)).hasFDerivAt.comp x h1).fderiv,
    ← sum_inner_dualVector_eq_hessianTrace A₀ fun v w ↦
      ((hu.contDiffAt (Ω.isOpen.mem_nhds hx)).isSymmSndFDerivAt (by simp)) v w]
  rfl

/-- **The pointwise identity.** If `−∇·P = g` in the weak sense, with `P` of class `C¹` and `g`
continuous, then the identity holds at every point. -/
theorem IsWeakNegDiv.neg_vectorDiv_eq (h : IsWeakNegDiv Ω P g) (hP : ContDiffOn ℝ 1 P Ω)
    (hg : ContinuousOn g Ω) : ∀ x ∈ Ω, -vectorDiv P x = g x :=
  (isWeakNegDiv_of_contDiffOn hP).eqOn h (continuousOn_finsetSum _ fun i _ ↦
    (innerSL ℝ (stdOrthonormalBasis ℝ E i)).continuous.comp_continuousOn
      ((hP.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const)).neg hg

end EllipticRegularity
