import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.CancellationLemma.CancellationPairing
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.WeakForm.SeparatedWeakForm

/-!
# Separation of the cutoff weak form

At positive angular cutoff the weak form splits into the input difference
`partnerInputDifference` (`D₁` of He, Lemma 2.1) and the product difference
`partnerProductDifference` (`D₂`), both with the partner velocity as the outer variable.
-/

open MeasureTheory Metric
open scoped NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The input-difference term `D₁` of the weak form in He, Lemma 2.1, with the partner
velocity `v_*` as the outer variable:
`∫ g(v_*) ∫∫ φ(|v - v_*|) b(cos θ) (H(v) - H(v')) T(v') dσ dv dv_*`. -/
def partnerInputDifference {d : ℕ} (K : CollisionKernel d) (φ : ℝ → ℝ) (g H : Vel d → ℝ)
    (T : Vel d → ℂ) : ℂ :=
  ∫ vs, g vs • ∫ x : Vel d × sphere (0 : Vel d) 1,
    (φ ‖x.1 - vs‖ * K.ang (⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖) *
      (H x.1 - H (postVel x.1 vs x.2))) • T (postVel x.1 vs x.2) ∂volume.prod (sphereMeasure d)

/-- The product-difference (cancellation) term `D₂` of the weak form in He, Lemma 2.1, with the
partner velocity `v_*` as the outer variable:
`∫ g(v_*) ∫∫ φ(|v - v_*|) b(cos θ) (H(v') T(v') - H(v) T(v)) dσ dv dv_*`. -/
def partnerProductDifference {d : ℕ} (K : CollisionKernel d) (φ : ℝ → ℝ) (g H : Vel d → ℝ)
    (T : Vel d → ℂ) : ℂ :=
  ∫ vs, g vs • ∫ x : Vel d × sphere (0 : Vel d) 1,
    (φ ‖x.1 - vs‖ * K.ang (⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖)) •
      (H (postVel x.1 vs x.2) • T (postVel x.1 vs x.2) - H x.1 • T x.1)
    ∂volume.prod (sphereMeasure d)

/-- A bounded factor is integrable against the signed radial kinetic
profile, an integrable partner input and a positive angular truncation. -/
theorem HasAngularTailBound.integrable_cutoff_mul_partner_mul_bounded
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d => (φ ‖z‖ : ℂ)))
    {g : Vel d → ℝ} (hg : Integrable g)
    {p : Vel d × Vel d × sphere (0 : Vel d) 1 → ℂ} (hp : Measurable p)
    {M : ℝ} (hM : ∀ x, ‖p x‖ ≤ M) :
    Integrable (fun x : Vel d × Vel d × sphere (0 : Vel d) 1 =>
      (g x.1 * (φ ‖x.2.1 - x.1‖ * (K.angularTruncation ε).ang
        (⟪x.2.1 - x.1, (x.2.2 : Vel d)⟫ / ‖x.2.1 - x.1‖))) • p x)
      (volume.prod (volume.prod (sphereMeasure d))) := by
  let V := Vel d
  let σ := sphereMeasure d
  let ν : Measure V := volume
  let Q (x : V × sphere (0 : V) 1) := φ ‖x.1‖ * (K.angularTruncation ε).ang
    (⟪x.1, (x.2 : V)⟫ / ‖x.1‖)
  have hQ : Integrable Q (ν.prod σ) := by
    simpa only [Q, sub_zero, mul_one] using
      h.integrable_cutoff_mul_bounded hd hε hφ hΦ (0 : V)
        (p := fun _ => 1) measurable_const (M := 1) (by simp)
  let e (x : V × V × sphere (0 : V) 1) := (x.1, x.2.1 - x.1, x.2.2)
  have he : MeasurePreserving e (ν.prod (ν.prod σ)) (ν.prod (ν.prod σ)) := by
    let A := (MeasurableEquiv.prodAssoc : (V × V) × sphere (0 : V) 1 ≃ᵐ V × V × sphere (0 : V) 1)
    have hA := measurePreserving_prodAssoc ν ν σ
    exact hA.comp (((measurePreserving_prod_sub ν ν).prod (MeasurePreserving.id σ)).comp
      (hA.symm A))
  have hI := he.integrable_comp_of_integrable (hg.mul_prod hQ)
  have hIc := hI.ofReal (𝕜 := ℂ)
  refine (hIc.mul_bdd hp.aestronglyMeasurable (ae_of_all _ hM)).congr ?_
  filter_upwards with x
  simp only [e, Q, Function.comp_apply, Complex.real_smul]
  rfl

/-- The cutoff weak form equals the sum of the partner-first input and
product differences. The required integrability follows from the angular
tail bound and the integrable kinetic profile. -/
theorem HasAngularTailBound.signedWeakCollision_angularTruncation_eq_partner_first
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d => (φ ‖z‖ : ℂ)))
    {g : Vel d → ℝ} (hg : Integrable g) (H : 𝓢(Vel d, ℝ)) (T : 𝓢(Vel d, ℂ)) :
    Cutoff.signedWeakCollision (K.angularTruncation ε) φ g H T =
      partnerInputDifference (K.angularTruncation ε) φ g H T +
        partnerProductDifference (K.angularTruncation ε) φ g H T := by
  let X := Vel d × sphere (0 : Vel d) 1
  let w (vs : Vel d) (x : X) := postVel x.1 vs x.2
  let B (vs : Vel d) (x : X) := φ ‖x.1 - vs‖ * (K.angularTruncation ε).ang
    (⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖)
  change _ = (∫ vs, g vs • ∫ x : X, (B vs x * (H x.1 - H (w vs x))) • T (w vs x)
      ∂volume.prod (sphereMeasure d)) +
    ∫ vs, g vs • ∫ x : X, B vs x • (H (w vs x) • T (w vs x) - H x.1 • T x.1)
      ∂volume.prod (sphereMeasure d)
  let V := Vel d
  let σ := sphereMeasure d
  let ν : Measure V := volume
  let μ : Measure (V × X) := ν.prod (ν.prod σ)
  let W (y : V × X) := w y.1 y.2
  let p (y : V × X) := (H y.2.1 - H (W y)) • T (W y)
  let q (y : V × X) := H (W y) • T (W y) - H y.2.1 • T y.2.1
  have hW : Continuous W := by
    change Continuous (fun y : V × V × sphere (0 : V) 1 =>
      postVel y.2.1 y.1 (y.2.2 : V))
    unfold postVel
    fun_prop
  have hv : Continuous (fun y : V × X => y.2.1) := continuous_fst.comp continuous_snd
  have hp : Measurable p :=
    (((H.continuous.comp hv).sub (H.continuous.comp hW)).smul (T.continuous.comp hW)).measurable
  have hq : Measurable q :=
    (((H.continuous.comp hW).smul (T.continuous.comp hW)).sub
      ((H.continuous.comp hv).smul (T.continuous.comp hv))).measurable
  let cH := SchwartzMap.seminorm ℝ 0 0 H
  let cT := SchwartzMap.seminorm ℝ 0 0 T
  have hH₀ : 0 ≤ cH := apply_nonneg _ _
  have hT₀ : 0 ≤ cT := apply_nonneg _ _
  have Hp (y : V × X) : ‖p y‖ ≤ 2 * cH * cT := by
    dsimp only [p]
    rw [norm_smul]
    refine mul_le_mul ((norm_sub_le _ _).trans ?_)
      (SchwartzMap.norm_le_seminorm ℝ T _) (norm_nonneg _) (by positivity)
    rw [two_mul]
    exact add_le_add (SchwartzMap.norm_le_seminorm ℝ H _) (SchwartzMap.norm_le_seminorm ℝ H _)
  have Hq (y : V × X) : ‖q y‖ ≤ 2 * cH * cT := by
    dsimp only [q]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, two_mul, add_mul]
    exact add_le_add
      (mul_le_mul (SchwartzMap.norm_le_seminorm ℝ H _)
        (SchwartzMap.norm_le_seminorm ℝ T _) (norm_nonneg _) hH₀)
      (mul_le_mul (SchwartzMap.norm_le_seminorm ℝ H _)
        (SchwartzMap.norm_le_seminorm ℝ T _) (norm_nonneg _) hH₀)
  let I (y : V × X) := (g y.1 * B y.1 y.2) • p y
  let J (y : V × X) := (g y.1 * B y.1 y.2) • q y
  have hi : Integrable I μ := h.integrable_cutoff_mul_partner_mul_bounded hd hε hφ hΦ hg hp Hp
  have hj : Integrable J μ := h.integrable_cutoff_mul_partner_mul_bounded hd hε hφ hΦ hg hq Hq
  let A := (MeasurableEquiv.prodAssoc : (V × V) × sphere (0 : V) 1 ≃ᵐ V × V × sphere (0 : V) 1)
  let E : V × X ≃ᵐ V × X :=
    A.symm.trans
      (((MeasurableEquiv.prodComm : V × V ≃ᵐ V × V).prodCongr (MeasurableEquiv.refl _)).trans A)
  have he : MeasurePreserving E μ μ := by
    have ha := measurePreserving_prodAssoc ν ν σ
    have hs := (Measure.measurePreserving_swap (μ := ν) (ν := ν)).prod (MeasurePreserving.id σ)
    exact ha.comp (hs.comp (ha.symm A))
  have eI : (∫ y, I (E y) ∂μ) = ∫ y, I y ∂μ :=
    he.integral_comp E.measurableEmbedding I
  have eJ : (∫ y, J (E y) ∂μ) = ∫ y, J y ∂μ :=
    he.integral_comp E.measurableEmbedding J
  have hE (y : V × X) : E y = (y.2.1, y.1, y.2.2) := rfl
  have hi' : Integrable (fun y => I (E y)) μ := he.integrable_comp_of_integrable hi
  have hj' : Integrable (fun y => J (E y)) μ := he.integrable_comp_of_integrable hj
  have eq := Cutoff.signedWeakCollision_eq_add_inputDifference_productDifference
    (K.angularTruncation ε) φ g H T
    (by simpa only [I, B, p, W, w, hE, CollisionKernel.angularKernel_B, mul_comm (g _)] using hi')
    (by simpa only [J, B, q, W, w, hE, CollisionKernel.angularKernel_B, mul_comm (g _)] using hj')
  calc
    _ = (∫ y, I (E y) ∂μ) + ∫ y, J (E y) ∂μ := by
      simpa only [I, J, B, p, q, W, w, hE, CollisionKernel.angularKernel_B, mul_comm (g _)]
        using eq
    _ = _ := by
      rw [eI, eJ, integral_prod _ hi, integral_prod _ hj]
      simp only [I, J, p, q, W, mul_smul, integral_smul]
      rfl

/-- For real test values, the cutoff product difference is the real iterated integral used
in the cancellation-kernel bound, with the real product `p = H · Re T`. -/
theorem HasAngularTailBound.partnerProductDifference_angularTruncation_eq_ofReal
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d => (φ ‖z‖ : ℂ)))
    (g : Vel d → ℝ) (H : 𝓢(Vel d, ℝ)) (T : 𝓢(Vel d, ℂ)) (hT : ∀ v, (T v).im = 0) :
    partnerProductDifference (K.angularTruncation ε) φ g H T =
      (↑(∫ vs, g vs * ∫ v, ∫ σ : sphere (0 : Vel d) 1,
        φ ‖v - vs‖ * (K.angularTruncation ε).ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
          (H (postVel v vs σ) * (T (postVel v vs σ)).re - H v * (T v).re)
        ∂sphereMeasure d) : ℂ) := by
  let X := Vel d × sphere (0 : Vel d) 1
  let w (vs : Vel d) (x : X) := postVel x.1 vs x.2
  let p (v : Vel d) := H v * (T v).re
  let B (vs : Vel d) (x : X) := φ ‖x.1 - vs‖ * (K.angularTruncation ε).ang
    (⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖)
  change (∫ vs, g vs • ∫ x : X, B vs x • (H (w vs x) • T (w vs x) - H x.1 • T x.1)
      ∂volume.prod (sphereMeasure d)) =
    (↑(∫ vs, g vs * ∫ v, ∫ σ : sphere (0 : Vel d) 1,
      B vs (v, σ) * (p (w vs (v, σ)) - p v) ∂sphereMeasure d) : ℂ)
  let μ : Measure X := volume.prod (sphereMeasure d)
  have hP (v : Vel d) : H v • T v = (p v : ℂ) := by
    have hr : ((T v).re : ℂ) = T v := Complex.ext (by simp) (by simp [hT v])
    change H v • T v = ((H v * (T v).re : ℝ) : ℂ)
    rw [Complex.ofReal_mul, hr, Complex.real_smul]
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun vs => ?_)
  dsimp only
  rw [Complex.ofReal_mul, Complex.real_smul]
  congr 1
  have hw : Continuous (w vs) := by
    change Continuous (fun x : Vel d × sphere (0 : Vel d) 1 => postVel x.1 vs x.2)
    unfold postVel
    fun_prop
  have hp : Continuous p := H.continuous.mul (Complex.continuous_re.comp T.continuous)
  let M := SchwartzMap.seminorm ℝ 0 0 H * SchwartzMap.seminorm ℝ 0 0 T
  have hMp (v : Vel d) : |p v| ≤ M := by
    rw [show p v = H v * (T v).re from rfl, abs_mul, ← Real.norm_eq_abs (H v)]
    exact mul_le_mul (SchwartzMap.norm_le_seminorm ℝ H v)
      ((Complex.abs_re_le_norm _).trans (SchwartzMap.norm_le_seminorm ℝ T v))
      (abs_nonneg _) (apply_nonneg _ _)
  have hdiff (x : X) : |p (w vs x) - p x.1| ≤ 2 * M := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hMp _) (hMp _))
  have hi := h.integrable_cutoff_mul_bounded hd hε hφ hΦ vs
    ((hp.comp hw).sub (hp.comp continuous_fst)).measurable hdiff
  have he : (∫ x : X, B vs x * (p (w vs x) - p x.1) ∂μ) =
      ∫ v, ∫ σ : sphere (0 : Vel d) 1, B vs (v, σ) * (p (w vs (v, σ)) - p v)
        ∂sphereMeasure d :=
    integral_prod _ hi
  rw [← he, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [hP, hP]
  change (↑(B vs x) : ℂ) * ((p (w vs x) : ℂ) - (p x.1 : ℂ)) = _
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]

end KineticTheory.Boltzmann.NonCutoff
