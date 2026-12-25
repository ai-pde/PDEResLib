import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SmallOutput.SmallOutputRemainder
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedInput.SeparatedCutoffAssembly

/-!
# Cutoff decomposition at a fixed displacement scale
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The sharp displacement cutoff in the first-order test term. -/
def smallDisplacementIndicator (a : ℝ) : ℝ := if a ≤ 1 then 1 else 0

/-- Decompose the cutoff test difference as in He, Lemma 2.2. The averaged
linear term uses (v-v'), which accounts for the minus sign. -/
theorem HasAngularTailBound.enorm_cutoff_signedWeakCollision_add_firstOrder_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d => (φ ‖z‖ : ℂ)))
    {g : Vel d → ℝ} (hg : Integrable g) (H T : 𝓢(Vel d, ℝ)) :
    let U (z : Vel d) := ∫ σ : sphere (0 : Vel d) 1,
      ((K.angularTruncation ε).ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
        smallDisplacementIndicator (L * ‖postVelStar z 0 σ‖)) • postVelStar z 0 σ ∂sphereMeasure d
    ‖Cutoff.signedWeakCollision (K.angularTruncation ε) φ g H T +
      ∫ v : Vel d, ∫ vs : Vel d, φ ‖v - vs‖ * g vs * H v * fderiv ℝ T v (U (v - vs))‖ₑ ≤
      ∫⁻ vs : Vel d, ∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal ((K.angularTruncation ε).ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) *
          (‖φ ‖v - vs‖‖ₑ * ‖H v‖ₑ * (‖g vs‖ₑ *
            ‖cutoffTestRemainder T L⁻¹ v (postVel v vs σ)‖ₑ)) ∂sphereMeasure d := by
  intro U
  let V := Vel d
  let S := sphere (0 : V) 1
  let X := V × V × S
  let ν : Measure V := volume
  let τ := sphereMeasure d
  let μ : Measure X := ν.prod (ν.prod τ)
  let K' := K.angularTruncation ε
  let pre (x : X) := x.2.1
  let w (x : X) := postVel (pre x) x.1 x.2.2
  let rel (x : X) := pre x - x.1
  let B (x : X) := K'.ang (⟪rel x, (x.2.2 : V)⟫ / ‖rel x‖)
  let c (x : X) := g x.1 * (φ ‖rel x‖ * B x)
  let E : Set X := {x | ‖w x - pre x‖ ≤ L⁻¹}
  let D (x : X) := H (pre x) * (T (w x) - T (pre x))
  let Td := SchwartzMap.fderivCLM ℝ V ℝ T
  let J (x : X) := H (pre x) * ((Td (pre x)) (w x - pre x))
  let A (x : X) := E.indicator J x
  let I (x : X) := c x * D x
  let F (x : X) := c x * A x
  let R (x : X) := I x - F x
  have hv : Continuous pre := continuous_snd.fst
  have hw : Continuous w := by unfold w pre postVel; fun_prop
  have hE : MeasurableSet E :=
    measurableSet_le (hw.sub hv).norm.measurable measurable_const
  have hD : Continuous D := (H.continuous.comp hv).mul
    ((T.continuous.comp hw).sub (T.continuous.comp hv))
  have hJ : Continuous J := (H.continuous.comp hv).mul
    ((Td.continuous.comp hv).clm_apply (hw.sub hv))
  have hA : Measurable A := hJ.measurable.indicator hE
  have hInt {p : X → ℝ} (hp : Measurable p) {M : ℝ} (hM : ∀ x, ‖p x‖ ≤ M) :
      Integrable (fun x => c x * p x) μ := by
    have hh := h.integrable_cutoff_mul_partner_mul_bounded hd hε hφ hΦ hg
      (p := fun x => (p x : ℂ)) hp.complex_ofReal (fun x => by simpa using hM x)
    exact (Complex.reCLM.integrable_comp hh).congr (ae_of_all _ fun x => by
      simp [c, B, rel, pre, K', Complex.real_smul])
  have hi : Integrable I μ := by
    apply hInt hD.measurable (M := SchwartzMap.seminorm ℝ 0 0 H *
      (2 * SchwartzMap.seminorm ℝ 0 0 T))
    intro x
    rw [show D x = H (pre x) * (T (w x) - T (pre x)) from rfl, norm_mul]
    exact mul_le_mul (SchwartzMap.norm_le_seminorm ℝ H _) ((norm_sub_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (SchwartzMap.norm_le_seminorm ℝ T _) (SchwartzMap.norm_le_seminorm ℝ T _)))
      (norm_nonneg _) (apply_nonneg _ _)
  have hF : Integrable F μ := by
    apply hInt hA (M := SchwartzMap.seminorm ℝ 0 0 H *
      (SchwartzMap.seminorm ℝ 0 0 Td * L⁻¹))
    intro x
    by_cases hx : x ∈ E
    · rw [show A x = J x from indicator_of_mem hx _, show J x = _ from rfl, norm_mul]
      exact mul_le_mul (SchwartzMap.norm_le_seminorm ℝ H _)
        (((Td (pre x)).le_opNorm _).trans (mul_le_mul
          (SchwartzMap.norm_le_seminorm ℝ Td _) (show ‖w x - pre x‖ ≤ L⁻¹ from hx)
          (norm_nonneg _) (apply_nonneg _ _))) (norm_nonneg _) (apply_nonneg _ _)
    · rw [show A x = 0 from indicator_of_notMem hx _, norm_zero]
      exact mul_nonneg (apply_nonneg _ _) (mul_nonneg (apply_nonneg _ _) (inv_nonneg.mpr hL.le))
  have hR : Integrable R μ := hi.sub hF
  let e : X ≃ᵐ X :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl S)).trans
        MeasurableEquiv.prodAssoc)
  have he : MeasurePreserving e μ μ := by
    have ha := measurePreserving_prodAssoc ν ν τ
    have hb := (Measure.measurePreserving_swap (μ := ν) (ν := ν)).prod (MeasurePreserving.id τ)
    exact ha.comp (hb.comp (ha.symm MeasurableEquiv.prodAssoc))
  have hswap (f : X → ℝ) (hf : Integrable f μ) :
      (∫ x : X, f x ∂μ) = ∫ v : V, ∫ vs : V, ∫ σ : S, f (vs, v, σ) ∂τ := by
    rw [← he.integral_comp e.measurableEmbedding f]
    refine (integral_prod _ (he.integrable_comp_of_integrable hf)).trans ?_
    apply integral_congr_ae
    filter_upwards [(he.integrable_comp_of_integrable hf).prod_right_ae] with v hv
    exact integral_prod _ hv
  have hIeq : Cutoff.signedWeakCollision K' φ g H T = ∫ x : X, I x ∂μ := by
    rw [hswap I hi]
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs => ?_))
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [I, D, c, B, rel, pre, w, CollisionKernel.B,
      CollisionKernel.angularKernel, one_mul, smul_eq_mul]
    ring
  have hFeq (v vs : V) : (∫ σ : S, F (vs, v, σ) ∂τ) =
      -(φ ‖v - vs‖ * g vs * H v * fderiv ℝ T v (U (v - vs))) := by
    let z := v - vs
    let d (σ : S) := postVelStar z 0 σ
    let a (σ : S) := K'.ang (⟪z, (σ : V)⟫ / ‖z‖) *
      smallDisplacementIndicator (L * ‖d σ‖)
    have hgrad := K.isGradCutoff_angularTruncation (h.hasFiniteMomentumTransfer hd hs) hε
    have hb := hgrad.angularKernel.integrable_B z
    have ha : Integrable a τ := by
      have hm : MeasurableSet {σ : S | L * ‖d σ‖ ≤ 1} := by
        apply measurableSet_le _ measurable_const
        unfold d postVelStar
        fun_prop
      refine (hb.indicator hm).congr (ae_of_all _ fun σ => ?_)
      by_cases hc : L * ‖d σ‖ ≤ 1
      · rw [indicator_of_mem (show σ ∈ {i : S | L * ‖d i‖ ≤ 1} from hc)]
        simp [a, smallDisplacementIndicator, CollisionKernel.B, CollisionKernel.angularKernel,
          K', hc]
      · rw [indicator_of_notMem (show σ ∉ {i : S | L * ‖d i‖ ≤ 1} from hc)]
        simp [a, smallDisplacementIndicator, hc]
    have hai : Integrable (fun σ : S => a σ • d σ) τ := by
      refine ha.smul_bdd ‖z‖ (by unfold d postVelStar; fun_prop) (ae_of_all _ fun σ => ?_)
      exact norm_postVelStar_zero_le z (norm_eq_of_mem_sphere σ)
    have hform (σ : S) : F (vs, v, σ) =
        -(φ ‖z‖ * g vs * H v) * (Td v) (a σ • d σ) := by
      have hw : postVel v vs σ - v = -d σ := postVel_sub_self_eq_neg v vs σ
      have hc : ‖d σ‖ ≤ L⁻¹ ↔ L * ‖d σ‖ ≤ 1 := by
        rw [← one_div, le_div_iff₀ hL, mul_comm]
      simp only [F, A, E, c, B, J, rel, pre, w, a, K', Set.indicator_apply, Set.mem_setOf_eq,
        hw, norm_neg, hc, map_neg, map_smul, smul_eq_mul, smallDisplacementIndicator]
      split_ifs <;> ring
    rw [integral_congr_ae (ae_of_all _ hform), integral_const_mul,
      (Td v).integral_comp_comm hai]
    change -(φ ‖z‖ * g vs * H v) * fderiv ℝ T v (U z) = _
    ring
  rw [hIeq, show (∫ v : V, ∫ vs : V, φ ‖v - vs‖ * g vs * H v *
      fderiv ℝ T v (U (v - vs))) = -(∫ x : X, F x ∂μ) by
        rw [hswap F hF]
        simp_rw [hFeq, integral_neg, neg_neg]]
  rw [← sub_eq_add_neg, ← integral_sub hi hF]
  apply (enorm_integral_le_lintegral_enorm _).trans
  rw [lintegral_prod _ hR.aestronglyMeasurable.enorm]
  refine lintegral_mono_ae ?_
  filter_upwards [hR.prod_right_ae] with vs hvs
  rw [lintegral_prod _ hvs.aestronglyMeasurable.enorm]
  refine lintegral_mono fun v => lintegral_mono fun σ => ?_
  let x : X := (vs, v, σ)
  have heq : R x = c x * H (pre x) * cutoffTestRemainder T L⁻¹ (pre x) (w x) := by
    have hTd : Td (pre x) = fderiv ℝ T (pre x) := rfl
    simp only [R, I, F, D, J, A, E, Set.indicator_apply, Set.mem_setOf_eq, cutoffTestRemainder]
    split_ifs <;> (try rw [hTd]) <;> ring
  rw [heq, enorm_mul, enorm_mul]
  simp only [c, enorm_mul, Real.enorm_eq_ofReal (K'.ang_nonneg _), B, rel, pre, w]
  exact le_of_eq (by ac_rfl)

end KineticTheory.Boltzmann.NonCutoff
