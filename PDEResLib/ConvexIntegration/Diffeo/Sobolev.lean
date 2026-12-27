import PDEResLib.ConvexIntegration.Diffeo.Pullback
import PDEResLib.ConvexIntegration.Scheme.StepEstimatesLp

/-!
# `W^{1,p}` bounds for compositions with a diffeomorphism and for pullbacks

For `Φ : SDiff ι` with inverse `Ψ` and a `C¹` periodic vector field `G`,

  `‖Φ^* G‖_{W^{1,p}} ≤ (‖DΨ‖ + |ι| ‖DΦ‖ (‖DΨ‖ + ‖D²Ψ‖)) (‖G‖_{L^p} + ‖DG‖_{L^p})`

(`SDiff.w1pNorm_pullback_le`), where all norms of `Φ, Ψ` are `C⁰` norms. This is the estimate
behind Lemma 5.6 of Modena–Székelyhidi (2019): the `W^{1,p}` norm of the perturbation
`w = Σ (DΦᵢ)⁻¹ W(λΦᵢ)` is controlled by the `W^{1,p}` norm of the Mikado fields, with constants
depending only on the flow maps. Also: `‖DG‖_{L^p} ≤ Σᵢ ‖∂ᵢ G‖_{L^p}`
(`Torus.eLpNorm_fderiv_le_sum_pd`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Torus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `‖L‖ ≤ Σᵢ ‖L eᵢ‖` for a linear map on `ℝ^ι` with the sup norm. -/
theorem norm_clm_le_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (ι → ℝ) →L[ℝ] E) : ‖L‖ ≤ ∑ i, ‖L (Pi.single i 1)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ i, v i • (Pi.single i 1 : ι → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)

/-- `‖DG‖_{L^p} ≤ Σᵢ ‖∂ᵢ G‖_{L^p}` for a `C¹` map `G`. -/
theorem eLpNorm_fderiv_le_sum_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : (ι → ℝ) → E} (hG : ContDiff ℝ 1 G) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fderiv ℝ G) p (vol ι) ≤ ∑ i, eLpNorm (pd i G) p (vol ι) := by
  have hc : ∀ i, Continuous (pd i G) := fun i => continuous_pd hG le_rfl i
  calc eLpNorm (fderiv ℝ G) p (vol ι)
      ≤ eLpNorm (∑ i, fun x => ‖pd i G x‖) p (vol ι) := by
        refine eLpNorm_mono (hG.continuous_fderiv one_ne_zero).aestronglyMeasurable fun x => ?_
        rw [Finset.sum_apply, Real.norm_eq_abs,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
        exact norm_clm_le_sum _
    _ ≤ ∑ i, eLpNorm (fun x => ‖pd i G x‖) p (vol ι) :=
        eLpNorm_sum_le hp
    _ = ∑ i, eLpNorm (pd i G) p (vol ι) :=
      Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hc i).aestronglyMeasurable

namespace SDiff

variable (Φ : SDiff ι)

omit [DecidableEq ι] in
/-- The derivative of the pullback:
`‖D(Φ^* G)(x)‖ ≤ ‖DΨ‖ ‖DΦ‖ ‖DG(Φ x)‖ + ‖D²Ψ‖ ‖DΦ‖ ‖G(Φ x)‖`. -/
theorem norm_fderiv_pullback_le {G : (ι → ℝ) → ι → ℝ} (hGc : ContDiff ℝ 1 G) (x : ι → ℝ) :
    ‖fderiv ℝ (Φ.pullback G) x‖
      ≤ Φ.normDinv * Φ.normD * ‖fderiv ℝ G (Φ x)‖ + Φ.normD2inv * Φ.normD * ‖G (Φ x)‖ := by
  have hGd : Differentiable ℝ G := hGc.differentiable one_ne_zero
  have hc : Differentiable ℝ fun y => fderiv ℝ Φ.invFun (Φ y) :=
    (Φ.contDiff_fderiv_invFun.differentiable (by simp)).comp Φ.differentiable
  have hu : Differentiable ℝ fun y => G (Φ y) := hGd.comp Φ.differentiable
  have h := fderiv_clm_apply (hc x) (hu x)
  have e : Φ.pullback G = fun y => fderiv ℝ Φ.invFun (Φ y) (G (Φ y)) := rfl
  rw [e, h]
  have h1 : ‖(fderiv ℝ Φ.invFun (Φ x)).comp (fderiv ℝ (fun y => G (Φ y)) x)‖
      ≤ Φ.normDinv * (Φ.normD * ‖fderiv ℝ G (Φ x)‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (Φ.norm_fderiv_invFun_le _) (Φ.norm_fderiv_comp_le hGd x) (norm_nonneg _)
        Φ.normDinv_nonneg)
  have h2 : ‖(fderiv ℝ (fun y => fderiv ℝ Φ.invFun (Φ y)) x).flip (G (Φ x))‖
      ≤ Φ.normD2inv * Φ.normD * ‖G (Φ x)‖ := by
    refine ((fderiv ℝ (fun y => fderiv ℝ Φ.invFun (Φ y)) x).flip.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (Φ.norm_fderiv_comp_le (Φ.contDiff_fderiv_invFun.differentiable (by simp)) x).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Φ.norm_fderiv_fderiv_invFun_le _) Φ.normD_nonneg
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ Φ.normDinv * (Φ.normD * ‖fderiv ℝ G (Φ x)‖) + Φ.normD2inv * Φ.normD * ‖G (Φ x)‖ :=
        add_le_add h1 h2
    _ = _ := by ring

/-- **`W^{1,p}` bound for the pullback.** -/
theorem w1pNorm_pullback_le {G : (ι → ℝ) → ι → ℝ} (hG : IsPeriodic G) (hGc : ContDiff ℝ 1 G)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ConvexIntegration.w1pNorm p (Φ.pullback G)
      ≤ (Φ.normDinv + Fintype.card ι * Φ.normD * (Φ.normDinv + Φ.normD2inv))
        * ((eLpNorm G p (vol ι)).toReal + (eLpNorm (fderiv ℝ G) p (vol ι)).toReal) := by
  set A := (eLpNorm G p (vol ι)).toReal with hA
  set B := (eLpNorm (fderiv ℝ G) p (vol ι)).toReal with hB
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hGfin : eLpNorm G p (vol ι) ≠ ⊤ := hG.eLpNorm_ne_top hGc.continuous p
  have hDGfin : eLpNorm (fderiv ℝ G) p (vol ι) ≠ ⊤ :=
    hG.fderiv.eLpNorm_ne_top (hGc.continuous_fderiv one_ne_zero) p
  have hN1 := Φ.normDinv_nonneg
  have hN2 := Φ.normD_nonneg
  have hN3 := Φ.normD2inv_nonneg
  -- the `L^p` part
  have h0 : (eLpNorm (Φ.pullback G) p (vol ι)).toReal ≤ Φ.normDinv * A := by
    have h := Φ.eLpNorm_pullback_le_of_continuous hG hGc.continuous hp
    calc (eLpNorm (Φ.pullback G) p (vol ι)).toReal
        ≤ (ENNReal.ofReal Φ.normDinv * eLpNorm G p (vol ι)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfin) h
      _ = Φ.normDinv * A := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN1]
  -- the derivative part
  have hi : ∀ i, (eLpNorm (pd i (Φ.pullback G)) p (vol ι)).toReal
      ≤ Φ.normDinv * Φ.normD * B + Φ.normD2inv * Φ.normD * A := by
    intro i
    have hpt : ∀ x, ‖pd i (Φ.pullback G) x‖
        ≤ Φ.normDinv * Φ.normD * ‖fderiv ℝ G (Φ x)‖ + Φ.normD2inv * Φ.normD * ‖G (Φ x)‖ := by
      intro x
      refine ((fderiv ℝ (Φ.pullback G) x).le_opNorm _).trans ?_
      rw [Pi.norm_single, norm_one, mul_one]
      exact Φ.norm_fderiv_pullback_le hGc x
    have hm1 : AEStronglyMeasurable (fun x => fderiv ℝ G (Φ x)) (vol ι) :=
      ((hGc.continuous_fderiv one_ne_zero).comp Φ.continuous).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x => G (Φ x)) (vol ι) :=
      (hGc.continuous.comp Φ.continuous).aestronglyMeasurable
    have e1 : eLpNorm (fun x => Φ.normDinv * Φ.normD * ‖fderiv ℝ G (Φ x)‖) p (vol ι)
        = ENNReal.ofReal (Φ.normDinv * Φ.normD) * eLpNorm (fderiv ℝ G) p (vol ι) := by
      have : (fun x => Φ.normDinv * Φ.normD * ‖fderiv ℝ G (Φ x)‖)
          = (Φ.normDinv * Φ.normD) • fun x => ‖fderiv ℝ G (Φ x)‖ := rfl
      rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity),
        eLpNorm_norm _ hm1,
        Φ.eLpNorm_comp_of_continuous hG.fderiv (hGc.continuous_fderiv one_ne_zero) hp]
    have e2 : eLpNorm (fun x => Φ.normD2inv * Φ.normD * ‖G (Φ x)‖) p (vol ι)
        = ENNReal.ofReal (Φ.normD2inv * Φ.normD) * eLpNorm G p (vol ι) := by
      have : (fun x => Φ.normD2inv * Φ.normD * ‖G (Φ x)‖)
          = (Φ.normD2inv * Φ.normD) • fun x => ‖G (Φ x)‖ := rfl
      rw [this, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity),
        eLpNorm_norm _ hm2,
        Φ.eLpNorm_comp_of_continuous hG hGc.continuous hp]
    have hle : eLpNorm (pd i (Φ.pullback G)) p (vol ι)
        ≤ ENNReal.ofReal (Φ.normDinv * Φ.normD) * eLpNorm (fderiv ℝ G) p (vol ι)
          + ENNReal.ofReal (Φ.normD2inv * Φ.normD) * eLpNorm G p (vol ι) := by
      calc eLpNorm (pd i (Φ.pullback G)) p (vol ι)
          ≤ eLpNorm (fun x => Φ.normDinv * Φ.normD * ‖fderiv ℝ G (Φ x)‖
              + Φ.normD2inv * Φ.normD * ‖G (Φ x)‖) p (vol ι) :=
            eLpNorm_mono_real (continuous_pd (Φ.contDiff_pullback (k := 1) hGc) le_rfl i).aestronglyMeasurable
              hpt
        _ ≤ eLpNorm (fun x => Φ.normDinv * Φ.normD * ‖fderiv ℝ G (Φ x)‖) p (vol ι)
            + eLpNorm (fun x => Φ.normD2inv * Φ.normD * ‖G (Φ x)‖) p (vol ι) :=
            eLpNorm_add_le hp1
        _ = _ := by rw [e1, e2]
    have hfin1 : ENNReal.ofReal (Φ.normDinv * Φ.normD) * eLpNorm (fderiv ℝ G) p (vol ι) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDGfin
    have hfin2 : ENNReal.ofReal (Φ.normD2inv * Φ.normD) * eLpNorm G p (vol ι) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfin
    calc (eLpNorm (pd i (Φ.pullback G)) p (vol ι)).toReal
        ≤ (ENNReal.ofReal (Φ.normDinv * Φ.normD) * eLpNorm (fderiv ℝ G) p (vol ι)
          + ENNReal.ofReal (Φ.normD2inv * Φ.normD) * eLpNorm G p (vol ι)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) hle
      _ = Φ.normDinv * Φ.normD * B + Φ.normD2inv * Φ.normD * A := by
          rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [ConvexIntegration.w1pNorm_eq_of_contDiff p (Φ.contDiff_pullback (k := 1) hGc)]
  have hsum : ∑ i, (eLpNorm (pd i (Φ.pullback G)) p (vol ι)).toReal
      ≤ Fintype.card ι * (Φ.normDinv * Φ.normD * B + Φ.normD2inv * Φ.normD * A) := by
    calc ∑ i, (eLpNorm (pd i (Φ.pullback G)) p (vol ι)).toReal
        ≤ ∑ _i : ι, (Φ.normDinv * Φ.normD * B + Φ.normD2inv * Φ.normD * A) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith [mul_nonneg hc (mul_nonneg hN2 (mul_nonneg hN1 hA0)),
    mul_nonneg hc (mul_nonneg hN2 (mul_nonneg hN3 hB0)), mul_nonneg hN1 hB0]

end SDiff

end Torus
