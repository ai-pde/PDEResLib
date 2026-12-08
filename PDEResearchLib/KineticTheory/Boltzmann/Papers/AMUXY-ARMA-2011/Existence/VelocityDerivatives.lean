import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.WeakConvolution
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.CompactSupport
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.JointLp
import PDEResearchLib.Toolkit.MeasureTheory.Lp.L2ProductConvergence

/-! # Velocity weak derivatives of square-integrable phase fields -/

open Filter MeasureTheory PDEResLib Set TopologicalSpace
open scoped ContDiff Convolution ENNReal Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA TimeDependent

local notation "V" => Vel 3
local notation "L²" => Lp ℝ 2 (volume : Measure V)

private theorem exists_subseq_tendsto_velocityL2 {F : ℕ → Phase → ℝ} {f : Phase → ℝ}
    (hF : ∀ n, MemLp (F n) 2 volume) (hf : MemLp f 2 volume)
    (hlim : Tendsto (fun n => eLpNorm (F n - f) 2 volume) atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ᵐ x : V,
      Tendsto (fun n => eLpNorm (fun v => F (m n) (x, v) - f (x, v)) 2 volume) atTop (𝓝 0) := by
  let e : Lp L² 2 (volume : Measure V) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure Phase) :=
    lpUncurry ℝ ENNReal.ofNat_ne_top
  let U (n : ℕ) := (hF n).toLp (F n)
  let u := hf.toLp f
  have hU : Tendsto U atTop (𝓝 u) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr (hlim.congr fun n => ?_)
    exact eLpNorm_congr_ae (((hF n).coeFn_toLp.sub hf.coeFn_toLp).symm)
  have hU' := (e.symm.continuous.tendsto u).comp hU
  obtain ⟨m, hm, h⟩ := (tendstoInMeasure_of_tendsto_Lp hU').exists_seq_tendsto_ae
  have hrep (n : ℕ) : ∀ᵐ x : V, (e.symm (U n) x : V → ℝ) =ᵐ[volume] fun v => F n (x, v) :=
    ((lpUncurry_symm_apply_ae ℝ ENNReal.ofNat_ne_top (U n)).and
      (Measure.ae_ae_of_ae_prod (hF n).coeFn_toLp)).mono fun _ hx => hx.1.trans hx.2
  have hu : ∀ᵐ x : V, (e.symm u x : V → ℝ) =ᵐ[volume] fun v => f (x, v) :=
    ((lpUncurry_symm_apply_ae ℝ ENNReal.ofNat_ne_top u).and
      (Measure.ae_ae_of_ae_prod hf.coeFn_toLp)).mono fun _ hx => hx.1.trans hx.2
  refine ⟨m, hm, ?_⟩
  filter_upwards [h, hu, ae_all_iff.mpr fun n => hrep (m n)] with x hx hfx hFx
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hx).congr fun n => ?_
  exact eLpNorm_congr_ae ((hFx n).sub hfx)

private theorem velocity_lineDeriv_of_mollify {f g : Phase → ℝ} (i : Fin 3)
    (h : HasWeakLineDeriv volume ⊤ f (phaseDirection (.inr i)) g) (hf : MemLp f 2 volume)
    (n : ℕ) (x : V) :
    HasWeakLineDeriv volume ⊤ (fun v => mollifyPhaseComponent n f (x, v))
      (EuclideanSpace.single i 1) (fun v => mollifyPhaseComponent n g (x, v)) := by
  let b := phaseMollifierBump n
  let j : V →L[ℝ] Phase := ContinuousLinearMap.inr ℝ V V
  let F := mollifyPhaseComponent n f
  have hF : ContDiff ℝ ∞ F :=
    b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed
      (hf.locallyIntegrable one_le_two)
  have hj : (fun v : V => (x, v)) = fun v => j v + (x, 0) := by
    funext v
    change (x, v) = (0, v) + (x, 0)
    rw [Prod.mk_add_mk, zero_add, add_zero]
  have hFs : ContDiff ℝ 1 (fun v => F (x, v)) :=
    (hF.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  refine (hasWeakLineDeriv_of_contDiffOn hFs.contDiffOn _).congr_ae EventuallyEq.rfl
    (ae_of_all _ fun v => ?_)
  change fderiv ℝ (fun v => F (x, v)) v (EuclideanSpace.single i 1) = _
  have he : HasFDerivAt (fun v : V => (x, v)) j v := by
    rw [hj]
    exact j.hasFDerivAt.add_const _
  have hc := fderiv_comp v (hF.differentiable (by simp) (x, v)) he.differentiableAt
  change fderiv ℝ (fun v => F (x, v)) v = _ at hc
  rw [hc, he.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ F (x, v) (phaseDirection (.inr i)) = _
  exact (fderiv_convolution_lsmul_apply_of_hasCompactSupport
    (b.contDiff_normed (n := 1)) b.hasCompactSupport_normed
    (hf.locallyIntegrable one_le_two) (x, v) _).trans
    (h.convolution_fderiv_apply_eq b.contDiff_normed (support_normed_subset_closedBall b)
      (by simp [shrinkOpens_top]))

/-- A velocity weak derivative on phase space restricts to almost every position
slice, provided both phase components are square integrable. -/
theorem ae_hasWeakLineDeriv_velocitySlice {f g : Phase → ℝ} (i : Fin 3)
    (h : HasWeakLineDeriv volume ⊤ f (phaseDirection (.inr i)) g)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∀ᵐ x : V, HasWeakLineDeriv volume ⊤ (fun v => f (x, v)) (EuclideanSpace.single i 1)
      (fun v => g (x, v)) := by
  have hLp {a : Phase → ℝ} (ha : MemLp a 2 volume) (n : ℕ) :
      MemLp (mollifyPhaseComponent n a) 2 volume := by
    let b := phaseMollifierBump n
    have hc : ContDiff ℝ ∞ (mollifyPhaseComponent n a) :=
      b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed
        (ha.locallyIntegrable one_le_two)
    exact ⟨hc.continuous.aestronglyMeasurable,
      (eLpNorm_normed_convolution_le b one_le_two ha.aestronglyMeasurable).trans_lt ha.2⟩
  have hLim {a : Phase → ℝ} (ha : MemLp a 2 volume) :
      Tendsto (fun n => eLpNorm (mollifyPhaseComponent n a - a) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub tendsto_phaseMollifierBump_rOut one_le_two
      ENNReal.ofNat_ne_top ha
  obtain ⟨m, hm, hU⟩ := exists_subseq_tendsto_velocityL2 (hLp hf) hf (hLim hf)
  obtain ⟨l, hl, hW⟩ := exists_subseq_tendsto_velocityL2
    (fun n => hLp hg (m n)) hg ((hLim hg).comp hm.tendsto_atTop)
  let finite : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  filter_upwards [hU, hW, ae_memLp_prodMk_left finite hf, ae_memLp_prodMk_left finite hg,
    ae_all_iff.mpr fun n => ae_memLp_prodMk_left finite (hLp hf (m (l n))),
    ae_all_iff.mpr fun n => ae_memLp_prodMk_left finite (hLp hg (m (l n)))]
      with x hx hy hfx hgx hux hwx
  rw [hasWeakLineDeriv_iff_integral]
  refine ⟨(hfx.locallyIntegrable one_le_two).locallyIntegrableOn _,
    (hgx.locallyIntegrable one_le_two).locallyIntegrableOn _, fun φ => ?_⟩
  let v : V := EuclideanSpace.single i 1
  have hφ := φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    (p := (2 : ℝ≥0∞)) (μ := (volume : Measure V))
  have hDφc : Continuous (fun z => fderiv ℝ φ z v) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφ : MemLp (fun z => fderiv ℝ φ z v) 2 volume :=
    hDφc.memLp_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)
  have hL := L2Convergence.tendsto_integral_mul (fun _ => hDφ) hux hDφ hfx
    (by simp) (hx.comp hl.tendsto_atTop)
  have hR := L2Convergence.tendsto_integral_mul (fun _ => hφ) hwx hφ hgx
    (by simp) hy
  exact tendsto_nhds_unique hL (hR.neg.congr fun n =>
    ((velocity_lineDeriv_of_mollify i h hf (m (l n)) x).integral_fderiv_smul_eq φ).symm)

end KineticTheory.Boltzmann.AMUXY.ARMA
