import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.LionsMagenes

/-! # Time smoothing for the negative-part test in (7.15) -/

open MeasureTheory Set Filter TopologicalSpace Topology PDEResLib PDEResLib.TimeDependent
open scoped ENNReal Convolution ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Time mollification of a solution and its dual derivative on the
closed interval, using the reflections in the energy identity. -/
theorem exists_sign_test_time_approximation {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : GelfandTriple V H} {T : ℝ} {u : ℝ → V} {w : ℝ → StrongDual ℝ V}
    (hT : 0 < T) (h : G.MemW 0 T 2 2 u w) :
    let ν := volume.restrict (Ioo 0 T)
    ∃ (v v' : ℕ → ℝ → V) (z : ℕ → ℝ → StrongDual ℝ V),
      (∀ n t, t ∈ Icc 0 T → HasDerivAt (v n) (v' n t) t ∧ G.jι (v' n t) = z n t) ∧
      (∀ n, ContinuousOn (v n) (Icc 0 T) ∧ ContinuousOn (v' n) (Icc 0 T) ∧
        ContinuousOn (z n) (Icc 0 T)) ∧
      Tendsto (fun n => eLpNorm (v n - u) 2 ν) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (z n - w) 2 ν) atTop (𝓝 0) := by
  intro ν
  have hR := h.comp_reflect hT (by norm_num)
  let uᵣ (t : ℝ) := u (reflect 0 T t)
  let wᵣ (t : ℝ) := reflectSign 0 T t • w (reflect 0 T t)
  let Ω : Opens ℝ := ⟨Ioo (2 * 0 - T) (2 * T - 0), isOpen_Ioo⟩
  have hu : LocallyIntegrableOn uᵣ Ω :=
    IntegrableOn.locallyIntegrableOn (hR.memLp.integrable (by norm_num))
  have hw : LocallyIntegrableOn wᵣ Ω :=
    IntegrableOn.locallyIntegrableOn (hR.memLp_deriv.integrable (by norm_num))
  let r (n : ℕ) := T / ((n + 2 : ℕ) : ℝ)
  have hr (n : ℕ) : 0 < r n := div_pos hT (by positivity)
  have hrT (n : ℕ) : r n < T := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))).mpr
    exact lt_mul_of_one_lt_right hT (by exact_mod_cast Nat.succ_lt_succ (Nat.zero_lt_succ n))
  let φ (n : ℕ) := bumpOfRadius ℝ (r n)
  have hφ (n : ℕ) : (φ n).rOut = r n := bumpOfRadius_rOut (hr n)
  have hrt : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 2)).congr
      fun n => (hφ n).symm
  have hK (n : ℕ) : Icc 0 T ⊆ shrinkOpens Ω (φ n).rOut := by
    intro t ht
    rw [SetLike.mem_coe, mem_shrinkOpens, hφ n, Real.closedBall_eq_Icc]
    intro x hx
    change 2 * 0 - T < x ∧ x < 2 * T - 0
    exact ⟨by linarith [hx.1, ht.1, hrT n], by linarith [hx.2, ht.2, hrT n]⟩
  let v (n : ℕ) := (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uᵣ
  let z (n : ℕ) := (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] wᵣ
  let v' (n : ℕ) (t : ℝ) := fderiv ℝ (v n) t 1
  have hv (n : ℕ) : ContDiffOn ℝ ∞ (v n) (shrinkOpens Ω (φ n).rOut) :=
    contDiffOn_normed_convolution (φ n) hu
  have hz (n : ℕ) : ContDiffOn ℝ ∞ (z n) (shrinkOpens Ω (φ n).rOut) :=
    contDiffOn_normed_convolution (φ n) hw
  have hv' (n : ℕ) : ContinuousOn (v' n) (Icc 0 T) :=
    (((hv n).continuousOn_fderiv_of_isOpen (shrinkOpens Ω _).isOpen (by simp)).clm_apply
      continuousOn_const).mono (hK n)
  refine ⟨v, v', z, ?_, fun n => ⟨(hv n).continuousOn.mono (hK n),
    hv' n, (hz n).continuousOn.mono (hK n)⟩, ?_, ?_⟩
  · intro n t ht
    have hxt := hK n ht
    have hopen : IsOpen (shrinkOpens Ω (φ n).rOut : Set ℝ) := (shrinkOpens Ω _).isOpen
    refine ⟨(((hv n).differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds hxt)).hasFDerivAt.hasDerivAt, ?_⟩
    have hφs := support_normed_subset_closedBall (μ := volume) (φ n)
    let dφ (x : ℝ) := fderiv ℝ ((φ n).normed volume) x 1
    have hcd : Continuous dφ :=
      ((φ n).contDiff_normed (n := 1)).continuous_fderiv one_ne_zero |>.clm_apply continuous_const
    have hds : Function.support dφ ⊆ Metric.closedBall 0 (φ n).rOut :=
      (Function.support_comp_subset (g := fun L : ℝ →L[ℝ] ℝ => L 1) rfl _).trans
        ((support_fderiv_subset ℝ).trans (closure_minimal hφs Metric.isClosed_closedBall))
    have hex := convolutionExistsAt_of_locallyIntegrableOn (ContinuousLinearMap.lsmul ℝ ℝ)
      hu hcd hds hxt (φ n).rOut_pos.le
    have hdv : v' n t = (dφ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uᵣ) t :=
      fderiv_normed_convolution_apply (φ n) hu hxt 1
    rw [hdv]
    have hj : G.jι ((dφ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uᵣ) t) =
        (dφ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => G.jι (uᵣ y))) t := by
      simp only [convolution_def]
      rw [← G.jι.integral_comp_comm hex.integrable]
      simp
    rw [hj]
    exact hR.hasWeakLineDeriv.convolution_fderiv_apply_eq (φ n).contDiff_normed hφs hxt
  · refine (tendsto_eLpNorm_restrict_normed_convolution_sub (Ω := Ω) isCompact_Icc
      (Icc_subset_Ioo_reflect hT) hrt (by norm_num) ENNReal.ofNat_ne_top hR.memLp).congr
      fun n => ?_
    rw [show ν = volume.restrict (Icc 0 T) from restrict_Ioo_eq_restrict_Icc]
    apply eLpNorm_congr_ae
    exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht => by
      change v n t - u (reflect 0 T t) = v n t - u t
      rw [reflect_of_mem_Icc ht]
  · refine (tendsto_eLpNorm_restrict_normed_convolution_sub (Ω := Ω) isCompact_Icc
      (Icc_subset_Ioo_reflect hT) hrt (by norm_num) ENNReal.ofNat_ne_top hR.memLp_deriv).congr
      fun n => ?_
    rw [show ν = volume.restrict (Icc 0 T) from restrict_Ioo_eq_restrict_Icc]
    apply eLpNorm_congr_ae
    exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht => by
      change z n t - reflectSign 0 T t • w (reflect 0 T t) = z n t - w t
      rw [reflect_of_mem_Icc ht, reflectSign_of_mem_Icc ht, one_smul]

end KineticTheory.Boltzmann.AMSY
