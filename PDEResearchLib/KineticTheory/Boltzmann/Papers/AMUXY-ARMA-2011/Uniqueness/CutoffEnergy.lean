import PDEResearchLib.Toolkit.ODE.GronwallIntegral
import PDEResearchLib.Toolkit.PDE.WeakSolutions.TestedWeakForm
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.DuhamelMildSolutionTimeDependent

/-! # The energy identity after removing the spatial cutoff -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

/-- Pass to the limit in the scalar energy identities of regularizations of a given solution.
The tested work of the sources converges in its time primitive. -/
theorem ae_norm_sq_eq_of_cutoff_energy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} (hT : 0 < T) {u₀ : H} {u : ℝ → H} {work : ℝ → ℝ}
    (hwork : IntegrableOn work (Ioo 0 T))
    {P : ℕ → H →L[ℝ] H} (hP : ∀ v : H, Tendsto (fun n => P n v) atTop (𝓝 v))
    {workN : ℕ → ℝ → ℝ}
    (hN : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖P n (u t)‖ ^ 2 = ‖P n u₀‖ ^ 2 + 2 * ∫ s in 0..t, workN n s)
    (hlim : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Tendsto (fun n => ∫ s in 0..t, workN n s) atTop (𝓝 (∫ s in 0..t, work s))) :
    ∃ E : ℝ → ℝ, ContinuousOn E (Icc 0 T) ∧
      (E =ᵐ[volume.restrict (Ioo 0 T)] fun t => ‖u t‖ ^ 2) ∧
      ∀ t ∈ Icc 0 T, E t = ‖u₀‖ ^ 2 + 2 * ∫ s in 0..t, work s := by
  let E (t : ℝ) := ‖u₀‖ ^ 2 + 2 * ∫ s in 0..t, work s
  have hi : IntegrableOn work (Icc 0 T) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hc := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T)
    (show IntegrableOn work (uIcc 0 T) by rwa [uIcc_of_le hT.le])
  rw [uIcc_of_le hT.le] at hc
  refine ⟨E, continuousOn_const.add (hc.const_mul 2), ?_, fun _ _ => rfl⟩
  filter_upwards [ae_all_iff.mpr hN, hlim] with t ht hl
  exact (tendsto_nhds_unique ((hP (u t)).norm.pow 2 |>.congr ht)
    (((hP u₀).norm.pow 2).add (hl.const_mul 2))).symm

/-- The energy identity of a regularized field follows from its evolution in a Gelfand triple.
This only invokes the time energy theorem on the regularized field. -/
theorem ae_norm_sq_eq_of_regularized_weakTimeDerivative
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : GelfandTriple V H) {T : ℝ} (hT : 0 < T)
    {u : ℝ → V} {w : ℝ → StrongDual ℝ V} {u₀ : H}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hw : MemLp w 2 (volume.restrict (Ioo 0 T)))
    {S : Set V} (hS : Dense (Submodule.span ℝ S : Set V))
    (hTest : ∀ v ∈ S, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t ≥ T, η t = 0) →
      -(∫ t in Ioo 0 T, G.jι (u t) v * deriv η t) =
        η 0 * ⟪u₀, G.ι v⟫ + ∫ t in Ioo 0 T, w t v * η t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖G.ι (u t)‖ ^ 2 = ‖u₀‖ ^ 2 + 2 * ∫ s in 0..t, w s (u s) := by
  have hm := G.memW_of_forall_weak_initial hT hS (by norm_num) (by norm_num) hu hw u₀ hTest
  obtain ⟨U, hU, hUae, hE⟩ := hm.exists_continuousOn_norm_sq_eq hT
  have h₀ := G.eq_left_of_forall_weak_initial hT hS hU hUae (hw.integrable (by norm_num))
    u₀ hTest
  filter_upwards [hUae, ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [← ht, hE 0 ⟨le_rfl, hT.le⟩ t (Ioo_subset_Icc_self htI), h₀]

/-- The zero-initial-data energy estimate allows an integrable coefficient, as needed
for the time-dependent velocity bound in Proposition 4.11. -/
theorem ae_eq_zero_of_energy_work_le
    {H : Type*} [NormedAddCommGroup H] {T : ℝ} (hT : 0 < T)
    {u : ℝ → H} {E k work : ℝ → ℝ}
    (hE : ContinuousOn E (Icc 0 T))
    (hEu : E =ᵐ[volume.restrict (Ioo 0 T)] fun t => ‖u t‖ ^ 2)
    (hEq : ∀ t ∈ Icc 0 T, E t = 2 * ∫ s in 0..t, work s)
    (hk : IntegrableOn k (Ioo 0 T)) (hw : IntegrableOn work (Ioo 0 T))
    (hk₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ k t)
    (hwork : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 2 * work t ≤ k t * ‖u t‖ ^ 2) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t = 0 := by
  have hk' : IntervalIntegrable k volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hw' : IntervalIntegrable work volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hkE := hk'.mul_continuousOn (by rwa [uIcc_of_le hT.le])
  rw [restrict_Ioo_eq_restrict_Icc] at hk₀ hwork hEu
  have hle : ∀ t ∈ Icc 0 T, E t ≤ ∫ s in 0..t, k s * E s := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right ht.2
    rw [hEq t ht, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict ht.1
      ((hw'.mono_set hsub).const_mul 2) (hkE.mono_set hsub) ?_
    refine ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) ?_
    filter_upwards [hwork, hEu] with s hs he
    rwa [he]
  rw [restrict_Ioo_eq_restrict_Icc]
  filter_upwards [hEu, ae_restrict_mem measurableSet_Icc] with t he ht
  exact norm_eq_zero.mp (by
    have hh := nonpos_of_le_integral_mul hk' hk₀ hkE hle ht
    rw [he] at hh
    nlinarith [sq_nonneg ‖u t‖])

/-- Grönwall applies directly to an almost-everywhere energy identity by
taking the continuous representative given by the time primitive. -/
theorem ae_eq_zero_of_ae_energy_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : ℝ} (hT : 0 < T) {u : ℝ → H} {k work : ℝ → ℝ}
    (hEq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u t‖ ^ 2 = 2 * ∫ s in 0..t, work s)
    (hk : IntegrableOn k (Ioo 0 T)) (hw : IntegrableOn work (Ioo 0 T))
    (hk₀ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ k t)
    (hwork : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 2 * work t ≤ k t * ‖u t‖ ^ 2) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t = 0 := by
  obtain ⟨E, hE, hEu, he⟩ := ae_norm_sq_eq_of_cutoff_energy hT (u₀ := (0 : H))
    (P := fun _ => ContinuousLinearMap.id ℝ H) (workN := fun _ => work) hw
    (fun _ => tendsto_const_nhds) (fun _ => by simpa using hEq)
    (ae_of_all _ fun _ => tendsto_const_nhds)
  exact ae_eq_zero_of_energy_work_le hT hE hEu (by simpa using he) hk hw hk₀ hwork

end KineticTheory.Boltzmann.AMUXY.ARMA
