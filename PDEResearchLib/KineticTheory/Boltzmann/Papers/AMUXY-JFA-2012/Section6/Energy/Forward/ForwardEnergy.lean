import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.ViscosityLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.WeakEnergyLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Iteration.FrozenCorrection

/-!
# The forward energy inequality for the viscosity limit

The energy method of Section 6.1 starts from the identity (6.10),
`(1/2) d/dt E_N + ∑ (L ∂^α_x g, ∂^α_x g) = ∑ (∂^α_x Γ(g, g), ∂^α_x g)`. For the weak solutions of
the framework only an inequality is available, and only after passing to the limit. This file shows
that the framework solution obtained as the limit of the viscous approximations satisfies the
forward energy inequality `‖u(t)‖² + 2 ∫₀ᵗ ‖C u‖² ≤ ‖u₀‖² + 2 ∫₀ᵗ F(u)` for almost every `t`, when
the diagonal of the bilinear form is a squared norm `‖C u‖²` and the transport is exactly skew. Each
viscous solution satisfies the exact balance (`ViscousIdentity`), and the inequality passes to the
weak limit (`WeakEnergyLimit`).

## Main results

* `exists_weak_solution_forwardEnergy`: a weak solution with the forward inequality.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

variable {V W H Z : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  (P : LinearEvolutionData V W H)

/-- Restriction of time `L²` fields from `(0, T)` to `(0, t]`. -/
private abbrev energyRestrict (t : ℝ) : Lp W 2 P.μ →L[ℝ] Lp W 2 (P.μ.restrict (Ioc 0 t)) :=
  LpToLpRestrictCLM ℝ W ℝ P.μ 2 (Ioc 0 t)

/-- The continuous linear functional `u ↦ ∫₀ᵗ F(s)(u(s)) ds` on time `L²` fields. -/
private def integratedForce (F : ℝ → StrongDual ℝ W) (t : ℝ) : Lp W 2 P.μ →L[ℝ] ℝ :=
  ((innerSL ℝ (l2Rep (P.μ.restrict (Ioc 0 t)) F)).comp (energyRestrict P t))

/-- Evaluation of `integratedForce` as a time integral. -/
private theorem integratedForce_apply (F : ℝ → StrongDual ℝ W) (hF : MemLp F 2 P.μ)
    (t : ℝ) (ht : t ∈ Ioo 0 P.T) (u : Lp W 2 P.μ) :
    integratedForce P F t u = ∫ s in 0..t, F s (u s) := by
  have hμ : P.μ.restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) := by
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Ioo_right ht.2)]
  rw [integratedForce, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm,
    inner_l2Rep (hF.restrict (Ioc 0 t)), intervalIntegral.integral_of_le ht.1.le, ← hμ]
  exact integral_congr_ae ((LpToLpRestrictCLM_coeFn ℝ (Ioc 0 t) u).mono
    fun s hs => congrArg (F s) hs)

/-- The continuous linear map `u ↦ C u` restricted to `(0, t]`, whose squared norm is the integrated
dissipation. -/
private def integratedDissipation (C : W →L[ℝ] Z) (t : ℝ) :
    Lp W 2 P.μ →L[ℝ] Lp Z 2 (P.μ.restrict (Ioc 0 t)) :=
  (C.compLpL 2 (P.μ.restrict (Ioc 0 t))).comp (energyRestrict P t)

/-- The squared norm of `integratedDissipation` is `∫₀ᵗ ‖C u(s)‖² ds`. -/
private theorem integratedDissipation_sq (C : W →L[ℝ] Z)
    (t : ℝ) (ht : t ∈ Ioo 0 P.T) (u : Lp W 2 P.μ) :
    ‖integratedDissipation P C t u‖ ^ 2 = ∫ s in 0..t, ‖C (u s)‖ ^ 2 := by
  have hμ : P.μ.restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) := by
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Ioo_right ht.2)]
  rw [norm_sq_eq_integral_norm_sq, intervalIntegral.integral_of_le ht.1.le, ← hμ]
  apply integral_congr_ae
  filter_upwards [C.coeFn_compLpL (p := 2) (μ := P.μ.restrict (Ioc 0 t)) (energyRestrict P t u),
    LpToLpRestrictCLM_coeFn ℝ (Ioc 0 t) u] with s hs hR
  change ‖(C.compLpL 2 (P.μ.restrict (Ioc 0 t)) (energyRestrict P t u)) s‖ ^ 2 = _
  rw [hs, hR]

/-- A function integrable on `(0, T)` is interval integrable on `[0, t]` for `t ∈ (0, T)`. -/
private theorem intervalIntegrable_on_forward {f : ℝ → ℝ} (hf : Integrable f P.μ)
    {t : ℝ} (ht : t ∈ Ioo 0 P.T) : IntervalIntegrable f volume 0 t := by
  have hm : P.μ.restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) := by
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Ioo_right ht.2)]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le, IntegrableOn, ← hm]
  exact hf.restrict

/-- Each viscous approximation satisfies the forward energy inequality, from its exact energy
balance and the skew transport. -/
private theorem viscous_forward_energy_le (hSkew : ∀ v, P.skewForm v (P.ι v) = 0)
    {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) {M : ℝ}
    (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M) (C : W →L[ℝ] Z)
    (hDiag : ∀ t v, P.gardingForm t (P.incVW v) v = ‖C (P.incVW v)‖ ^ 2)
    {κ : ℝ} (hκ : 0 ≤ κ) {u₀ : H} {v : Lp V 2 P.μ}
    (hv : P.IsViscousWeakSolution κ (innerSL ℝ) u₀ F v) :
    let u := P.incVW.compLpL 2 P.μ v
    ∀ᵐ t ∂P.μ, ‖P.incWH (u t)‖ ^ 2 + 2 * (∫ s in 0..t, ‖C (u s)‖ ^ 2) ≤
      ‖u₀‖ ^ 2 + 2 * (∫ s in 0..t, F s (u s)) := by
  intro u
  have hvM := Lp.memLp v
  have hW := P.memW_of_isViscousWeakSolution hF hvM hM hv
  have he := P.incVW.coeFn_compLpL (p := 2) (μ := P.μ) v
  have hR := hW.continuousRep_ae_eq P.T_pos
  have iF : Integrable (fun t => F t (P.incVW (v t))) P.μ :=
    integrable_dual_apply hF (P.incVW.comp_memLp' hvM)
  have iC : Integrable (fun t => ‖C (P.incVW (v t))‖ ^ 2) P.μ :=
    (memLp_two_iff_integrable_sq_norm
    ((C.comp P.incVW).comp_memLp' hvM).1).mp ((C.comp P.incVW).comp_memLp' hvM)
  have iV := (memLp_two_iff_integrable_sq_norm hvM.1).mp hvM
  filter_upwards [hR, he, ae_restrict_mem measurableSet_Ioo] with t hRep hu ht
  have h := viscousEnergy_exact_balance P hSkew hF hvM hM hv (Ioo_subset_Icc_self ht)
  simp only [hDiag, P.gelfand_ι, hRep, P.ι_apply] at h
  rw [intervalIntegral.integral_sub
      ((intervalIntegrable_on_forward P iF ht).sub (intervalIntegrable_on_forward P iC ht))
      ((intervalIntegrable_on_forward P iV ht).const_mul κ),
    intervalIntegral.integral_sub (intervalIntegrable_on_forward P iF ht)
      (intervalIntegrable_on_forward P iC ht), intervalIntegral.integral_const_mul] at h
  have hμ : volume.restrict (Ioc 0 t) ≤ P.μ :=
    Measure.restrict_mono (Ioc_subset_Ioo_right ht.2) le_rfl
  have hAE : ∀ᵐ s ∂volume.restrict (Ioc 0 t), u s = P.incVW (v s) := ae_mono hμ he
  have e₁ : (∫ s in 0..t, F s (u s)) = ∫ s in 0..t, F s (P.incVW (v s)) := by
    simp only [intervalIntegral.integral_of_le ht.1.le]
    exact integral_congr_ae (hAE.mono fun s hs => congrArg (F s) hs)
  have e₂ : (∫ s in 0..t, ‖C (u s)‖ ^ 2) = ∫ s in 0..t, ‖C (P.incVW (v s))‖ ^ 2 := by
    simp only [intervalIntegral.integral_of_le ht.1.le]
    exact integral_congr_ae (hAE.mono fun s hs =>
      congrArg (fun x => ‖C x‖ ^ 2) hs)
  rw [show u t = P.incVW (v t) from hu, e₁, e₂]
  have hn : 0 ≤ ∫ s in 0..t, ‖v s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1.le fun _ _ => sq_nonneg _
  linarith only [h, mul_nonneg hκ hn]

/-- A bounded form with a collision diagonal represented by a squared norm
gives a weak solution satisfying the exact forward inequality, including
the signed work of the source. -/
theorem exists_weak_solution_forwardEnergy (hSkew : ∀ v, P.skewForm v (P.ι v) = 0)
    {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) {M : ℝ}
    (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M) (C : W →L[ℝ] Z)
    (hDiag : ∀ t v, P.gardingForm t (P.incVW v) v = ‖C (P.incVW v)‖ ^ 2) (u₀ : H) :
    ∃ u : Lp W 2 P.μ, P.IsWeakSolution u₀ F u ∧
      ∀ᵐ t ∂P.μ, ‖P.incWH (u t)‖ ^ 2 + 2 * (∫ s in 0..t, ‖C (u s)‖ ^ 2) ≤
        ‖u₀‖ ^ 2 + 2 * (∫ s in 0..t, F s (u s)) := by
  obtain ⟨v, idx, u, hidx, hv, hconv, he⟩ := exists_weak_solution_viscosityLimit P hM u₀ hF
  refine ⟨u, he, ?_⟩
  let D (t : ℝ) : Lp W 2 P.μ →L[ℝ] Lp Z 2 (P.μ.restrict (Ioc 0 t)) :=
    Real.sqrt 2 • integratedDissipation P C t
  let R (t : ℝ) := (2 : ℝ) • integratedForce P F t
  have hD (t : ℝ) (ht : t ∈ Ioo 0 P.T) (w : Lp W 2 P.μ) :
      ‖D t w‖ ^ 2 = 2 * (∫ s in 0..t, ‖C (w s)‖ ^ 2) := by
    unfold D
    rw [smul_apply, norm_smul_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by norm_num),
      integratedDissipation_sq P C t ht]
  have hR (t : ℝ) (ht : t ∈ Ioo 0 P.T) (w : Lp W 2 P.μ) :
      R t w = 2 * (∫ s in 0..t, F s (w s)) := by
    change 2 * integratedForce P F t w = _
    rw [integratedForce_apply P F hF t ht]
  have hb := ae_forwardEnergy_le_of_weakTendsto P.incWH (innerSL ℝ)
    (fun x => by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]; positivity)
    D R (‖u₀‖ ^ 2) hconv fun n => by
    filter_upwards [viscous_forward_energy_le P hSkew hF hM C hDiag
      (by positivity : 0 ≤ 1 / ((idx n : ℝ) + 1)) (hv (idx n)),
      ae_restrict_mem measurableSet_Ioo] with t ht hI
    rw [hD t hI, hR t hI, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    exact ht
  filter_upwards [hb, ae_restrict_mem measurableSet_Ioo] with t ht hi
  rwa [hD t hi, hR t hi, innerSL_apply_apply, real_inner_self_eq_norm_sq] at ht

end KineticTheory.Boltzmann.AMUXY.JFA
