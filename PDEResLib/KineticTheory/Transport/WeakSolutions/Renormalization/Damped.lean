import PDEResLib.KineticTheory.Transport.WeakSolutions.Energy.DampedEnergy
import PDEResLib.KineticTheory.Transport.WeakSolutions.Renormalization.Energy

/-! # The renormalized energy inequality with a phase potential

A weak solution of `∂ₜf + v·∇ₓf = F + c f` with `F ∈ L²(0, T; W')` and `|c(x, v)| ≤ m(v)`, `m`
continuous, satisfies for a.e. `t`
`∫ β(f(t)) ≤ ∫ β(f₀) + ∫₀ᵗ ⟨F, β'(f)⟩ + ∫₀ᵗ ∫ c f β'(f)`,
provided `∫₀ᵀ∫ m(v) f² < ∞` and `w ↦ β'(w)` acts on `W`.

## Main results

* `TransportEnergySpace.IsWeakSolution.ae_integralL2_le_of_damping`: the inequality above.

## Proof outline

The velocity cutoff `χ_n f` solves the equation with the source `F ∘ χ_n + c χ_n f` and no
potential, so `Energy.lean` applies to it. As `n → ∞`, `Φ(χ_n f) → Φ(f)` by continuity of `Φ`, the
source pairing converges by `tendsto_intervalIntegral_apply_comp`, and the potential term by
dominated convergence in `(t, x, v)`, since `|c χ_n f β'(χ_n f)| ≤ L K² m(v) f²`.
-/

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory

variable {d : ℕ}

local notation "L²" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))

/-- Pointwise bound for the potential term in the renormalized equation. -/
private theorem norm_potential_mul_derivFun_le (R : RenormalizingFunction)
    {c : Vel d × Vel d → ℝ} {m : Vel d → ℝ} (hcm : ∀ z, |c z| ≤ m z.2) {k K : ℝ} (hk : |k| ≤ K)
    (z : Vel d × Vel d) (g : ℝ) :
    ‖c z * (k * g) * R.derivFun (k * g)‖ ≤ R.lipConst * K ^ 2 * (m z.2 * g ^ 2) := by
  have hm := (abs_nonneg (c z)).trans (hcm z)
  have hk2 : k ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs k]
    exact pow_le_pow_left₀ (abs_nonneg k) hk 2
  rw [Real.norm_eq_abs, abs_mul, abs_mul (c z)]
  calc |c z| * |k * g| * |R.derivFun (k * g)| ≤ m z.2 * |k * g| * (R.lipConst * |k * g|) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hcm z) (abs_nonneg _)) (R.abs_derivFun_le _)
          (abs_nonneg _) (mul_nonneg hm (abs_nonneg _))
    _ = R.lipConst * k ^ 2 * (m z.2 * g ^ 2) := by
        rw [mul_comm (R.lipConst : ℝ), mul_assoc, ← mul_assoc |k * g|, abs_mul_abs_self]
        ring
    _ ≤ R.lipConst * K ^ 2 * (m z.2 * g ^ 2) := by
        gcongr

namespace TransportEnergySpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  (E : TransportEnergySpace d W) {T : ℝ} {c : Vel d × Vel d → ℝ}
  (hc : AEStronglyMeasurable c volume) {m : Vel d → ℝ} (hm : Continuous m)
  (hcm : ∀ z, |c z| ≤ m z.2) {R : RenormalizingFunction}

/-- The cut-off potential paired with the renormalized cut-off function. -/
theorem inner_potentialCutoffL2_compL2 (n : ℕ) (g : L²) :
    ⟪E.potentialCutoffL2 hc hm hcm n g, R.compL2
      (mulVelocityL2 (E.cutoff n) (E.continuous_cutoff n) (E.exists_abs_cutoff_le' n) g)⟫ =
      ∫ z, c z * (E.cutoff n z.2 * g z) * R.derivFun (E.cutoff n z.2 * g z) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [E.coeFn_potentialCutoffL2 hc hm hcm n g, R.coeFn_compL2 (mulVelocityL2 _
    (E.continuous_cutoff n) (E.exists_abs_cutoff_le' n) g), coeFn_mulVelocityL2
    (E.continuous_cutoff n) (E.exists_abs_cutoff_le' n) g] with z h₁ h₂ h₃
  rw [Real.inner_apply, h₁, h₂, h₃]
  ring

/-- The source with the cut-off potential, applied to the renormalized cut-off solution. -/
theorem cutoffSource_apply_op (N : E.RenormalizedDerivative R) (F : ℝ → StrongDual ℝ W)
    (u : ℝ → W) (n : ℕ) (t : ℝ) :
    E.cutoffSource hc hm hcm F u n t (N.op (E.cutoffOp n (u t))) =
      F t (E.cutoffOp n (N.op (E.cutoffOp n (u t)))) +
        ∫ z, c z * (E.cutoff n z.2 * E.toL2 (u t) z) *
          R.derivFun (E.cutoff n z.2 * E.toL2 (u t) z) := by
  simp only [cutoffSource, add_apply, ContinuousLinearMap.comp_apply,
    PDEResLib.GelfandTriple.j_apply, toGelfandTriple_ι, N.toL2_op, toL2_cutoffOp,
    inner_potentialCutoffL2_compL2]

include hc hm hcm in
/-- **Renormalized energy inequality with a phase potential**: for a weak solution of
`∂ₜf + v·∇ₓf = F + c f` with `|c(x, v)| ≤ m(v)` and `∫₀ᵀ∫ m(v) f² < ∞`, for a.e. `t ∈ (0, T)`,
`∫ β(f(t)) ≤ ∫ β(f₀) + ∫₀ᵗ ⟨F, β'(f)⟩ + ∫₀ᵗ ∫ c f β'(f)`. -/
theorem IsWeakSolution.ae_integralL2_le_of_damping (N : E.RenormalizedDerivative R)
    {F : ℝ → StrongDual ℝ W} {u₀ : L²} {u : ℝ → W} (h : E.IsWeakSolution T c F u₀ u)
    (hT : 0 < T) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hDt : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun z ↦ m z.2 * E.toL2 (u t) z ^ 2) volume)
    (hD : IntegrableOn (fun t ↦ ∫ z, m z.2 * E.toL2 (u t) z ^ 2) (Ioo 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), R.integralL2 (E.toL2 (u t)) ≤ R.integralL2 u₀ +
      (∫ τ in 0..t, F τ (N.op (u τ))) +
      ∫ τ in 0..t, ∫ z, c z * E.toL2 (u τ) z * R.derivFun (E.toL2 (u τ) z) := by
  set μ := volume.restrict (Ioo (0 : ℝ) T)
  have hD' : Integrable (fun τ ↦ ∫ z, m z.2 * E.toL2 (u τ) z ^ 2) μ := hD
  obtain ⟨K, hK⟩ := E.exists_abs_cutoff_le
  obtain ⟨C, hC⟩ := E.exists_norm_cutoffOp_le
  let M (n : ℕ) := mulVelocityL2 (E.cutoff n) (E.continuous_cutoff n) (E.exists_abs_cutoff_le' n)
  let a (n : ℕ) (τ : ℝ) := F τ (E.cutoffOp n (N.op (E.cutoffOp n (u τ))))
  let p (n : ℕ) (τ : ℝ) := ∫ z, c z * (E.cutoff n z.2 * E.toL2 (u τ) z) *
    R.derivFun (E.cutoff n z.2 * E.toL2 (u τ) z)
  -- the cut-off potential terms
  have hpm (n : ℕ) : AEStronglyMeasurable (p n) μ := by
    simp only [p, ← E.inner_potentialCutoffL2_compL2 hc hm hcm]
    exact ((((E.potentialCutoffL2 hc hm hcm n).continuous.inner (R.continuous_compL2.comp
      (M n).continuous)).comp E.toL2.continuous).comp_aestronglyMeasurable hu.aestronglyMeasurable)
  have hpb (n : ℕ) : ∀ᵐ τ ∂μ, ‖p n τ‖ ≤ R.lipConst * K ^ 2 * ∫ z, m z.2 * E.toL2 (u τ) z ^ 2 := by
    filter_upwards [hDt] with τ hτ
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hτ.const_mul _)
      (ae_of_all _ fun z ↦ norm_potential_mul_derivFun_le R hcm (hK n z.2) z _)
  have hplim : ∀ᵐ τ ∂μ, Tendsto (fun n ↦ p n τ) atTop
      (𝓝 (∫ z, c z * E.toL2 (u τ) z * R.derivFun (E.toL2 (u τ) z))) := by
    filter_upwards [hDt] with τ hτ
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ R.lipConst * K ^ 2 * (m z.2 * E.toL2 (u τ) z ^ 2)) (fun n ↦ ?_) (hτ.const_mul _)
      (fun n ↦ ae_of_all _ fun z ↦ norm_potential_mul_derivFun_le R hcm (hK n z.2) z _)
      (ae_of_all _ fun z ↦ ?_)
    · have hχ := ((E.continuous_cutoff n).comp continuous_snd).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (E.toL2 (u τ)))
      exact (hc.mul hχ).mul (R.lipschitzWith.continuous.comp_aestronglyMeasurable hχ)
    · have hl : Tendsto (fun n ↦ E.cutoff n z.2 * E.toL2 (u τ) z) atTop
          (𝓝 (E.toL2 (u τ) z)) := by
        simpa using (E.tendsto_cutoff z.2).mul_const (E.toL2 (u τ) z)
      exact (hl.const_mul (c z)).mul ((R.lipschitzWith.continuous.tendsto _).comp hl)
  have hpi (n : ℕ) : Integrable (p n) μ := (hD'.const_mul _).mono' (hpm n) (hpb n)
  have hai (n : ℕ) : Integrable (a n) μ := by
    have hQ := (E.cutoffOp n).comp_memLp' hu
    have hNQ := hQ.of_le_mul (N.continuous_op.comp_aestronglyMeasurable hQ.aestronglyMeasurable)
      (Eventually.of_forall fun τ ↦ N.norm_op_le _)
    exact PDEResLib.GelfandTriple.integrable_dual_apply ((E.cutoffOp n).comp_memLp' hNQ) hF
  -- the cut-off inequalities
  have hn : ∀ᵐ t ∂μ, ∀ n, R.integralL2 (E.toL2 (E.cutoffOp n (u t))) ≤ R.integralL2 (M n u₀) +
      ∫ τ in 0..t, E.cutoffSource hc hm hcm F u n τ (N.op (E.cutoffOp n (u τ))) :=
    ae_all_iff.2 fun n ↦ (h.cutoffOp E hc hm hcm n).ae_integralL2_le E N hT
      ((E.cutoffOp n).comp_memLp' hu) (E.memLp_cutoffSource hc hm hcm hu hF n)
  filter_upwards [hn, ae_restrict_mem measurableSet_Ioo] with t htn ht
  have hsub : Ioc 0 t ⊆ Ioo 0 T := Ioc_subset_Ioo_right ht.2
  have hii {g : ℝ → ℝ} (hg : Integrable g μ) : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (IntegrableOn.mono_set hg hsub)
  have hμ : volume.restrict (Ioc 0 t) ≤ μ := Measure.restrict_mono hsub le_rfl
  have hA : Tendsto (fun n ↦ ∫ τ in 0..t, a n τ) atTop (𝓝 (∫ τ in 0..t, F τ (N.op (u τ)))) :=
    tendsto_intervalIntegral_apply_comp E.cutoffOp hC E.tendsto_cutoffOp N.continuous_op
      N.norm_op_le hu hF ht
  have hP : Tendsto (fun n ↦ ∫ τ in 0..t, p n τ) atTop (𝓝 (∫ τ in 0..t,
      ∫ z, c z * E.toL2 (u τ) z * R.derivFun (E.toL2 (u τ) z))) := by
    simp only [intervalIntegral.integral_of_le ht.1.le]
    exact tendsto_integral_of_dominated_convergence _ (fun n ↦ (hpm n).mono_measure hμ)
      ((hD'.const_mul _).mono_measure hμ)
      (fun n ↦ ae_restrict_of_ae_restrict_of_subset hsub (hpb n))
      (ae_restrict_of_ae_restrict_of_subset hsub hplim)
  have hM (g : L²) : Tendsto (fun n ↦ R.integralL2 (M n g)) atTop (𝓝 (R.integralL2 g)) :=
    (R.continuous_integralL2.tendsto g).comp
      (tendsto_mulVelocityL2 E.continuous_cutoff E.exists_abs_cutoff_le' hK E.tendsto_cutoff g)
  have hL : Tendsto (fun n ↦ R.integralL2 (E.toL2 (E.cutoffOp n (u t)))) atTop
      (𝓝 (R.integralL2 (E.toL2 (u t)))) := by
    simpa only [toL2_cutoffOp] using hM (E.toL2 (u t))
  refine le_of_tendsto_of_tendsto' hL (((hM u₀).add hA).add hP) fun n ↦ (htn n).trans_eq ?_
  have e : ∫ τ in 0..t, E.cutoffSource hc hm hcm F u n τ (N.op (E.cutoffOp n (u τ))) =
      (∫ τ in 0..t, a n τ) + ∫ τ in 0..t, p n τ := by
    rw [← intervalIntegral.integral_add (hii (hai n)) (hii (hpi n))]
    exact intervalIntegral.integral_congr fun τ _ ↦ E.cutoffSource_apply_op hc hm hcm N F u n τ
  rw [e, ← add_assoc]

end TransportEnergySpace

end KineticTheory
