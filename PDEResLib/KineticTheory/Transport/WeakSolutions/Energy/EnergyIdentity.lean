import PDEResLib.KineticTheory.Transport.WeakSolutions.Energy.Regularization
import PDEResLib.Toolkit.PDE.WeakSolutions.RegularizedEnergy

/-! # The energy identity for kinetic transport

A weak solution `u ∈ L²(0, T; W)` of `∂ₜf + v·∇ₓf = F` with `F ∈ L²(0, T; W')` in an energy space
`W` satisfies `‖u(t)‖²_{L²} = ‖u₀‖²_{L²} + 2 ∫₀ᵗ F(u)`, and has a representative continuous on
`[0, T]` with value `u₀` at `0`. The weak formulation is linear, so the identity also holds for the
difference of two solutions.

## Main results

* `TransportEnergySpace.IsWeakSolution.exists_continuousOn_energy_eq`
* `TransportEnergySpace.IsWeakSolution.ae_energy_eq`
* `TransportEnergySpace.IsWeakSolution.sub`: the difference of two solutions with the same phase
  potential `c`, `|c(x, v)| ≤ m(v)` with `m` continuous.
* `TransportEnergySpace.IsWeakSolution.exists_continuousOn_energy_eq_sub`, `ae_energy_eq_sub`.

## Proof outline

The regularization `A_n = (η_n ⋆ₓ) ∘ χ_n(v)` of `Regularization.lean` satisfies every hypothesis of
`PDEResLib.GelfandTriple.exists_continuousOn_energy_eq_of_testRegularization`.
-/

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory

variable {d : ℕ}

local notation "L²" => Lp ℝ 2 (volume : Measure (Vel d × Vel d))

/-- Integration against `c φ` is a pairing in `L²` when `|c(x, v)| ≤ m(v)` with `m` continuous. -/
theorem exists_inner_eq_integral_mul {c : Vel d × Vel d → ℝ} (hc : AEStronglyMeasurable c volume)
    {m : Vel d → ℝ} (hm : Continuous m) (hcm : ∀ z, |c z| ≤ m z.2) (φ : phaseTestFunctions d) :
    ∃ p : L², ∀ f : L², ∫ z, c z * f z * φ.val z = ⟪f, p⟫ := by
  have hg : MemLp (fun z : Vel d × Vel d ↦ m z.2 * φ.val z) 2 volume :=
    ((hm.comp continuous_snd).mul φ.property.1.continuous).memLp_of_hasCompactSupport
      φ.property.2.mul_left
  have hcφ : MemLp (fun z ↦ c z * φ.val z) 2 volume :=
    hg.of_le (hc.mul φ.property.1.continuous.aestronglyMeasurable) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg ((abs_nonneg _).trans (hcm z))]
      exact mul_le_mul_of_nonneg_right (hcm z) (abs_nonneg _))
  refine ⟨hcφ.toLp _, fun f ↦ ?_⟩
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hcφ.coeFn_toLp] with z hz
  rw [Real.inner_apply, hz]
  ring

/-- The integral of `f` against the transport derivative of a test function, as an inner product. -/
theorem integral_mul_transportDeriv (f : L²) (φ : phaseTestFunctions d) :
    ∫ z, f z * transportDeriv φ.val z = ⟪f, phaseTestL2 (phaseTestTransport φ)⟫ :=
  (inner_phaseTestL2 f (phaseTestTransport φ)).symm

/-- A function in `L²(0, T)` times a continuous compactly supported function is integrable. -/
private theorem integrableOn_mul_of_memLp {T : ℝ} {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) {b : ℝ → ℝ} (hb : Continuous b)
    (hbc : HasCompactSupport b) : IntegrableOn (fun t ↦ g t * b t) (Ioo 0 T) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨C, hC⟩ := hb.bounded_above_of_compact_support hbc
  exact (hg.integrable one_le_two).mul_bdd hb.aestronglyMeasurable (ae_of_all _ hC)

namespace TransportEnergySpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  (E : TransportEnergySpace d W) {T : ℝ} {F : ℝ → StrongDual ℝ W} {u : ℝ → W}

/-- **Energy identity with a continuous representative** for free transport with a `W'` source. -/
theorem IsWeakSolution.exists_continuousOn_energy_eq {u₀ : L²} (h : E.IsWeakSolution T 0 F u₀ u)
    (hT : 0 < T) (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    ∃ ũ : ℝ → L², ContinuousOn ũ (Icc 0 T) ∧
      (ũ =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ E.toL2 (u t)) ∧ ũ 0 = u₀ ∧
      ∀ t ∈ Icc 0 T, ‖ũ t‖ ^ 2 = ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (u τ) := by
  obtain ⟨C, hC⟩ := E.norm_regularize_le
  refine E.toGelfandTriple.exists_continuousOn_energy_eq_of_testRegularization hT E.ofTest
    (E.denseRange_ofTest.mono Submodule.subset_span) (fun φ ↦ phaseTestL2 (phaseTestTransport φ))
    hu hF (fun φ η hη hηc hτ ↦ ?_) E.regularize E.regularizeL2
    (fun k ↦ (E.commutatorL2 k).comp E.toL2) E.regularizeTest E.regularize_ofTest
    E.toL2_regularize E.inner_regularizeL2 (fun k v φ ↦ ?_) (fun k m v ↦ ?_) hC
    E.tendsto_regularize (E.tendsto_regularizeL2 u₀)
  · have e := h φ η hη hηc hτ
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero] at e
    simpa only [toGelfandTriple_ι, toL2_ofTest, inner_phaseTestL2, phaseTestTransport_apply]
      using e
  · rw [toGelfandTriple_ι, phaseTestL2_transport_regularizeTest, ContinuousLinearMap.comp_apply,
      toL2_ofTest, inner_commutatorL2, neg_neg]
  · rw [toGelfandTriple_ι, ContinuousLinearMap.comp_apply, toL2_regularize]
    exact E.inner_commutatorL2_regularizeL2 k m _

/-- **Energy identity** for free transport with a `W'` source:
`‖u(t)‖² = ‖u₀‖² + 2 ∫₀ᵗ F(u)` for a.e. `t ∈ (0, T)`. -/
theorem IsWeakSolution.ae_energy_eq {u₀ : L²} (h : E.IsWeakSolution T 0 F u₀ u) (hT : 0 < T)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hF : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖E.toL2 (u t)‖ ^ 2 = ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (u τ) := by
  obtain ⟨ũ, -, hae, -, hE⟩ := h.exists_continuousOn_energy_eq E hT hu hF
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hti
  rw [← ht, hE t (Ioo_subset_Icc_self hti)]

/-- The weak formulation is linear: the difference of two solutions with the same phase potential
`c`, `|c(x, v)| ≤ m(v)` with `m` continuous, solves the equation with the difference data. -/
theorem IsWeakSolution.sub {c : Vel d × Vel d → ℝ} {F₁ F₂ : ℝ → StrongDual ℝ W} {u₀₁ u₀₂ : L²}
    {u₁ u₂ : ℝ → W} (h₁ : E.IsWeakSolution T c F₁ u₀₁ u₁) (h₂ : E.IsWeakSolution T c F₂ u₀₂ u₂)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo 0 T))) (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo 0 T)))
    (hF₁ : MemLp F₁ 2 (volume.restrict (Ioo 0 T))) (hF₂ : MemLp F₂ 2 (volume.restrict (Ioo 0 T)))
    (hc : AEStronglyMeasurable c volume) {m : Vel d → ℝ} (hm : Continuous m)
    (hcm : ∀ z, |c z| ≤ m z.2) :
    E.IsWeakSolution T c (F₁ - F₂) (u₀₁ - u₀₂) (u₁ - u₂) := by
  intro φ η hη hηc hτ
  have e₁ := h₁ φ η hη hηc hτ
  have e₂ := h₂ φ η hη hηc hτ
  obtain ⟨p, hp⟩ := exists_inner_eq_integral_mul hc hm hcm φ
  let P := phaseTestL2 φ
  let P' := phaseTestL2 (phaseTestTransport φ)
  simp only [← inner_phaseTestL2, integral_mul_transportDeriv, hp] at e₁ e₂ ⊢
  simp only [Pi.sub_apply, map_sub, inner_sub_left, sub_apply]
  have hi (v : ℝ → W) (hv : MemLp v 2 (volume.restrict (Ioo 0 T))) (q : L²) :
      MemLp (fun t ↦ ⟪E.toL2 (v t), q⟫) 2 (volume.restrict (Ioo 0 T)) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm] using ((innerSL ℝ q).comp E.toL2).comp_memLp' hv
  have hG (G : ℝ → StrongDual ℝ W) (hG : MemLp G 2 (volume.restrict (Ioo 0 T))) (v : ℝ → W)
      (hv : MemLp v 2 (volume.restrict (Ioo 0 T))) :
      MemLp (fun t ↦ G t (E.ofTest φ) + ⟪E.toL2 (v t), p⟫ + ⟪E.toL2 (v t), P'⟫) 2
        (volume.restrict (Ioo 0 T)) :=
    ((((ContinuousLinearMap.apply ℝ ℝ (E.ofTest φ)).comp_memLp' hG)).add (hi v hv p)).add
      (hi v hv P')
  have hη' : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have hl := integral_sub (integrableOn_mul_of_memLp (hi u₁ hu₁ P) hη' hηc.deriv)
    (integrableOn_mul_of_memLp (hi u₂ hu₂ P) hη' hηc.deriv)
  have hr := integral_sub (integrableOn_mul_of_memLp (hG F₁ hF₁ u₁ hu₁) hη.continuous hηc)
    (integrableOn_mul_of_memLp (hG F₂ hF₂ u₂ hu₂) hη.continuous hηc)
  simp only [← sub_mul] at hl hr
  rw [show (fun t ↦ (⟪E.toL2 (u₁ t), P⟫ - ⟪E.toL2 (u₂ t), P⟫) * deriv η t) =
      fun t ↦ (⟪E.toL2 (u₁ t), P⟫ - ⟪E.toL2 (u₂ t), P⟫) * deriv η t from rfl, hl]
  rw [show (fun t ↦ (F₁ t (E.ofTest φ) - F₂ t (E.ofTest φ) +
      (⟪E.toL2 (u₁ t), p⟫ - ⟪E.toL2 (u₂ t), p⟫) + (⟪E.toL2 (u₁ t), P'⟫ - ⟪E.toL2 (u₂ t), P'⟫)) *
        η t) = fun t ↦ (F₁ t (E.ofTest φ) + ⟪E.toL2 (u₁ t), p⟫ + ⟪E.toL2 (u₁ t), P'⟫ -
          (F₂ t (E.ofTest φ) + ⟪E.toL2 (u₂ t), p⟫ + ⟪E.toL2 (u₂ t), P'⟫)) * η t from
      funext fun t ↦ by ring, hr]
  linear_combination e₁ - e₂

/-- **Energy identity for differences**, with a continuous representative. -/
theorem IsWeakSolution.exists_continuousOn_energy_eq_sub {F₁ F₂ : ℝ → StrongDual ℝ W}
    {u₀₁ u₀₂ : L²} {u₁ u₂ : ℝ → W} (h₁ : E.IsWeakSolution T 0 F₁ u₀₁ u₁)
    (h₂ : E.IsWeakSolution T 0 F₂ u₀₂ u₂) (hT : 0 < T)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo 0 T))) (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo 0 T)))
    (hF₁ : MemLp F₁ 2 (volume.restrict (Ioo 0 T))) (hF₂ : MemLp F₂ 2 (volume.restrict (Ioo 0 T))) :
    ∃ ũ : ℝ → L², ContinuousOn ũ (Icc 0 T) ∧
      (ũ =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ E.toL2 (u₁ t) - E.toL2 (u₂ t)) ∧
      ũ 0 = u₀₁ - u₀₂ ∧ ∀ t ∈ Icc 0 T, ‖ũ t‖ ^ 2 =
        ‖u₀₁ - u₀₂‖ ^ 2 + 2 * ∫ τ in 0..t, (F₁ τ - F₂ τ) (u₁ τ - u₂ τ) := by
  have h := (h₁.sub E h₂ hu₁ hu₂ hF₁ hF₂ aestronglyMeasurable_const continuous_const
    (m := fun _ ↦ 0) fun z ↦ by simp).exists_continuousOn_energy_eq E hT (hu₁.sub hu₂)
    (hF₁.sub hF₂)
  simpa only [Pi.sub_apply, map_sub] using h

/-- **Energy identity for differences**, almost everywhere. -/
theorem IsWeakSolution.ae_energy_eq_sub {F₁ F₂ : ℝ → StrongDual ℝ W} {u₀₁ u₀₂ : L²}
    {u₁ u₂ : ℝ → W} (h₁ : E.IsWeakSolution T 0 F₁ u₀₁ u₁) (h₂ : E.IsWeakSolution T 0 F₂ u₀₂ u₂)
    (hT : 0 < T)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo 0 T))) (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo 0 T)))
    (hF₁ : MemLp F₁ 2 (volume.restrict (Ioo 0 T))) (hF₂ : MemLp F₂ 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖E.toL2 (u₁ t) - E.toL2 (u₂ t)‖ ^ 2 =
      ‖u₀₁ - u₀₂‖ ^ 2 + 2 * ∫ τ in 0..t, (F₁ τ - F₂ τ) (u₁ τ - u₂ τ) := by
  obtain ⟨ũ, -, hae, -, hE⟩ := h₁.exists_continuousOn_energy_eq_sub E h₂ hT hu₁ hu₂ hF₁ hF₂
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hti
  rw [← ht, hE t (Ioo_subset_Icc_self hti)]

end TransportEnergySpace

end KineticTheory
