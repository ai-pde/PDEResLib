import PDEResLib.KineticTheory.Boltzmann.WeakSolutions.PhaseTests

/-! # Physical weak equations with a tested source -/

open MeasureTheory Set PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.WeakSolutions

/-- The phase-space weak equation with an integrated source on compact tests. The source
can be a continuous collision pairing or its angular-cutoff limit. -/
def HasPhaseWeakEquation (d : ℕ) (T : ℝ) (F₀ : PhaseSpace d d → ℝ)
    (F : ℝ → PhaseSpace d d → ℝ) (source : PhaseTest d T → ℝ) : Prop :=
  Measurable F₀ ∧ Measurable (fun y : ℝ × PhaseSpace d d => F y.1 y.2) ∧
    ∀ φ : PhaseTest d T,
      let S (t : ℝ) := ∫ z, F t z * φ.freeDerivative t z
      IntegrableOn S (Ioo 0 T) ∧
        -(∫ t in Ioo 0 T, S t) = (∫ z, F₀ z * φ.toFun (0, z)) + source φ

/-- A uniform almost-everywhere velocity L² bound gives local spacetime
integrability, even when the spatial domain has infinite volume. -/
theorem locallyIntegrable_of_ae_velocityL2_bound {d : ℕ} {T : ℝ}
    {F : ℝ × PhaseSpace d d → ℝ} (hF : Measurable F) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hL : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : Vel d,
      eLpNorm (fun v => F (t, x, v)) 2 (volume : Measure (Vel d)) ≤ M) :
    LocallyIntegrable F ((volume.restrict (Ioo 0 T)).prod volume) := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ : Measure (Vel d) := volume
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  let A := Prod.fst '' K
  let B := (Prod.fst ∘ Prod.snd) '' K
  let C := (Prod.snd ∘ Prod.snd) '' K
  have hA : IsCompact A := hK.image continuous_fst
  have hB : IsCompact B := hK.image (continuous_fst.comp continuous_snd)
  have hC : IsCompact C := hK.image (continuous_snd.comp continuous_snd)
  have hSub : K ⊆ A ×ˢ (B ×ˢ C) := fun z hz =>
    ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  suffices IntegrableOn F (A ×ˢ (B ×ˢ C)) (ν.prod volume) from this.mono_set hSub
  haveI : IsFiniteMeasure (ν.restrict A) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      have hle : ν A ≤ (volume : Measure ℝ) A :=
        Measure.le_iff.mp Measure.restrict_le_self A hA.measurableSet
      exact hle.trans_lt hA.measure_lt_top⟩
  haveI : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using hB.measure_lt_top (μ := μ)⟩
  haveI : IsFiniteMeasure (μ.restrict C) := ⟨by simpa using hC.measure_lt_top (μ := μ)⟩
  let ν' := ν.restrict A
  let μ' := μ.restrict B
  let μv := μ.restrict C
  change Integrable F ((ν.prod (μ.prod μ)).restrict (A ×ˢ (B ×ˢ C)))
  rw [← Measure.prod_restrict, ← Measure.prod_restrict]
  change Integrable F (ν'.prod (μ'.prod μv))
  have hE : (∫⁻ y, ‖F y‖ₑ ^ 2 ∂ν'.prod (μ'.prod μv)) ≤ M ^ 2 * μ' univ * ν' univ := by
    have hh : Measurable (fun y => ‖F y‖ₑ ^ 2) := hF.enorm.pow_const 2
    rw [lintegral_prod _ hh.aemeasurable]
    refine (lintegral_mono_ae (g := fun _ : ℝ => M ^ 2 * μ' univ) ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae hL] with t ht
      have hm : Measurable (fun z : PhaseSpace d d => ‖F (t, z)‖ₑ ^ 2) :=
        hh.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hm.aemeasurable]
      refine (lintegral_mono_ae (g := fun _ : Vel d => M ^ 2) ?_).trans_eq
        (by simp only [lintegral_const])
      filter_upwards [ae_restrict_of_ae ht] with x hx
      have hm : AEStronglyMeasurable (fun v => F (t, x, v)) μv :=
        (hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      rw [← eLpNorm_two_sq, eLpNormWithoutMeasurability_eq hm]
      exact pow_le_pow_left'
        ((eLpNorm_mono_measure (fun v => F (t, x, v)) Measure.restrict_le_self).trans hx) 2
    · rw [lintegral_const]
  have hLp : MemLp F 2 (ν'.prod (μ'.prod μv)) := by
    rw [memLp_iff, ← eLpNormWithoutMeasurability_eq hF.aestronglyMeasurable]
    apply (ENNReal.pow_lt_top_iff.mp ?_).resolve_right (by decide : (2 : ℕ) ≠ 0)
    rw [eLpNorm_two_sq]
    exact hE.trans_lt (by finiteness)
  exact hLp.integrable (by norm_num)

/-- The tested transport pairing of a tensor expressed in terms of its density and flux. -/
theorem integral_freeDerivative_moment {d : ℕ} {T : ℝ}
    (η : 𝓢(ℝ × Vel d, ℝ)) (ψ : 𝓢(Vel d, ℝ))
    (hη : HasCompactSupport η) (hψ : HasCompactSupport ψ)
    (hEnd : ∃ τ < T, ∀ t ≥ τ, ∀ x, η (t, x) = 0)
    (f : PhaseSpace d d → ℝ) (t : ℝ)
    (hTime : Integrable (fun z : PhaseSpace d d =>
      f z * (fderiv ℝ η (t, z.1) (1, 0) * ψ z.2)) volume)
    (hFlux : ∀ j : Fin d, Integrable (fun z : PhaseSpace d d =>
      f z * (fderiv ℝ η (t, z.1) (0, EuclideanSpace.single j 1) * (z.2 j * ψ z.2))) volume) :
    (∫ z, f z * (PhaseTest.moment η ψ hη hψ hEnd).freeDerivative t z) =
      (∫ x, fderiv ℝ η (t, x) (1, 0) * velocityMoment volume f ψ x) +
        ∑ j : Fin d, ∫ x, fderiv ℝ η (t, x) (0, EuclideanSpace.single j 1) *
          velocityMoment volume f (fun v : Vel d => v j * ψ v) x := by
  let A (z : PhaseSpace d d) := f z * (fderiv ℝ η (t, z.1) (1, 0) * ψ z.2)
  let B (j : Fin d) (z : PhaseSpace d d) :=
    f z * (fderiv ℝ η (t, z.1) (0, EuclideanSpace.single j 1) * (z.2 j * ψ z.2))
  have he : (∫ z, f z * (PhaseTest.moment η ψ hη hψ hEnd).freeDerivative t z) =
      ∫ z, A z + ∑ j : Fin d, B j z := by
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    rw [PhaseTest.freeDerivative_moment, mul_add, Finset.mul_sum]
  rw [he]
  have hB : Integrable (fun z => ∑ j : Fin d, B j z) volume :=
    integrable_finsetSum _ (fun j _ => hFlux j)
  have hs : (∫ z, A z + ∑ j : Fin d, B j z) =
      (∫ z, A z) + ∫ z, ∑ j : Fin d, B j z := integral_add hTime hB
  rw [hs, integral_finsetSum _ (fun j _ => hFlux j)]
  congr 1
  · exact integral_mul_velocityMoment f (fun x => fderiv ℝ η (t, x) (1, 0)) ψ hTime
  · exact Finset.sum_congr rfl fun j _ =>
      integral_mul_velocityMoment f (fun x => fderiv ℝ η (t, x) (0, EuclideanSpace.single j 1))
        (fun v => v j * ψ v) (hFlux j)

/-- Testing the shared equation against a spacetime factor times a velocity profile gives
the scalar velocity-moment identity. Integrability of the individual transport terms is
used for Fubini on each time slice; the source keeps its integrated test realization. -/
theorem HasPhaseWeakEquation.moment_identity {d : ℕ} {T : ℝ}
    {F₀ : PhaseSpace d d → ℝ} {F : ℝ → PhaseSpace d d → ℝ}
    {source : PhaseTest d T → ℝ} (h : HasPhaseWeakEquation d T F₀ F source)
    (η : 𝓢(ℝ × Vel d, ℝ)) (ψ : 𝓢(Vel d, ℝ))
    (hη : HasCompactSupport η) (hψ : HasCompactSupport ψ)
    (hEnd : ∃ τ < T, ∀ t ≥ τ, ∀ x, η (t, x) = 0)
    (h₀ : Integrable (fun z : PhaseSpace d d => F₀ z * (η (0, z.1) * ψ z.2)) volume)
    (hF : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun z : PhaseSpace d d =>
        F t z * (fderiv ℝ η (t, z.1) (1, 0) * ψ z.2)) volume ∧
      ∀ j : Fin d, Integrable (fun z : PhaseSpace d d =>
        F t z * (fderiv ℝ η (t, z.1) (0, EuclideanSpace.single j 1) * (z.2 j * ψ z.2)))
          volume) :
    -(∫ t in Ioo 0 T, (∫ x, fderiv ℝ η (t, x) (1, 0) * velocityMoment volume (F t) ψ x) +
      ∑ j : Fin d, ∫ x, fderiv ℝ η (t, x) (0, EuclideanSpace.single j 1) *
        velocityMoment volume (F t) (fun v : Vel d => v j * ψ v) x) =
      (∫ x, η (0, x) * velocityMoment volume F₀ ψ x) + source (PhaseTest.moment η ψ hη hψ hEnd) :=
  calc
    _ = -(∫ t in Ioo 0 T, ∫ z, F t z *
        (PhaseTest.moment η ψ hη hψ hEnd).freeDerivative t z) := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [hF] with t ht
      exact (integral_freeDerivative_moment η ψ hη hψ hEnd (F t) t ht.1 ht.2).symm
    _ = (∫ z, F₀ z * (PhaseTest.moment η ψ hη hψ hEnd).toFun (0, z)) +
        source (PhaseTest.moment η ψ hη hψ hEnd) := (h.2.2 _).2
    _ = _ := congrArg (· + source (PhaseTest.moment η ψ hη hψ hEnd))
      (integral_mul_velocityMoment F₀ (fun x => η (0, x)) ψ h₀)

end KineticTheory.Boltzmann.WeakSolutions
