import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.SmallDisplacement.SmallDisplacementSplit
import PDEResLib.Toolkit.MeasureTheory.Lp.L2NormSqIntegral
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-! # The bounded-displacement collision difference on velocity L² -/

open MeasureTheory Set Metric PDEResLib Filter
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1
/-- An ordered pair of velocities. -/
local notation "P" => Vel d × Vel d
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure (Vel d))`. -/
local notation "H" => Lp ℝ 2 (volume : Measure (Vel d))

/-- The collision difference in the bounded-displacement model is a bounded linear map
from conjugated velocity L² to L² of the model collision measure. -/
theorem exists_smallDisplacement_collisionDifferenceCLM (hd : 2 ≤ d) (γ α : ℝ)
    (hγ : -(d : ℝ) < γ) (hα : 0 ≤ α) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    let q := γ + α + (d : ℝ) - 1
    let μ := smallDisplacementMeasure (d := d) q θ₀
    ∃ D : H →L[ℝ] Lp ℝ 2 μ, ∀ u : H,
      D u =ᵐ[μ] linearizedDifference (removeVelocityWeight (γ + α) u) := by
  let q := γ + α + (d : ℝ) - 1
  let p := γ + α
  let μ := smallDisplacementMeasure (d := d) q θ₀
  let ν := μ.map Prod.fst
  let f (u : H) (x : P) := perturbationTest (removeVelocityWeight p u) x
  have hfm (u : H) : Measurable (f u) := by
    have hμ : Measurable (fun v : Vel d => Real.sqrt (stdMaxwellian d v)) :=
      continuous_maxwellian.sqrt.measurable
    exact (hμ.comp measurable_snd).mul
      ((measurable_removeVelocityWeight p (Lp.stronglyMeasurable u).measurable).comp measurable_fst)
  have hν : ν ≪ ((volume : Measure (Vel d)).prod volume) := by
    unfold ν μ smallDisplacementMeasure
    rw [map_fst_collision_withDensity (measurable_smallDisplacementDensity q θ₀)]
    exact withDensity_absolutelyContinuous _ _
  have hpre : MeasurePreserving (Prod.fst : Z → P) μ ν := ⟨measurable_fst, rfl⟩
  let post (x : Z) := (collisionPair x).2
  have hpost : MeasurePreserving post μ ν := by
    refine ⟨continuous_collisionPair.measurable.snd, ?_⟩
    have h := congrArg (fun m : Measure (P × P) => m.map Prod.fst)
      (map_smallDisplacementCollisionPair_eq (d := d) q θ₀)
    rw [Measure.map_map measurable_fst continuous_collisionPair.measurable,
      Measure.map_map measurable_fst (measurable_swap.comp continuous_collisionPair.measurable)]
      at h
    exact h.symm
  obtain ⟨_, C, _, _, hCt, hBounds⟩ := exists_smallDisplacement_diagonal_bounds hd γ α hγ hα hθ₀
  have hdiag (u : H) : (∫⁻ y : P, ENNReal.ofReal (f u y ^ 2) ∂ν) ≤
      C * (∫⁻ v, ENNReal.ofReal (u v ^ 2)) := by
    unfold ν
    rw [lintegral_map ((hfm u).pow_const 2).ennreal_ofReal measurable_fst]
    change (∫⁻ x : Z, ENNReal.ofReal
      (perturbationTest (removeVelocityWeight p u) (collisionPair x).1 ^ 2) ∂μ) ≤ _
    rw [lintegral_smallDisplacement_incoming_sq q θ₀
      (measurable_removeVelocityWeight p (Lp.stronglyMeasurable u).measurable)]
    exact (hBounds u (Lp.stronglyMeasurable u).measurable).2
  have hL (u : H) (v : Vel d) : ENNReal.ofReal (u v ^ 2) = ‖u v‖ₑ ^ (2 : ℕ) := by
    rw [← enorm_pow, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  have hf (u : H) : MemLp (f u) 2 ν := by
    apply (memLp_two_iff_integrable_sq (hfm u).aestronglyMeasurable).2
    refine ⟨((hfm u).pow_const 2).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg (f u _))]
    refine (hdiag u).trans_lt (ENNReal.mul_lt_top hCt.lt_top ?_)
    simp_rw [hL]
    rw [← eLpNorm_two_sq, eLpNormWithoutMeasurability_eq (Lp.aestronglyMeasurable u)]
    exact ENNReal.pow_lt_top (Lp.eLpNorm_ne_top u).lt_top
  have hLift {g h : Vel d → ℝ} (he : g =ᵐ[volume] h) :
      (fun y : P => g y.1) =ᵐ[ν] fun y => h y.1 :=
    hν ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Vel d)))
      (ν := (volume : Measure (Vel d)))).ae he)
  let A : H →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun := fun u => (hf u).toLp (f u)
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(hf (u + v)).coeFn_toLp, (hf u).coeFn_toLp, (hf v).coeFn_toLp,
          Lp.coeFn_add ((hf u).toLp (f u)) ((hf v).toLp (f v)),
          hLift (Lp.coeFn_add u v)] with y hxy hx hy hadd hsum
        rw [hxy, hadd, Pi.add_apply, hx, hy]
        have hsum' : (u + v) y.1 = u y.1 + v y.1 := hsum
        simp only [f, perturbationTest, removeVelocityWeight, hsum']
        ring
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [(hf (c • u)).coeFn_toLp, (hf u).coeFn_toLp,
          Lp.coeFn_smul c ((hf u).toLp (f u)), hLift (Lp.coeFn_smul c u)]
          with y hxy hx hsm hsum
        rw [RingHom.id_apply, hxy, hsm, Pi.smul_apply, hx]
        have hsum' : (c • u) y.1 = c * u y.1 := hsum
        simp only [f, perturbationTest, removeVelocityWeight, hsum', smul_eq_mul]
        ring }
  have hA (u : H) : ‖A u‖ ≤ Real.sqrt C.toReal * ‖u‖ := by
    have hi : ‖A u‖ ^ 2 = (∫⁻ y : P, ENNReal.ofReal (f u y ^ 2) ∂ν).toReal := by
      rw [L2NormSq.norm_sq_eq_integral]
      simp_rw [Real.norm_eq_abs, sq_abs]
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun y => sq_nonneg ((A u) y))
        ((Lp.stronglyMeasurable (A u)).measurable.pow_const 2).aestronglyMeasurable]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [(hf u).coeFn_toLp] with y hy
      change (A u) y = f u y at hy
      rw [hy]
    have hu : (∫⁻ v, ENNReal.ofReal (u v ^ 2)).toReal = ‖u‖ ^ 2 := by
      rw [L2NormSq.norm_sq_eq_integral]
      simp_rw [Real.norm_eq_abs, sq_abs]
      exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun v => sq_nonneg (u v))
        ((Lp.stronglyMeasurable u).measurable.pow_const 2).aestronglyMeasurable).symm
    have hu₂ : (∫⁻ v, ENNReal.ofReal (u v ^ 2)) ≠ ⊤ := by
      simp_rw [hL]
      rw [← eLpNorm_two_sq, eLpNormWithoutMeasurability_eq (Lp.aestronglyMeasurable u)]
      exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top u)
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top hCt hu₂) (hdiag u)
    rw [ENNReal.toReal_mul, hu, ← hi] at hb
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact hb
  let A' := A.mkContinuous (Real.sqrt C.toReal) hA
  let P₁ := (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst hpre
    (E := ℝ) (p := 2)).toContinuousLinearMap.comp A'
  let P₂ := (Lp.compMeasurePreservingₗᵢ ℝ post hpost
    (E := ℝ) (p := 2)).toContinuousLinearMap.comp A'
  let S := (Lp.compMeasurePreservingₗᵢ ℝ (exchangeParticleLabels (d := d))
    (measurePreserving_exchangeParticleLabels q θ₀)
    (E := ℝ) (p := 2)).toContinuousLinearMap
  refine ⟨P₂ + S.comp P₂ - (P₁ + S.comp P₁), fun u => ?_⟩
  have hA'ae : A' u =ᵐ[ν] f u := (hf u).coeFn_toLp
  have hp₁ : P₁ u =ᵐ[μ] f u ∘ Prod.fst :=
    (Lp.coeFn_compMeasurePreserving (A' u) hpre).trans
      (hpre.quasiMeasurePreserving.ae_eq_comp hA'ae)
  have hp₂ : P₂ u =ᵐ[μ] f u ∘ post :=
    (Lp.coeFn_compMeasurePreserving (f := post) (A' u) hpost).trans
      (hpost.quasiMeasurePreserving.ae_eq_comp hA'ae)
  let e := exchangeParticleLabels (d := d)
  have hs : MeasurePreserving e μ μ := measurePreserving_exchangeParticleLabels q θ₀
  have hs₁ : S (P₁ u) =ᵐ[μ] (f u ∘ Prod.fst) ∘ e :=
    (Lp.coeFn_compMeasurePreserving (f := e) (P₁ u) hs).trans
      (hs.quasiMeasurePreserving.ae_eq_comp hp₁)
  have hs₂ : S (P₂ u) =ᵐ[μ] (f u ∘ post) ∘ e :=
    (Lp.coeFn_compMeasurePreserving (f := e) (P₂ u) hs).trans
      (hs.quasiMeasurePreserving.ae_eq_comp hp₂)
  change (P₂ u + S (P₂ u) - (P₁ u + S (P₁ u))) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub (P₂ u + S (P₂ u)) (P₁ u + S (P₁ u)),
    Lp.coeFn_add (P₂ u) (S (P₂ u)), Lp.coeFn_add (P₁ u) (S (P₁ u)),
    hp₁, hp₂, hs₁, hs₂] with x hsub hadd₁ hadd₂ h₁ h₂ hs₁ hs₂
  rw [hsub, Pi.sub_apply, hadd₁, hadd₂, Pi.add_apply, Pi.add_apply, h₁, h₂, hs₁, hs₂]
  simp only [Function.comp_apply, post, e]
  rw [collisionPair_exchangeParticleLabels]
  rfl

end KineticTheory.Boltzmann
