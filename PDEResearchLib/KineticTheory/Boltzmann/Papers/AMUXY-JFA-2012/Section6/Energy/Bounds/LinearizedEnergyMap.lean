import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.MacroProjectionEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.PlainCollisionGraph

/-!
# The linearized Dirichlet form on the ordinary collision graph

The linearized Dirichlet form `(L g, g)` of Theorem 1.1 is a weighted square integral of the
linearized collision increment. Integrated over position, it is the squared norm of the phase
increment `(x, v, v_*, σ) ↦ Δg` in `L²` of the collision measure. This file shows that this
increment map is a continuous linear map from the ordinary phase collision graph, so that
`(L g, g)_{L²(ℝ⁶)}` is a continuous squared norm there. This gives the dissipation term in the
energy identity (6.10).

## Main results

* `IsPowerLawNonCutoff.phaseLinearizedEnergy_congr_ae`: independence of the representative.
* `phaseLinearizedEnergyMap`: the continuous increment map.
* `phaseLinearizedEnergy_toReal_eq_norm_sq`: the integrated Dirichlet form is its squared norm.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "S" => PlainCollisionGraph
local notation "Z" => PhaseCollision
local notation "μ" => phaseCollisionMeasure

/-- The linearized collision increment of the velocity slice `f(x, ·)`, as a function on the phase
collision space `(x, v, v_*, σ)`. -/
private def phaseLinearizedDifference (f : Phase → ℝ) (z : Z) : ℝ :=
  linearizedDifference (fun v => f (z.1, v)) z.2

/-- The phase linearized increment of a measurable field is measurable. -/
private theorem measurable_phaseLinearizedDifference {f : Phase → ℝ} (hf : Measurable f) :
    Measurable (phaseLinearizedDifference f) := by
  unfold phaseLinearizedDifference linearizedDifference perturbationTest
  simp only [stdMaxwellian_def]
  fun_prop

/-- The phase linearized increment is additive (in the subtraction form). -/
private theorem phaseLinearizedDifference_sub (f g : Phase → ℝ) (z : Z) :
    phaseLinearizedDifference (f - g) z =
      phaseLinearizedDifference f z - phaseLinearizedDifference g z := by
  simp only [phaseLinearizedDifference, linearizedDifference, perturbationTest, Pi.sub_apply]
  ring

/-- The integrated linearized Dirichlet form is `1/4` of the squared `L²` norm of the increment. -/
private theorem phaseLinearizedEnergy_eq_eLpNorm_sq (K : CollisionKernel 3)
    {f : Phase → ℝ} (hf : Measurable f) :
    phaseLinearizedEnergy K f = (1 / 4 : ℝ≥0∞) *
      eLpNorm (phaseLinearizedDifference f) 2 (μ K) ^ 2 := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  rw [phaseLinearizedEnergy, eLpNorm_two_sq]
  have hM := (measurable_phaseLinearizedDifference hf).enorm.pow_const (2 : ℕ)
  change (∫⁻ x : Vel 3, linearizedDirichletForm K (fun v => f (x, v))) =
    (1 / 4 : ℝ≥0∞) * ∫⁻ z, ‖phaseLinearizedDifference f z‖ₑ ^ (2 : ℕ) ∂μ K
  rw [show μ K = (volume : Measure (Vel 3)).prod K.collisionMeasure from rfl,
    lintegral_prod _ hM.aemeasurable, ← lintegral_const_mul _ hM.lintegral_prod_right']
  congr 1
  funext x
  unfold linearizedDirichletForm
  congr 1
  apply lintegral_congr
  intro z
  rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rfl

/-- The squared `L²` norm of the increment is at most `8` times the integrated collision energy
`‖f‖²_{X⁰}`; this is the upper bound `(L g, g) ≤ 2 (L₁ g, g) ≲ |||g|||²` integrated in position. -/
private theorem eLpNorm_phaseLinearizedDifference_sq_le (K : CollisionKernel 3)
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {f : Phase → ℝ} (hf : Measurable f) :
    eLpNorm (phaseLinearizedDifference f) 2 (μ K) ^ 2 ≤ 8 * sliceDissipation K f := by
  obtain ⟨h, h'⟩ := hK.phaseLinearizedEnergy_le_two_mul_phaseParticleEnergy hf
  rw [phaseLinearizedEnergy_eq_eLpNorm_sq K hf] at h
  have h₄ := mul_le_mul' (show (4 : ℝ≥0∞) ≤ 4 from le_rfl)
    (h.trans (mul_le_mul' le_rfl h'))
  rwa [← mul_assoc, ← mul_assoc, show (4 : ℝ≥0∞) * (1 / 4) = 1 by
      rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)],
    one_mul, show (4 : ℝ≥0∞) * 2 = 8 by norm_num] at h₄

/-- Almost everywhere equal fields have almost everywhere equal increments for the collision
measure. -/
private theorem phaseLinearizedDifference_congr_ae {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[volume] g) :
    phaseLinearizedDifference f =ᵐ[μ K] phaseLinearizedDifference g := by
  have hfg : (f - g) =ᵐ[volume] (0 : Phase → ℝ) := he.mono fun z hz => by
    simp [hz]
  have hD : sliceDissipation K (f - g) = 0 := by
    rw [sliceDissipation_eq_eLpNorm_sq K (hf.sub hg),
      eLpNorm_congr_ae (phaseCollisionVector_congr_ae K hfg)]
    have hz : (phaseCollisionVector (0 : Phase → ℝ)) = 0 := by
      funext z
      apply WithLp.ofLp_injective
      simp [phaseCollisionVector]
    simp [hz]
  have h := eLpNorm_phaseLinearizedDifference_sq_le K hK (hf.sub hg)
  rw [hD, mul_zero, nonpos_iff_eq_zero, pow_eq_zero_iff two_ne_zero] at h
  have hz := (eLpNorm_eq_zero_iff (measurable_phaseLinearizedDifference
    (hf.sub hg)).aestronglyMeasurable (by norm_num)).mp h
  exact hz.mono fun z hz => sub_eq_zero.mp (by
    rw [← phaseLinearizedDifference_sub]
    exact hz)

/-- The phase Dirichlet energy is independent of the measured representative. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.phaseLinearizedEnergy_congr_ae
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[volume] g) : phaseLinearizedEnergy K f = phaseLinearizedEnergy K g := by
  rw [phaseLinearizedEnergy_eq_eLpNorm_sq K hf, phaseLinearizedEnergy_eq_eLpNorm_sq K hg,
    eLpNorm_congr_ae (phaseLinearizedDifference_congr_ae hK hf hg he)]

/-- The increment of a graph element is square integrable for the collision measure. -/
private theorem memLp_phaseLinearizedDifference {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (u : S K) :
    MemLp (phaseLinearizedDifference u.toEnergy.representative) 2 (μ K) := by
  have hf := measurable_plainRepresentative u
  refine ⟨(measurable_phaseLinearizedDifference hf).aestronglyMeasurable, ?_⟩
  have h := eLpNorm_phaseLinearizedDifference_sq_le K hK hf
  rw [sliceDissipation_plainRepresentative u] at h
  rw [lt_top_iff_ne_top]
  intro he
  rw [he, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at h
  exact (not_le_of_gt (show 8 * ‖u.coordinates.snd plainZeroIndex‖ₑ ^ 2 < ⊤ by finiteness)) h

/-- The increment map as a linear map from the graph to `L²` of the collision measure. -/
private def phaseLinearizedEnergyLinear {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) : S K →ₗ[ℝ] Lp ℝ 2 (μ K) where
  toFun u := (memLp_phaseLinearizedDifference hK u).toLp
    (phaseLinearizedDifference u.toEnergy.representative)
  map_add' u v := by
    apply Lp.ext
    have he : (u + v).toEnergy.representative =ᵐ[volume]
        u.toEnergy.representative + v.toEnergy.representative := by
      simp_rw [← plainCollisionGraph_component_eq _ plainZeroIndex]
      exact Lp.coeFn_add _ _
    filter_upwards [(memLp_phaseLinearizedDifference hK (u + v)).coeFn_toLp,
      (memLp_phaseLinearizedDifference hK u).coeFn_toLp,
      (memLp_phaseLinearizedDifference hK v).coeFn_toLp,
      Lp.coeFn_add ((memLp_phaseLinearizedDifference hK u).toLp _)
        ((memLp_phaseLinearizedDifference hK v).toLp _),
      phaseLinearizedDifference_congr_ae hK (measurable_plainRepresentative (u + v))
        ((measurable_plainRepresentative u).add (measurable_plainRepresentative v)) he]
      with z hz ha hb hc hd
    rw [hz, hc, Pi.add_apply, ha, hb, hd]
    simp only [phaseLinearizedDifference, linearizedDifference, perturbationTest, Pi.add_apply]
    ring
  map_smul' r u := by
    apply Lp.ext
    have he : (r • u).toEnergy.representative =ᵐ[volume] r • u.toEnergy.representative := by
      simp_rw [← plainCollisionGraph_component_eq _ plainZeroIndex]
      exact Lp.coeFn_smul _ _
    filter_upwards [(memLp_phaseLinearizedDifference hK (r • u)).coeFn_toLp,
      (memLp_phaseLinearizedDifference hK u).coeFn_toLp,
      Lp.coeFn_smul r ((memLp_phaseLinearizedDifference hK u).toLp _),
      phaseLinearizedDifference_congr_ae hK (measurable_plainRepresentative (r • u))
        ((measurable_plainRepresentative u).const_smul r) he] with z hz ha hb hc
    simp only [RingHom.id_apply]
    rw [hz, hb, Pi.smul_apply, ha, hc]
    simp only [phaseLinearizedDifference, linearizedDifference, perturbationTest, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- The linearized collision increment acts continuously from the ordinary
collision graph to collision-space square-integrable fields. -/
def phaseLinearizedEnergyMap {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) : S K →L[ℝ] Lp ℝ 2 (μ K) :=
  (phaseLinearizedEnergyLinear hK).mkContinuous 3 fun u => by
    have h := eLpNorm_phaseLinearizedDifference_sq_le K hK (measurable_plainRepresentative u)
    rw [sliceDissipation_plainRepresentative u] at h
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top enorm_ne_top)) h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, toReal_enorm] at hreal
    have hLp := Lp.norm_toLp _ (memLp_phaseLinearizedDifference hK u)
    have hD : ‖u.coordinates.snd plainZeroIndex‖ ≤ ‖u‖ :=
      (PiLp.norm_apply_le u.coordinates.snd plainZeroIndex).trans (WithLp.norm_snd_le _
        u.coordinates)
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    change ‖(memLp_phaseLinearizedDifference hK u).toLp _‖ ^ 2 ≤ _
    rw [hLp]
    apply hreal.trans
    calc
      _ ≤ 8 * ‖u‖ ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg ‖u‖]

/-- On the graph, the phase linearized energy is a continuous squared norm. -/
theorem phaseLinearizedEnergy_toReal_eq_norm_sq {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (u : S K) :
    (phaseLinearizedEnergy K u.toEnergy.representative).toReal =
      1 / 4 * ‖phaseLinearizedEnergyMap hK u‖ ^ 2 := by
  rw [phaseLinearizedEnergy_eq_eLpNorm_sq K (measurable_plainRepresentative u),
    ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.toReal_pow]
  change _ = 1 / 4 * ‖(memLp_phaseLinearizedDifference hK u).toLp _‖ ^ 2
  rw [Lp.norm_toLp]

end KineticTheory.Boltzmann.AMUXY.JFA
