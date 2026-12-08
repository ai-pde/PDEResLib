import Mathlib.MeasureTheory.Measure.SeparableMeasure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.VelocityGraphSections
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Energy.Forward.LowerMultipliers

/-! # Time-dependent fields in the plain collision graph -/

open Filter MeasureTheory PDEResLib TimeDependent
open scoped ENNReal

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "W" => PlainCollisionGraph
local notation "D" K => Lp (WithLp 2 (ℝ × ℝ)) 2 (phaseCollisionMeasure K)

private theorem norm_plain_coordinates (K : CollisionKernel 3) (u : W K) :
    ‖u‖ ^ 2 = ‖plainFieldL2 K u‖ ^ 2 + ‖u.coordinates.snd plainZeroIndex‖ ^ 2 := by
  have hsum (a : PhaseDerivativeIndex (derivativeOrders 0 0) → ℝ) :
      ∑ i, a i = a plainZeroIndex := by
    refine Finset.sum_eq_single plainZeroIndex (fun i _ hi => False.elim (hi ?_)) (by simp)
    exact Subtype.ext (eq_zero_of_mem_zeroDerivativeOrders i.property)
  change ‖u.coordinates‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖u.toEnergy‖ ^ 2 + ‖u.coordinates.snd‖ ^ 2 = _
  rw [u.toEnergy.norm_sq, PiLp.norm_sq_eq_of_L2, hsum, hsum]
  rfl

private def plainCoordinates (K : CollisionKernel 3) (u : W K) :
    WithLp 2 (PhaseL2 3 3 × D K) :=
  WithLp.toLp 2 (plainFieldL2 K u, u.coordinates.snd plainZeroIndex)

private theorem norm_plainCoordinates (K : CollisionKernel 3) (u : W K) :
    ‖plainCoordinates K u‖ = ‖u‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [norm_plain_coordinates K u, plainCoordinates, WithLp.prod_norm_sq_eq_of_L2]
  rfl

private theorem isometry_plainCoordinates (K : CollisionKernel 3) : Isometry (plainCoordinates K) :=
  Isometry.of_dist_eq fun u v => by
    rw [dist_eq_norm, dist_eq_norm, ← norm_plainCoordinates K (u - v)]
    congr 1

/-- The phase collision graph inherits second countability from its two L² coordinates. -/
theorem secondCountableTopology_plainCollisionGraph (K : CollisionKernel 3) :
    SecondCountableTopology (W K) := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  letI : SigmaFinite (phaseCollisionMeasure K) := by
    unfold phaseCollisionMeasure
    infer_instance
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : MeasurableSpace.CountablyGenerated Phase := by
    change MeasurableSpace.CountablyGenerated (Vel 3 × Vel 3)
    infer_instance
  letI : SecondCountableTopology (PhaseL2 3 3) := Lp.SecondCountableTopology
  letI : SecondCountableTopology (D K) := Lp.SecondCountableTopology
  exact (isometry_plainCoordinates K).isEmbedding.secondCountableTopology


/-- A joint phase field and its collision increments in spacetime L² give a Bochner L²
curve in the phase collision graph. -/
theorem exists_memLp_plainCollisionGraph
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] (K : CollisionKernel 3)
    {f : X × Phase → ℝ} (hf : Measurable f)
    (h₂ : MemLp f 2 (μ.prod volume))
    (hD : MemLp (fun y : X × PhaseCollision =>
      phaseCollisionVector (fun z => f (y.1, z)) y.2) 2 (μ.prod (phaseCollisionMeasure K))) :
    ∃ u : X → W K, MemLp u 2 μ ∧
      ∀ᵐ x ∂μ, (plainFieldL2 K (u x) : Phase → ℝ) =ᵐ[volume] fun z => f (x, z) := by
  classical
  let ν := phaseCollisionMeasure K
  let g (y : X × PhaseCollision) := phaseCollisionVector (fun z => f (y.1, z)) y.2
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    infer_instance
  letI : SigmaFinite (phaseCollisionMeasure K) := by
    unfold phaseCollisionMeasure
    infer_instance
  letI : MeasurableSpace.CountablyGenerated Phase := by
    change MeasurableSpace.CountablyGenerated (Vel 3 × Vel 3)
    infer_instance
  letI : SFinite (volume : Measure Phase) := by
    change SFinite ((volume : Measure (Vel 3)).prod (volume : Measure (Vel 3)))
    infer_instance
  let p := sectionLp 2 (volume : Measure Phase) f
  let q := sectionLp 2 ν g
  have hp := memLp_sectionLp (by norm_num) h₂
  have hq := memLp_sectionLp (by norm_num) hD
  have h (x : X) (H₂ : MemLp (fun z => f (x, z)) 2 volume)
      (HD : MemLp (fun z => g (x, z)) 2 ν) :
      ∃ u : W K, plainCoordinates K u = WithLp.toLp 2 (p x, q x) ∧
        (plainFieldL2 K u : Phase → ℝ) =ᵐ[volume] fun z => f (x, z) := by
    have hm : Measurable (fun z => f (x, z)) := hf.comp (measurable_const.prodMk measurable_id)
    have hE := (memLp_phaseCollisionVector_iff K hm).mp HD
    obtain ⟨u, hu, hu'⟩ := exists_plainCollisionGraph hm H₂ hE
    refine ⟨u, ?_, (EventuallyEq.of_eq (plainFieldL2_representative u)).trans hu⟩
    apply WithLp.ofLp_injective
    apply Prod.ext
    · rw [show p x = H₂.toLp _ from sectionLp_of_memLp H₂]
      exact Lp.ext ((EventuallyEq.of_eq (plainFieldL2_representative u)).trans
        (hu.trans H₂.coeFn_toLp.symm))
    · rw [show q x = HD.toLp _ from sectionLp_of_memLp HD]
      refine Lp.ext ((u.ofGraph.property plainZeroIndex).trans ?_)
      exact (phaseCollisionVector_congr_ae K (hu' plainZeroIndex)).trans HD.coeFn_toLp.symm
  let P (x : X) (u : W K) := plainCoordinates K u = WithLp.toLp 2 (p x, q x) ∧
    (plainFieldL2 K u : Phase → ℝ) =ᵐ[volume] fun z => f (x, z)
  let u (x : X) : W K := if hx : ∃ v, P x v then hx.choose else 0
  have hu : ∀ᵐ x ∂μ, P x (u x) := by
    filter_upwards [ae_memLp_prodMk_left (by norm_num) h₂,
      ae_memLp_prodMk_left (by norm_num) hD] with x hp' hq'
    have hx : ∃ v, P x v := h x hp' hq'
    simpa only [u, dif_pos hx] using hx.choose_spec
  have hm : AEStronglyMeasurable u μ := by
    apply ((isometry_plainCoordinates K).isEmbedding.aestronglyMeasurable_comp_iff).1
    refine ((WithLp.prod_continuous_toLp 2 _ _).comp_aestronglyMeasurable
      (hp.1.prodMk hq.1)).congr (hu.mono fun _ hx => hx.1.symm)
  refine ⟨u, (hp.norm.add hq.norm).of_le hm ?_, hu.mono fun _ hx => hx.2⟩
  filter_upwards [hu] with x hx
  have he := congrArg (fun y : WithLp 2 (PhaseL2 3 3 × D K) => ‖y‖) hx.1
  rw [norm_plainCoordinates] at he
  change ‖u x‖ ≤ ‖‖p x‖ + ‖q x‖‖
  rw [he, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hn := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (p x, q x))
  change ‖WithLp.toLp 2 (p x, q x)‖ ^ 2 = ‖p x‖ ^ 2 + ‖q x‖ ^ 2 at hn
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (by decide : (2 : ℕ) ≠ 0)).1
  rw [hn]
  nlinarith [mul_nonneg (norm_nonneg (p x)) (norm_nonneg (q x))]

end KineticTheory.Boltzmann.AMUXY.ARMA
