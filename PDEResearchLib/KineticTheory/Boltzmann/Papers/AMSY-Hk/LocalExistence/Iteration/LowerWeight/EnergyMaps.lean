import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.NonNegativity.SignedTestPivot
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PhaseSobolevEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealPhaseSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.EnergyPivot

/-! # Maps from the solution norms to the lower-weight velocity energy -/

open MeasureTheory PDEResLib Set
open scoped NNReal ENNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- The real subspace of the weighted Bessel potential space
`WeightedBesselPotentialSpace.realSubmodule V`. -/
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V


/-- Real projection in the velocity norm. It fixes real distributions and
allows continuous maps to the real phase space on the same ambient norms. -/
def projectRealVelocity (s w : ℝ) : H s w 2 →L[ℝ] Hᵣ s w := by
  letI : InnerProductSpace ℝ (H s w 2) := InnerProductSpace.rclikeToReal ℂ (H s w 2)
  exact (Hᵣ s w).orthogonalProjectionOnto

/-- If `f.toDistribution.IsReal`, then `(projectRealVelocity s w f).val` equals `f`. -/
theorem projectRealVelocity_val_of_isReal {s w : ℝ} {f : H s w 2}
    (hf : f.toDistribution.IsReal) : (projectRealVelocity s w f).val = f := by
  letI : InnerProductSpace ℝ (H s w 2) := InnerProductSpace.rclikeToReal ℂ (H s w 2)
  exact (Hᵣ s w).starProjection_eq_self_iff.mpr hf

/-- The real form of one spatial derivative in the lower-weight velocity norm. -/
def lowerRealPhaseComponent {s k w : ℝ} {m₀ : ℝ≥0} (a : SpatialDerivative)
    (h : w ≤ derivativeWeight m₀ k a) :
    PhaseSobolev s m₀ k →L[ℝ] Lp (Hᵣ s w) 2 (volume : Measure Position) :=
  ((projectRealVelocity s w).compLpL 2 volume).comp
    (((WeightedBesselPotentialSpace.inclusionWeight ℂ h).compLpL 2 volume).comp
      (PhaseSobolev.derivative a) |>.restrictScalars ℝ)

/-- The real zeroth spatial component used in the lower-weight energy. -/
abbrev lowerPhaseEnergyComponent {s k w : ℝ} {m₀ : ℝ≥0} (h : w ≤ derivativeWeight m₀ k none) :
    PhaseSobolev s m₀ k →L[ℝ] Lp (Hᵣ s w) 2 (volume : Measure Position) :=
  lowerRealPhaseComponent none h

theorem ae_lowerRealPhaseComponent {s k w : ℝ} {m₀ : ℝ≥0} (a : SpatialDerivative)
    (h : w ≤ derivativeWeight m₀ k a) {f : PhaseSobolev s m₀ k} (hf : f.IsReal) :
    (fun x => ((lowerRealPhaseComponent a h f) x).val.toDistribution) =ᵐ[volume]
      fun x => (f.derivative a x).toDistribution := by
  let A : H s (derivativeWeight m₀ k a) 2 →L[ℂ] H s w 2 :=
    WeightedBesselPotentialSpace.inclusionWeight ℂ h
  let R := projectRealVelocity s w
  let U := A.compLpL 2 volume (f.derivative a)
  filter_upwards [R.coeFn_compLpL U, A.coeFn_compLpL (f.derivative a), hf a]
    with x hx hAx hReal
  change (R.compLpL 2 volume U x).val.toDistribution = _
  have hr : (U x).toDistribution = (f.derivative a x).toDistribution := by
    rw [hAx, WeightedBesselPotentialSpace.toDistribution_inclusionWeight]
  rw [hx, projectRealVelocity_val_of_isReal (hr.symm ▸ hReal), hr]

set_option maxHeartbeats 500000 in
private theorem exists_ae_bound_background_derivative {s k : ℝ} {m₀ : ℝ≥0} :
    let P := lowerPhaseEnergyComponent (s := s) (commonWeight_le m₀ k none)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : PhaseSobolev s m₀ k, ∀ᵐ x : Position ∂volume,
      ‖P f x‖ ≤ C * ‖f‖ := by
  intro P
  let w := k - 2 * (m₀ : ℝ)
  let R := projectRealVelocity s w
  let A : H s (derivativeWeight m₀ k none) 2 →L[ℂ] H s w 2 :=
    WeightedBesselPotentialSpace.inclusionWeight ℂ (commonWeight_le m₀ k none)
  obtain ⟨C, hC, hbound⟩ :=
    PhaseSobolev.exists_continuousMap_commonWeight (s := s) (m₀ := m₀) (k := k)
  refine ⟨‖R‖ * C, by positivity, fun f => ?_⟩
  let U := A.compLpL 2 volume (f.derivative none)
  obtain ⟨u, hu, hn⟩ := hbound f
  filter_upwards [hu, R.coeFn_compLpL U, A.coeFn_compLpL (f.derivative none)]
    with x hux hRx hAx
  change ‖R.compLpL 2 volume U x‖ ≤ _
  rw [hRx, hAx, hux]
  exact ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousMap.norm_coe_le_norm u x).trans hn) (norm_nonneg R))).trans_eq (by ring)

/-- The continuous linear map into $L^∞$ induced by the uniformly bounded family. -/
private def boundedLpCLM {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace X] {μ : Measure X}
    (P : E →L[ℝ] Lp F 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f, ∀ᵐ x ∂μ, ‖P f x‖ ≤ C * ‖f‖) : E →L[ℝ] Lp F ⊤ μ := by
  let hp (f : E) : MemLp (P f) ⊤ μ :=
    memLp_top_of_bound (Lp.aestronglyMeasurable (P f)) _ (hb f)
  let Q (f : E) := (hp f).toLp (P f)
  refine LinearMap.mkContinuous { toFun := Q, map_add' := ?_, map_smul' := ?_ } C ?_
  · intro f g
    apply Lp.ext
    filter_upwards [(hp (f + g)).coeFn_toLp, (hp f).coeFn_toLp, (hp g).coeFn_toLp,
      Lp.coeFn_add (P f) (P g), Lp.coeFn_add (Q f) (Q g)] with x hfg hf hg h₁ h₂
    change Q (f + g) x = _
    have hP : P (f + g) x = P f x + P g x := by rw [map_add]; exact h₁
    exact hfg.trans (hP.trans (((congrArg₂ (· + ·) hf hg)).symm.trans h₂.symm))
  · intro c f
    apply Lp.ext
    filter_upwards [(hp (c • f)).coeFn_toLp, (hp f).coeFn_toLp,
      Lp.coeFn_smul c (P f), Lp.coeFn_smul c (Q f)] with x hcf hf h₁ h₂
    change Q (c • f) x = _
    have hP : P (c • f) x = c • P f x := by rw [map_smul]; exact h₁
    exact hcf.trans (hP.trans ((congrArg (c • ·) hf).symm.trans h₂.symm))
  · intro f
    change ‖Q f‖ ≤ C * ‖f‖
    rw [Lp.norm_def]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC (norm_nonneg _)) <|
      (eLpNorm_congr_ae (hp f).coeFn_toLp).le.trans <|
        eLpNormEssSup_le_of_ae_enorm_bound ((hb f).mono fun x hx => by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hx)

/-- If `0 ≤ C` and `∀ f, ∀ᵐ x ∂μ, ‖P f x‖ ≤ C * ‖f‖`, then `(boundedLpCLM P hC hb f : X → F)`
agrees with `(P f : X → F)` almost everywhere with respect to `μ`. -/
private theorem ae_boundedLpCLM {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace X] {μ : Measure X}
    (P : E →L[ℝ] Lp F 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f, ∀ᵐ x ∂μ, ‖P f x‖ ≤ C * ‖f‖) (f : E) :
    (boundedLpCLM P hC hb f : X → F) =ᵐ[μ] (P f : X → F) :=
  (memLp_top_of_bound (Lp.aestronglyMeasurable (P f)) _ (hb f)).coeFn_toLp

/-- The bounded spatial background depends continuously on the energy field.
This map gives the time measurability needed for the continuous collision form. -/
def boundedBackgroundComponent (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    PhaseSobolev s m₀ k →L[ℝ] Lp (Hᵣ s (k - 2 * (m₀ : ℝ))) ⊤ (volume : Measure Position) := by
  let P := lowerPhaseEnergyComponent (s := s) (commonWeight_le m₀ k none)
  let h := exists_ae_bound_background_derivative (s := s) (m₀ := m₀) (k := k)
  exact boundedLpCLM P (Classical.choose_spec h).1 (Classical.choose_spec h).2

theorem ae_boundedBackgroundComponent {s k : ℝ} {m₀ : ℝ≥0}
    {f : PhaseSobolev s m₀ k} (hf : f.IsReal) :
    (fun x => (boundedBackgroundComponent s m₀ k f x).val.toDistribution) =ᵐ[volume]
      fun x => (f.derivative none x).toDistribution := by
  let P := lowerPhaseEnergyComponent (s := s) (commonWeight_le m₀ k none)
  let h := exists_ae_bound_background_derivative (s := s) (m₀ := m₀) (k := k)
  have he := ae_boundedLpCLM P (Classical.choose_spec h).1 (Classical.choose_spec h).2 f
  filter_upwards [he, ae_lowerRealPhaseComponent none (commonWeight_le m₀ k none) hf] with x hx hy
  change boundedBackgroundComponent s m₀ k f x = P f x at hx
  exact (congrArg (fun v => v.val.toDistribution) hx).trans hy

/-- The spatially bounded field at any smaller admissible velocity weight. -/
def lowerBackgroundComponent {s k d : ℝ} {m₀ : ℝ≥0} (h : d ≤ k - 2 * (m₀ : ℝ)) :
    PhaseSobolev s m₀ k →L[ℝ] Lp (Hᵣ s d) ⊤ (volume : Measure Position) :=
  ((realVelocityInclusion (s := s) le_rfl h).compLpL ⊤ volume).comp
    (boundedBackgroundComponent s m₀ k)

theorem ae_lowerBackgroundComponent {s k d : ℝ} {m₀ : ℝ≥0} (h : d ≤ k - 2 * (m₀ : ℝ))
    {f : PhaseSobolev s m₀ k} (hf : f.IsReal) :
    (fun x => (lowerBackgroundComponent h f x).val.toDistribution) =ᵐ[volume]
      fun x => (f.derivative none x).toDistribution := by
  let A := realVelocityInclusion (s := s) le_rfl h
  let U := boundedBackgroundComponent s m₀ k f
  filter_upwards [A.coeFn_compLpL U, ae_boundedBackgroundComponent hf] with x hx he
  change (A.compLpL ⊤ volume U x).val.toDistribution = _
  rw [hx]
  change (spatialCollisionWeakInclusion le_rfl h (U x).val).toDistribution = _
  rw [toDistribution_spatialCollisionWeakInclusion]
  exact he

private theorem exists_lowerBackgroundBound {k d : ℝ} {m₀ : ℝ≥0} (s : ℝ)
    (h : d ≤ k - 2 * (m₀ : ℝ)) :
    ∃ C > (0 : ℝ), ∀ f : PhaseSobolev s m₀ k, ‖lowerBackgroundComponent h f‖ ≤ C * ‖f‖ := by
  let L := lowerBackgroundComponent (s := s) h
  exact L.bound

/-- A bound for the spatial supremum of the lower-weight background. -/
def lowerBackgroundBound {k d : ℝ} {m₀ : ℝ≥0} (s : ℝ)
    (h : d ≤ k - 2 * (m₀ : ℝ)) : ℝ := Classical.choose (exists_lowerBackgroundBound s h)

/-- If `d ≤ k - 2 * (m₀ : ℝ)`, then `lowerBackgroundBound s h` is positive. -/
theorem lowerBackgroundBound_pos {k d : ℝ} {m₀ : ℝ≥0} (s : ℝ)
    (h : d ≤ k - 2 * (m₀ : ℝ)) : 0 < lowerBackgroundBound s h :=
  (Classical.choose_spec (exists_lowerBackgroundBound s h)).1

theorem lowerBackgroundComponent_norm_le {s k d : ℝ} {m₀ : ℝ≥0}
    (h : d ≤ k - 2 * (m₀ : ℝ)) (f : PhaseSobolev s m₀ k) :
    ‖lowerBackgroundComponent h f‖ ≤ lowerBackgroundBound s h * ‖f‖ :=
  (Classical.choose_spec (exists_lowerBackgroundBound s h)).2 f

end KineticTheory.Boltzmann.AMSY
