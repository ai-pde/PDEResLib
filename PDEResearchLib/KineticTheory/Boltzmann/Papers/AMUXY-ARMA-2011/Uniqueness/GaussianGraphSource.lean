import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.SourceSlices
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.SpatialCollisionSource
import Mathlib.Topology.Order.ProjIcc

/-! # The collision sources for Gaussian weak solutions -/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff WeakSolutions

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace
local notation "W" => PlainCollisionGraph
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "S" => 𝓢(V, ℝ)

theorem gaussianProfile_eq_gaussianWeightedSlice (ρ κ : ℝ)
    (F : ℝ → Phase → ℝ) (t : ℝ) (x v : V) :
    gaussianProfile ρ κ F t (x, v) = gaussianWeightedSlice (ρ - κ * t) (F t) x v := by
  simp [gaussianProfile, gaussianGauge, gaussianWeightedSlice, bracket_sq]

theorem gaussianProfile_sub (ρ κ : ℝ) (F G : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) :
    gaussianProfile ρ κ (F - G) t z = gaussianProfile ρ κ F t z - gaussianProfile ρ κ G t z := by
  simp [gaussianProfile, mul_sub]

/-- The unweighted velocity inputs to the collision source have measurable L² sections
with a common bound in time and position. -/
theorem HasGaussianVelocitySlices.exists_source_L2Field
    {a ρ₀ ρ κ T : ℝ} {F : ℝ → Phase → ℝ}
    (hF : HasGaussianVelocitySlices T a ρ₀ F) (hκ : 0 ≤ κ) (hρ : ρ ≤ ρ₀) :
    let ν := volume.restrict (Ioo 0 T)
    ∃ (M : ℝ) (u : ℝ × V → L²), 0 ≤ M ∧ AEStronglyMeasurable u (ν.prod volume) ∧
      ∀ᵐ t ∂ν, ∀ᵐ x : V, (u (t, x) : V → ℝ) =ᵐ[volume]
        gaussianWeightedSlice (ρ - κ * t) (F t) x ∧ ‖u (t, x)‖ ≤ M := by
  intro ν
  obtain ⟨hm, M, b, hb, hS⟩ := hF
  let f (y : (ℝ × V) × V) := gaussianProfile ρ κ F y.1.1 (y.1.2, y.2)
  have hf : Measurable f :=
    ((contDiff_gaussianGauge ρ κ).continuous.measurable.mul hm).comp (by fun_prop)
  let u := sectionLp 2 volume f
  have hu := aestronglyMeasurable_sectionLp (p := 2) (ν := (volume : Measure V))
    (μ := ν.prod volume) (by norm_num)
    hf.aestronglyMeasurable
  refine ⟨max M 0, u, le_max_right _ _, hu, ?_⟩
  have he := ae_eLpNorm_gaussianProfile_le hm hρ hκ
    (hS.mono fun _ ht => ht.mono fun _ hx => hx.1)
  filter_upwards [Measure.ae_ae_of_ae_prod he] with t ht
  filter_upwards [ht] with x hx
  have hp : MemLp (fun v => f ((t, x), v)) 2 volume :=
    ⟨(hf.comp measurable_prodMk_left).aestronglyMeasurable,
      hx.trans_lt ENNReal.ofReal_lt_top⟩
  change (sectionLp 2 volume f (t, x) : V → ℝ) =ᵐ[volume] _ ∧
    ‖sectionLp 2 volume f (t, x)‖ ≤ _
  rw [sectionLp_of_memLp hp, Lp.norm_toLp]
  exact ⟨hp.coeFn_toLp.trans (ae_of_all _ fun v =>
      gaussianProfile_eq_gaussianWeightedSlice ρ κ F t x v),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
      ENNReal.toReal_ofReal'⟩

set_option maxHeartbeats 1600000 in
/-- The Gaussian slice fields give a graph-dual source and identify its action on
weighted compact tests. The same pairing is available on every graph test. -/
theorem exists_gaussianModifiedCollisionSource
    {K : CollisionKernel 3} {s γ α ℓ ρ κ T ρ₀ a b w : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hT : 0 < T) (hκ : 0 ≤ κ) (hρT : 0 < ρ - κ * T) (hρ : ρ < ρ₀)
    (hα : 3 / 2 < α) (hb : s ≤ b) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (R : V → D K →ₗ[ℝ] Hᵣ s (γ / 2 - ℓ))
    (hR : ∀ x d, ‖R x d‖ ≤ C * bracket x ^ (-α) * ‖d‖)
    (hRep : ∀ x d, (weightedSobolevToL2 hK.s_pos.le (R x d).1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (γ / 2 - ℓ) *
        (phaseVelocityWeight α ℓ (x, v) * d.toL2 v) : ℝ) : ℂ)))
    (Γ : Icc (0 : ℝ) T → L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s (γ / 2 - ℓ) →L[ℝ] ℝ)
    (hΓ : ∀ t f g h, ‖Γ t f g h‖ ≤ A * ‖f‖ * ‖g‖ * ‖h‖)
    (hΓS : ∀ t (f g h : S), Γ t (f.toLp 2) (WeightedBesselPotentialSpace.ofRealSchwartzₗ s w g)
      (WeightedBesselPotentialSpace.ofRealSchwartzₗ s (γ / 2 - ℓ) h) =
        modifiedWeakCollision K ρ κ t f g h)
    (hΓm : ∀ {f : ℝ × V → L²} {g : ℝ × V → Hᵣ s w} {h : ℝ × V → Hᵣ s (γ / 2 - ℓ)},
      let μ := (volume.restrict (Ioo 0 T)).prod (volume : Measure V)
      AEStronglyMeasurable f μ → AEStronglyMeasurable g μ → AEStronglyMeasurable h μ →
      AEStronglyMeasurable (fun p => Γ (projIcc 0 T hT.le p.1) (f p) (g p) (h p)) μ)
    {F G : ℝ → Phase → ℝ} (hF : HasGaussianVelocitySlices T a ρ₀ F)
    (hG : HasGaussianVelocitySlices T b ρ₀ G) :
    let ν := volume.restrict (Ioo 0 T)
    ∃ (Q : ℝ → StrongDual ℝ (W K)) (u : ℝ × V → L²) (U : ℝ × V → Hᵣ s w),
      MemLp Q 2 ν ∧
      (∀ᵐ t ∂ν, ∀ h : W K,
        let B (x : V) :=
          Γ (projIcc 0 T hT.le t) (u (t, x)) (U (t, x)) (R x ((plainGraphSections K h) x))
        Integrable B volume ∧ Q t h = ∫ x, B x) ∧
      (∀ᵐ t ∂ν, ∀ᵐ x : V, (u (t, x) : V → ℝ) =ᵐ[volume]
        gaussianWeightedSlice (ρ - κ * t) (F t) x ∧
        ∃ v : L², (v : V → ℝ) =ᵐ[volume] gaussianWeightedSlice (ρ - κ * t) (G t) x ∧
          (U (t, x)).1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) :
            TemperedDistribution V ℂ)) ∧
      ∀ (φ : smoothCollisionCore) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
        (hηc : HasCompactSupport η) (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0),
        compactModifiedCollision K ρ κ
          (fun y => gaussianProfile ρ κ F y.1 y.2) (fun y => gaussianProfile ρ κ G y.1 y.2)
          (weightPhaseTest (separatedPhaseTest φ η hη hηc hEnd) (phaseVelocityWeight α ℓ)
            (contDiff_phaseVelocityWeight α ℓ)) =
          ∫ t in Ioo 0 T, Q t (hK.smoothGraphLinear 0 0 0 φ) * η t := by
  intro ν
  let time := projIcc 0 T hT.le
  have hFfield := @HasGaussianVelocitySlices.exists_source_L2Field a ρ₀ ρ κ T F hF hκ hρ.le
  obtain ⟨M, u, hM, hum, hu⟩ := hFfield
  have hGfield := @HasGaussianVelocitySlices.exists_source_velocityField s b ρ₀ ρ κ T G
    hG hK.s_pos.le hb hκ hρ w
  obtain ⟨d, U, hd, hUm, hU⟩ := hGfield
  have hNorm : ∀ᵐ t ∂ν, ∀ᵐ x : V, ‖u (t, x)‖ ≤ M ∧ ‖U (t, x)‖ ≤ ‖d t‖ := by
    filter_upwards [hu, hU] with t ht ht'
    filter_upwards [ht, ht'] with x hx hx'
    exact ⟨hx.2, hx'.choose_spec.2.2.trans (le_abs_self _)⟩
  obtain ⟨Q, hQ, hEval⟩ := exists_memLp_modifiedCollisionSource hK.s_pos.le hα hC hA
    (contDiff_phaseVelocityWeight α ℓ) R hR hRep time Γ hΓ hum hUm (hΓm hum hUm) hM hd hNorm
  refine ⟨Q, u, U, hQ, hEval, ?_, ?_⟩
  · filter_upwards [hu, hU] with t ht ht'
    filter_upwards [ht, ht'] with x hx hx'
    obtain ⟨v, hv, hV, _⟩ := hx'
    exact ⟨hx.1, v, hv, hV⟩
  obtain ⟨M₀, _, _, hFs⟩ := hF.2
  obtain ⟨N₀, _, _, hGs⟩ := hG.2
  let B (p : ℝ × V) := Γ (time p.1) (u p) (U p)
  have hCut : ∀ᵐ t ∂ν, ∀ᵐ x : V, ∀ ψ : S, HasCompactSupport (ψ : V → ℝ) →
      Tendsto (fun ε => modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t
        (fun v => gaussianProfile ρ κ F t (x, v)) (fun v => gaussianProfile ρ κ G t (x, v)) ψ)
        (𝓝[>] 0) (𝓝 (B (t, x) (WeightedBesselPotentialSpace.ofRealSchwartzₗ s (γ / 2 - ℓ) ψ)))
        := by
    filter_upwards [hu, hU, hFs, hGs, ae_restrict_mem measurableSet_Ioo]
      with t hfu hgu hfs hgs ht
    have hti : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    filter_upwards [hfu, hgu, hfs, hgs] with x hfx hgx hfsx hgsx
    intro ψ hψ
    obtain ⟨v, hv, hV, _⟩ := hgx
    have he : time t = ⟨t, hti⟩ := projIcc_of_mem _ hti
    simpa only [gaussianProfile_eq_gaussianWeightedSlice, B, he] using
      modifiedCutoff_tendsto_of_source_repr hK hγ hκ hT.le hρT hti hK.s_pos.le hρ
        (Γ ⟨t, hti⟩) (hΓS ⟨t, hti⟩) (f := F t) (g := G t) (hF.1.comp measurable_prodMk_left)
        (hG.1.comp measurable_prodMk_left) x hfsx.1 (hgsx.2.mono_order hb) hfx.1 hv hV ψ hψ
  have hf := ae_eLpNorm_gaussianProfile_le hF.1 hρ.le hκ
    (hFs.mono fun _ ht => ht.mono fun _ hx => hx.1)
  have hg := ae_eLpNorm_gaussianProfile_le hG.1 hρ.le hκ
    (hGs.mono fun _ ht => ht.mono fun _ hx => hx.1)
  exact compactModifiedCollision_weight_separated_of_graphSource hK hκ hρT
    (contDiff_phaseVelocityWeight α ℓ) R hRep
    ((contDiff_gaussianGauge ρ κ).continuous.measurable.mul hF.1)
    ((contDiff_gaussianGauge ρ κ).continuous.measurable.mul hG.1)
    (M := ENNReal.ofReal M₀) (N := ENNReal.ofReal N₀)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (hf.and hg) B hCut
    (hEval.mono fun _ ht h => (ht h).2)

end KineticTheory.Boltzmann.AMUXY.ARMA
