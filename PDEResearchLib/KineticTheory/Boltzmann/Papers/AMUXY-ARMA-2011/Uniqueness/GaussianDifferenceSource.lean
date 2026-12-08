import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GaussianEnergy

/-! # The two collision sources in the uniqueness energy estimate -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "D" => VelocityDissipationSpace
local notation "W" => PlainCollisionGraph

theorem memLp_source_add {E : Type*} [NormedAddCommGroup E] {ν : Measure ℝ}
    {f g : ℝ → E} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) : MemLp (f + g) 2 ν :=
  hf.add hg

/-- Polarization selects the two source fields in (4.4) with a common velocity form.
Their graph actions and their weighted compact tests use the same realizations. -/
theorem exists_gaussianWeightedDifferenceSource
    {K : CollisionKernel 3} {s γ α ℓ ρ κ T ρ₀ a b w : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hT : 0 < T) (hκ : 0 ≤ κ) (hρT : 0 < ρ - κ * T) (hρ : ρ < ρ₀)
    (hα : 3 / 2 < α) (ha : s ≤ a) (hb : s ≤ b) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (R : V → D K →ₗ[ℝ] Hᵣ s (γ / 2 - ℓ))
    (hR : ∀ x d, ‖R x d‖ ≤ C * bracket x ^ (-α) * ‖d‖)
    (hRep : ∀ x d, (weightedSobolevToL2 hK.s_pos.le (R x d).1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (γ / 2 - ℓ) *
        (phaseVelocityWeight α ℓ (x, v) * d.toL2 v) : ℝ) : ℂ)))
    (Γ : Icc (0 : ℝ) T → L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s (γ / 2 - ℓ) →L[ℝ] ℝ)
    (hΓ : ∀ t f g h, ‖Γ t f g h‖ ≤ A * ‖f‖ * ‖g‖ * ‖h‖)
    (hΓS : ∀ t (f g h : 𝓢(V, ℝ)),
      Γ t (f.toLp 2) (WeightedBesselPotentialSpace.ofRealSchwartzₗ s w g)
        (WeightedBesselPotentialSpace.ofRealSchwartzₗ s (γ / 2 - ℓ) h) =
      modifiedWeakCollision K ρ κ t f g h)
    (hΓm : ∀ {f : ℝ × V → L²} {g : ℝ × V → Hᵣ s w} {h : ℝ × V → Hᵣ s (γ / 2 - ℓ)},
      let μ := (volume.restrict (Ioo 0 T)).prod (volume : Measure V)
      AEStronglyMeasurable f μ → AEStronglyMeasurable g μ → AEStronglyMeasurable h μ →
      AEStronglyMeasurable (fun p => Γ (projIcc 0 T hT.le p.1) (f p) (g p) (h p)) μ)
    {F G : ℝ → Phase → ℝ} (hF : HasGaussianVelocitySlices T a ρ₀ F)
    (hG : HasGaussianVelocitySlices T b ρ₀ G) :
    let ν := volume.restrict (Ioo 0 T)
    let time := projIcc 0 T hT.le
    ∃ (Q : ℝ → StrongDual ℝ (W K)) (u₁ uΔ : ℝ × V → L²) (UΔ U₂ : ℝ × V → Hᵣ s w),
      MemLp Q 2 ν ∧
      (∀ᵐ t ∂ν, ∀ h : W K,
        let B₁ (x : V) := Γ (time t) (u₁ (t, x)) (UΔ (t, x)) (R x ((plainGraphSections K h) x))
        let B₂ (x : V) := Γ (time t) (uΔ (t, x)) (U₂ (t, x)) (R x ((plainGraphSections K h) x))
        Q t h = (∫ x, B₁ x) + (∫ x, B₂ x) ∧ Integrable B₁ volume ∧ Integrable B₂ volume) ∧
      (∀ᵐ t ∂ν, ∀ᵐ x : V,
        (u₁ (t, x) : V → ℝ) =ᵐ[volume] gaussianWeightedSlice (ρ - κ * t) (F t) x ∧
        (uΔ (t, x) : V → ℝ) =ᵐ[volume] gaussianWeightedSlice (ρ - κ * t) ((F - G) t) x ∧
        (UΔ (t, x)).1.toDistribution = ((LpComplexification.ofRealLp (uΔ (t, x)) :
          Lp ℂ 2 volume) : TemperedDistribution V ℂ) ∧
        ∃ v : L², (v : V → ℝ) =ᵐ[volume] gaussianWeightedSlice (ρ - κ * t) (G t) x ∧
          (U₂ (t, x)).1.toDistribution = ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) :
            TemperedDistribution V ℂ)) ∧
      ∀ (φ : smoothCollisionCore) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
        (hηc : HasCompactSupport η) (hEnd : ∃ τ < T, ∀ t ≥ τ, η t = 0),
        compactWeightedCollisionDifference K ρ κ α ℓ F G (separatedPhaseTest φ η hη hηc hEnd) =
          ∫ t in Ioo 0 T, Q t (hK.smoothGraphLinear 0 0 0 φ) * η t := by
  intro ν time
  have hD := (hF.mono_order ha).sub (hG.mono_order hb)
  have hFirst := @exists_gaussianModifiedCollisionSource K s γ α ℓ ρ κ T ρ₀ a s w
    hK hγ hT hκ hρT hρ hα le_rfl A C hA hC R hR hRep Γ hΓ hΓS hΓm F (F - G) hF hD
  have hSecond := @exists_gaussianModifiedCollisionSource K s γ α ℓ ρ κ T ρ₀ s b w
    hK hγ hT hκ hρT hρ hα hb A C hA hC R hR hRep Γ hΓ hΓS hΓm (F - G) G hD hG
  obtain ⟨Q₁, u₁, UΔ, hQ₁, hEval₁, hRep₁, hTest₁⟩ := hFirst
  obtain ⟨Q₂, uΔ, U₂, hQ₂, hEval₂, hRep₂, hTest₂⟩ := hSecond
  refine ⟨Q₁ + Q₂, u₁, uΔ, UΔ, U₂, memLp_source_add hQ₁ hQ₂, ?_, ?_, ?_⟩
  · filter_upwards [hEval₁, hEval₂] with t ht ht'
    intro v
    exact ⟨congrArg₂ (· + ·) (ht v).2 (ht' v).2, (ht v).1, (ht' v).1⟩
  · filter_upwards [hRep₁, hRep₂] with t ht ht'
    filter_upwards [ht, ht'] with x hx hx'
    obtain ⟨v, hv, hV⟩ := hx.2
    have he : v = uΔ (t, x) := Lp.ext (hv.trans hx'.1.symm)
    exact ⟨hx.1, hx'.1, he ▸ hV, hx'.2⟩
  · intro φ η hη hηc hEnd
    let h := hK.smoothGraphLinear 0 0 0 φ
    have hη₂ : MemLp η 2 ν := (hη.continuous.memLp_of_hasCompactSupport hηc).restrict _
    have hi₁ := ((ContinuousLinearMap.apply ℝ ℝ h).comp_memLp' hQ₁).integrable_mul hη₂
    have hi₂ := ((ContinuousLinearMap.apply ℝ ℝ h).comp_memLp' hQ₂).integrable_mul hη₂
    simp only [compactWeightedCollisionDifference, hTest₁ φ η hη hηc hEnd, hTest₂ φ η hη hηc hEnd]
    change _ = ∫ t in Ioo 0 T, (Q₁ t h + Q₂ t h) * η t
    simp only [add_mul]
    exact (integral_add hi₁ hi₂).symm

end KineticTheory.Boltzmann.AMUXY.ARMA
