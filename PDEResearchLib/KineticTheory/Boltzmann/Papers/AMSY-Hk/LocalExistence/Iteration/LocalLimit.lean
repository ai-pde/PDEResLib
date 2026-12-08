import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.Limit
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.WeakEquationWeights
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.NonNegativity.DensityLimit

/-! # Passing from the frozen iteration to the local solution class -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- The strong limit at the lower velocity weight solves the full
equation and is nonnegative at the original weight. The uniform energy
and dissipation bounds come from the high-weight lift. -/
theorem isLocalSolution_of_strong_iteration_limit {K : CollisionKernel 3}
    {s γ l k T δ : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hl : 9 / 2 < derivativeWeight m₀ l none) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (g₀ : PhaseSobolev 0 m₀ l) (f₀ : PhaseSobolev 0 m₀ k) (hdata : g₀.SameFunction f₀)
    (g : ℕ → ℝ → PhaseSobolev 0 m₀ l) (G : ℝ → PhaseSobolev 0 m₀ l)
    (f : ℝ → PhaseSobolev 0 m₀ k) :
    let ν := volume.restrict (Ioo 0 T)
    ∀ (hg : ∀ n, MemLp (g n) 2 ν) (hG : MemLp G 2 ν),
      (∀ n, FrozenWeakEquation K T (g n) (g (n + 1)) g₀) →
      (∀ n, ∀ᵐ t ∂ν, (g n t).HasNonnegativeDensity) →
      Tendsto (fun j => (PhaseSobolev.memLp_top_derivative (hg j)).toLp _) atTop
        (𝓝 ((PhaseSobolev.memLp_top_derivative hG).toLp _)) →
      (∀ᵐ t ∂ν, (G t).SameFunction (f t)) → MemLp f ⊤ ν →
      (∀ᵐ t ∂ν, (f t).IsReal) → eLpNorm f ⊤ ν ≤ ENNReal.ofReal δ →
      HasVelocityDissipation s γ T f (δ ^ 2) → IsLocalSolution K s γ T δ f₀ f := by
  intro ν hg hG hEq hPos hlim hRep hf hReal hBound hDiss
  have hlim' := hlim.comp (tendsto_add_atTop_nat 1)
  have hGE : FrozenWeakEquation K T G G g₀ :=
    frozen_weak_equation_of_strong_top_limit hK hk hs hγ.le hγ₁ hkin hl
      g₀ g (fun j => g (j + 1)) G G hg (fun j => hg (j + 1)) hG hG hEq hlim hlim'
  have hFE : FrozenWeakEquation K T f f f₀ :=
    (frozenWeakEquation_iff_of_sameFunction hK hk hs hγ.le hγ₁ hkin hl hRep hRep hdata).mp hGE
  have hGp : ∀ᵐ t ∂ν, (G t).HasNonnegativeDensity :=
    ae_hasNonnegativeDensity_of_tendsto_phase_time
      (fun j => PhaseSobolev.memLp_top_derivative (hg j)) (PhaseSobolev.memLp_top_derivative hG)
      hPos hlim
  have hFp : ∀ᵐ t ∂ν, (f t).HasNonnegativeDensity := by
    filter_upwards [hGp, hRep] with t ht he
    exact (PhaseSobolev.hasNonnegativeDensity_iff_of_sameFunction he).mp ht
  exact ⟨isWeakSolution_of_frozen_fixed_point hK hfwd hk hkin hs₀ hs hγ hγ₁ hw f₀ f
    hf hReal hFE, hFp, hBound, hDiss⟩

end KineticTheory.Boltzmann.AMSY
