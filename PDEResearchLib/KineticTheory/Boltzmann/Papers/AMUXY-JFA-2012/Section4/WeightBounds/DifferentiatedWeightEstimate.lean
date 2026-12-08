import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.LocalBackgroundCommutator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.MaxwellianCommutatorBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalBounds

/-! # The two weight-commutator alternatives for every Maxwellian derivative

The commutator terms `A₁` in the proof of Proposition 4.6 of [AMUXY12] are estimated by applying
Corollary 3.15 to `T(f, ·, ∂^{β₃} μ^{1/2})`. This file proves that estimate for every Maxwellian
derivative background. With `β = γ + 2s`, `a = 2(ℓ - s)` and `‖·‖_{L²_{b/2}}` the norm with
weight `⟨v⟩^{b/2}`:

  `|([W^ℓ, T(f, ·, ∂^E μ^{1/2})] g, h)| ≤ C (‖f‖_{L²_{β/2}} ‖g‖_{L²_{(a+β)/2}}`
  `  + min(‖f‖_{L²} ‖g‖_{L²_{(a+β)/2}}, ‖f‖_{L²_{β/2}} ‖g‖_{L²_{a/2}})`
  `  + min(‖U f‖_{L²} ‖U g‖_{H¹}, ‖U f‖_{L^∞} ‖U g‖_{H^s})) |||h|||`,

where `U = μ^{1/40} ·`. In the notation of (3.8), `‖f‖_{L²_{β/2}} = ‖f‖_{L²_{s+γ/2}}`,
`‖g‖_{L²_{(a+β)/2}} = ‖W^{ℓ-s} g‖_{L²_{s+γ/2}}` and `‖g‖_{L²_{a/2}} = ‖W^{ℓ-s} g‖_{L²}`; the first
local
alternative is stated with `μ^{1/40}` on both inputs. The far region `|v - v_*| > 1` gives the
weighted `L²` terms; the near
region gives the localized alternatives (`LocalBackgroundCommutator`). Both alternatives of each
minimum come from the same cutoff limit.

## Main results

* `IsPowerLawNonCutoff.exists_enorm_backgroundWeightCommutator_le`: the estimate above.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)

/-- The pointwise velocity estimate for the A1 terms of Proposition 4.6.
The alternatives come from the same cutoff limit and can be minimized. The bound is stated on
Schwartz inputs with `ℓ ≥ 0` and a constant independent of `f, g, h`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_backgroundWeightCommutator_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (E : List V) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : V → ℝ) := weightedVelocityEnergy b f ^ (1 / 2 : ℝ)
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : S,
      ‖backgroundWeightCommutator K ℓ (maxwellianDerivative E) f g h‖ₑ ≤ C *
        (L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g) +
          min (eLpNorm (U f : V → ℝ) 2 volume *
            (eLpNorm (fderiv ℝ (U g)) 2 volume + eLpNorm (U g : V → ℝ) 2 volume))
            (eLpNorm (U f : V → ℝ) ⊤ volume *
              ‖(BesselPotentialSpace.ofSchwartz ((U g).postcompCLM Complex.ofRealCLM) :
                BesselPotentialSpace V ℂ s 2)‖ₑ)) * nonIsotropicEnergy K h ^ (1 / 2 : ℝ) := by
  intro β a L
  let m := maxwellianDerivative E
  obtain ⟨A₀, B₀, hA₀, hB₀, hAmp, hDiff⟩ := exists_maxwellianDerivative_commutator_bounds E
  let V₀ : Set Z := {x | 1 < ‖x.1.1 - x.1.2‖}
  have hV₀ : MeasurableSet V₀ := measurableSet_lt measurable_const (by fun_prop)
  have hV₀c : V₀ᶜ = {x : Z | ‖x.1.1 - x.1.2‖ ≤ 1} := by ext x; simp [V₀]
  have hI {ε : ℝ} (hε : 0 < ε) (f g h : S) :=
    (hK.testedCollisionT_cutoff_commutator_eq hε ℓ m f g h).1
  obtain ⟨A, hA, hfar⟩ := hK.exists_enorm_far_cutoff_background_commutator_le ℓ hℓ m
    m.continuous.measurable (ρ := 1 / 4) (by norm_num) hA₀ hB₀ hAmp hDiff
    (fun {ε} hε f g h => (hI hε f g h).integrableOn (s := V₀))
  obtain ⟨B, C, hB, hC, hnear⟩ := hK.exists_enorm_near_cutoff_background_commutator_le ℓ hℓ E
  obtain ⟨D, hD, hG⟩ := hK.exists_L2_gaussianLocalized_le
  obtain ⟨F, hF, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  let P := A + (B + C) * D
  refine ⟨P, by unfold P; finiteness, fun f g h => ?_⟩
  have hhE : nonIsotropicEnergy K h ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hSch h)
  let H := nonIsotropicEnergy K h ^ (1 / 2 : ℝ)
  have hGh : eLpNorm (U h : V → ℝ) 2 volume ≤ D * H := hG h
  let T := L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g)
  let T₁ := eLpNorm (U f : V → ℝ) 2 volume *
    (eLpNorm (fderiv ℝ (U g)) 2 volume + eLpNorm (U g : V → ℝ) 2 volume)
  let T₂ := eLpNorm (U f : V → ℝ) ⊤ volume *
    ‖(BesselPotentialSpace.ofSchwartz ((U g).postcompCLM Complex.ofRealCLM) :
      BesselPotentialSpace V ℂ s 2)‖ₑ
  have hcut (ε : ℝ) (hε : 0 < ε) :
      ‖∫ x, backgroundWeightGain ℓ m f g h x ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤
        P * (T + min T₁ T₂) * H := by
    let μ := (K.angularTruncation ε).collisionMeasure
    let W := backgroundWeightGain ℓ m f g h
    have hf : ‖∫ x in V₀, W x ∂μ‖ₑ ≤ A * T * H := hfar hε f g h hhE
    obtain ⟨h₁, h₂⟩ := hnear hε f g h
    have hn : ‖∫ x in V₀ᶜ, W x ∂μ‖ₑ ≤ ((B + C) * D) * min T₁ T₂ * H := by
      rw [hV₀c]
      let S₀ := {x : Z | ‖x.1.1 - x.1.2‖ ≤ 1}
      let Y := ‖∫ x in S₀, W x ∂μ‖ₑ
      change Y ≤ _
      have h₁' : Y ≤ ((B + C) * D) * T₁ * H := by
        have hu : Y ≤ B * T₁ * eLpNorm (U h : V → ℝ) 2 volume := by
          simpa only [Y, S₀, W, μ, T₁, m, mul_assoc] using h₁
        refine hu.trans ((mul_le_mul_left (mul_le_mul_left (show B ≤ B + C from le_self_add) T₁)
          _).trans ?_)
        exact (mul_le_mul_right hGh _).trans_eq (by ac_rfl)
      have h₂' : Y ≤ ((B + C) * D) * T₂ * H := by
        have hu : Y ≤ C * T₂ * eLpNorm (U h : V → ℝ) 2 volume := by
          simpa only [Y, S₀, W, μ, T₂, m, mul_assoc] using h₂
        refine hu.trans ((mul_le_mul_left (mul_le_mul_left (show C ≤ B + C from le_add_self) T₂)
          _).trans ?_)
        exact (mul_le_mul_right hGh _).trans_eq (by ac_rfl)
      have hmin : Monotone (fun x : ℝ≥0∞ => ((B + C) * D) * x * H) :=
        fun _ _ h => mul_le_mul_left (mul_le_mul_right h _) _
      exact (le_min h₁' h₂').trans_eq (hmin.map_min).symm
    change ‖∫ x, W x ∂μ‖ₑ ≤ _
    rw [← integral_add_compl hV₀ (hI hε f g h)]
    have hAP : A ≤ P := le_self_add
    have hBP : (B + C) * D ≤ P := le_add_self
    refine (enorm_add_le _ _).trans ((add_le_add
      (hf.trans (mul_le_mul_left (mul_le_mul_left hAP T) H))
      (hn.trans (mul_le_mul_left (mul_le_mul_left hBP (min T₁ T₂)) H))).trans_eq ?_)
    simp only [T, mul_add, add_mul, add_assoc]
  have ht := continuous_enorm.continuousAt.tendsto.comp (hK.tendsto_backgroundWeightGain E ℓ f g h)
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact le_of_tendsto ht (hε.mono hcut)

end KineticTheory.Boltzmann
