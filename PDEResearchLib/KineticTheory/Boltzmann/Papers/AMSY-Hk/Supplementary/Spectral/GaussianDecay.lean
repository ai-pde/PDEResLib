import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.GaussianDecay
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedGap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.PhaseMacroProjection

/-!
# Decay of `e^{t (L(µ) - v · ∇ₓ)}` in the Gaussian phase space

The semigroup of `L(µ) - v · ∇ₓ` on `GaussianPhaseSpace 3 = L²(𝕋³; L²(ℝ³))` is assembled from the
mode semigroups `e^{t Lₙ}` (`ModeGeneration`) through Parseval's identity: in the Fourier
coefficients `f̂(n)` of `f`, `(e^{t 𝓛} f)^(n) = e^{t Lₙ} f̂(n)`. The assembly is generic: a family
of contraction semigroups on a Hilbert space `H`, indexed by `ℤ^ι`, gives a contraction semigroup
on `L²(𝕋^ι; H)` (`phaseSemigroup`) whose generator acts mode by mode
(`torusModeCoeff_generator`, `mem_generator_domain_of_forall`). With the hypocoercive decay of
the modes (`HypocoercivityModes`),

  `‖(1 - π) e^{t 𝓛}‖ ≤ 2 e^{-κ t}`,

where `π = phaseMacroProj 3` (`PhaseMacroProjection`, reused: `Π` on the zero mode, `0` on the
others) is the orthogonal projection onto the null space `span{µ^{1/2}, v µ^{1/2}, |v|² µ^{1/2}}`
(constant in `x`). This is the small-space hypothesis `hl` of the enlargement theorem
`C0Semigroup.norm_comp_sub_projection_le_of_enlargement` (G4) for AMSY Cor. 4.2.

AMSY §4.1 obtain only the localization of the spectrum (Thm 4.2, whose eigenpair claim is false,
audit issue I4); the decay needed by the enlargement is proved here by hypocoercivity.

## Hypotheses

As in `ModeGeneration`: the angular tail bound of order `2s`, `0 < s < 1`, `γ + 2s ≥ 0`, the
kinetic factor `r^γ` and the local lower bound near grazing, all implied by AMSY's (1.3).

## Main definitions

* `lpDiag A`: the diagonal operator `(xₙ) ↦ (Aₙ xₙ)` on `ℓ²(ι; H)`;
* `phaseSemigroup S hS`: the semigroup on `L²(𝕋^ι; H)` with modes `S n`.

## Main results

* `torusModeCoeff_phaseSemigroup`, `phaseSemigroup_isBound`: modes and contractivity;
* `torusModeCoeff_generator`, `mem_generator_domain_of_forall`: the generator, mode by mode;
* `norm_sub_zeroModeProj_comp_le`: decay modulo a zero-mode projection;
* `exists_modeSemigroups`, `exists_phaseSemigroup_decay`: the Boltzmann instance,
  `‖(1 - π) e^{t 𝓛}‖ ≤ 2 e^{-κ t}`.

## Implementation note

`GaussianVelocitySpace 3` carries two definitionally equal `NormedSpace ℂ` instances (the `Lp`
one and the one of its inner product space); unifying them inside generator domains is very
slow. The construction is therefore generic in `H`, and the Boltzmann statements are phrased
for `phaseSemigroup S hS` with `(S n).generator = modeOperator K n` rather than for an abstract
`l : C0Semigroup ℂ (GaussianPhaseSpace 3)`.
-/

open MeasureTheory Filter Set PDEResLib Complex
open scoped ENNReal NNReal InnerProductSpace Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-! ### Diagonal operators on `ℓ²` -/

section Diagonal

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

end Diagonal

/-! ### The semigroup on `L²(𝕋^ι; H)` assembled from modes -/

section Phase

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The space of square-integrable functions `Lp H 2 (volume : Measure (UnitAddTorus ι))`. -/
local notation "L²H" => Lp H 2 (volume : Measure (UnitAddTorus ι))

variable (S : (ι → ℤ) → C0Semigroup ℂ H) (hS : ∀ n, (S n).IsBound 1 0)

/-! ### The generator, mode by mode -/

/-- **The generator acts mode by mode**: `(𝓛 f)^(n) = Gₙ f̂(n)`, `Gₙ` the generator of the
`n`-th mode semigroup. -/
theorem torusModeCoeff_generator (f : (phaseSemigroup S hS).generator.domain) (n : ι → ℤ) :
    ∃ hn : torusModeCoeff H n f ∈ (S n).generator.domain,
      torusModeCoeff H n ((phaseSemigroup S hS).generator f) = (S n).generator ⟨_, hn⟩ := by
  have hg := (phaseSemigroup S hS).hasGenAt_generator f
  have hgen : (S n).HasGenAt (torusModeCoeff H n f)
      (torusModeCoeff H n ((phaseSemigroup S hS).generator f)) := by
    have := ((torusModeCoeff H n).continuous.tendsto _).comp hg
    refine this.congr' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => ?_)
    rw [Function.comp_apply, ContinuousLinearMap.map_smul_of_tower, map_sub]
    exact congrArg (fun z => h⁻¹ • (z - torusModeCoeff H n f))
      (torusModeCoeff_phaseSemigroup S hS hh.le f n)
  exact ⟨(S n).mem_domain_of_hasGenAt hgen, ((S n).generator_eq_of_hasGenAt _ hgen).symm⟩

/-- `‖h⁻¹ (T h x - x)‖ ≤ ‖G x‖` for a contraction semigroup and `x ∈ D(G)`. -/
private theorem norm_diffQuot_le (T : C0Semigroup ℂ H) (hT : T.IsBound 1 0)
    (x : T.generator.domain) {h : ℝ} (hh : 0 < h) :
    ‖h⁻¹ • (T h x - x)‖ ≤ ‖T.generator x‖ := by
  rw [T.sub_eq_integral x hh.le, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
  have hb : ∀ s ∈ Set.uIoc (0 : ℝ) h, ‖T s (T.generator x)‖ ≤ ‖T.generator x‖ := by
    intro s hs
    rw [Set.uIoc_of_le hh.le] at hs
    have := hT.norm_apply_le hs.1.le (T.generator x)
    simpa using this
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_pos hh] at this
  calc h⁻¹ * ‖∫ s in (0 : ℝ)..h, T s (T.generator x)‖ ≤ h⁻¹ * (‖T.generator x‖ * h) :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.2 hh.le)
    _ = ‖T.generator x‖ := by field_simp

/-- **Converse**: if every coefficient `f̂(n)` lies in the domain of the `n`-th generator and the
`Gₙ f̂(n)` are the coefficients of some `g`, then `f ∈ D(𝓛)` and `𝓛 f = g`. -/
theorem mem_generator_domain_of_forall (f g : L²H)
    (hfg : ∀ n, ∃ hn : torusModeCoeff H n f ∈ (S n).generator.domain,
      torusModeCoeff H n g = (S n).generator ⟨_, hn⟩) :
    ∃ hf : f ∈ (phaseSemigroup S hS).generator.domain,
      (phaseSemigroup S hS).generator ⟨f, hf⟩ = g := by
  choose hn hg using hfg
  have hgen : (phaseSemigroup S hS).HasGenAt f g := by
    unfold C0Semigroup.HasGenAt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ h : ℝ, 0 < h → ‖h⁻¹ • (phaseSemigroup S hS h f - f) - g‖ ^ 2 =
        ∑' n, ‖h⁻¹ • (S n h (torusModeCoeff H n f) - torusModeCoeff H n f) -
          (S n).generator ⟨_, hn n⟩‖ ^ 2 := by
      intro h hh
      refine ((hasSum_sq_norm_torusModeCoeff _).tsum_eq).symm.trans ?_
      congr 1
      ext1 n
      rw [map_sub, ContinuousLinearMap.map_smul_of_tower, map_sub,
        torusModeCoeff_phaseSemigroup S hS hh.le, hg n]
    have hz : Summable fun n => ‖(S n).generator ⟨_, hn n⟩‖ ^ 2 := by
      have := (hasSum_sq_norm_torusModeCoeff g).summable
      exact this.congr fun n => by rw [hg n]
    have hT : Tendsto (fun h : ℝ => ∑' n, ‖h⁻¹ • (S n h (torusModeCoeff H n f) -
        torusModeCoeff H n f) - (S n).generator ⟨_, hn n⟩‖ ^ 2) (𝓝[>] 0)
        (𝓝 (∑' _ : ι → ℤ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun n => (2 * ‖(S n).generator ⟨_, hn n⟩‖) ^ 2)
        (hz.mul_left 4 |>.congr fun n => by ring) (fun n => ?_) ?_
      · have hgn := (S n).hasGenAt_generator ⟨_, hn n⟩
        have := (tendsto_iff_norm_sub_tendsto_zero.1 hgn).pow 2
        simpa using this
      · refine eventually_nhdsWithin_of_forall fun h (hh : 0 < h) n => ?_
        rw [norm_pow, norm_norm]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        refine (norm_sub_le _ _).trans ?_
        have := norm_diffQuot_le (S n) (hS n) ⟨_, hn n⟩ hh
        change ‖h⁻¹ • (S n h (torusModeCoeff H n f) - torusModeCoeff H n f)‖ +
          ‖(S n).generator ⟨_, hn n⟩‖ ≤ _
        linarith
    rw [tsum_zero] at hT
    have hsq : Tendsto (fun h => ‖h⁻¹ • (phaseSemigroup S hS h f - f) - g‖ ^ 2) (𝓝[>] 0)
        (𝓝 0) :=
      hT.congr' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => (hnorm h hh).symm)
    have := hsq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  exact ⟨(phaseSemigroup S hS).mem_domain_of_hasGenAt hgen,
    (phaseSemigroup S hS).generator_eq_of_hasGenAt _ hgen⟩

/-! ### Decay modulo the zero-mode projection -/

end Phase

/-! ### The Boltzmann semigroup in the Gaussian phase space -/

/-! ### The Boltzmann semigroup -/

section Boltzmann

variable {K : CollisionKernel 3} (S : (Fin 3 → ℤ) → C0Semigroup ℂ (GaussianVelocitySpace 3))
  (hSgen : ∀ n, (S n).generator = modeOperator K n) (hS : ∀ n, (S n).IsBound 1 0)

/- The generator of `phaseSemigroup S hS` acts mode by mode as `(S n).generator`
(`torusModeCoeff_generator`, `mem_generator_domain_of_forall`); with `hSgen` this is
`(𝓛 f)^(n) = Lₙ f̂(n)`, i.e. `𝓛 = L(µ) - v · ∇ₓ` in the weak realization of the modes. -/

end Boltzmann

end KineticTheory.Boltzmann.AMSY
