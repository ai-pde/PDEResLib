import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.PolynomialMomentBound
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# The polynomial test estimate on the velocity dissipation domain

This file extends (6.7) from Schwartz inputs to square integrable inputs of finite collision energy,
in the soft global range, by Schwartz approximation and continuity of the global collision form. The
weights used in (6.6), `0` and `s + γ/2`, are nonpositive, so the weighted norms are continuous
along `L²` approximations.

## Main results

* `IsPowerLawNonCutoff.exists_collisionForm_macroMoment_le_on_graph`: (6.7) on the graph.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "J" => fun a (f : V → ℝ) v => bracket v ^ a * f v

/-- For `a ≤ 0`, `‖⟨v⟩^a f‖_{L²} ≤ ‖f‖_{L²}`. -/
private theorem AMUXY.JFA.weighted_velocity_norm_le {a : ℝ} (ha : a ≤ 0) (f : V → ℝ) :
    eLpNorm (J a f) 2 volume ≤ eLpNorm f 2 volume := by
  apply eLpNorm_mono_ae
  exact ae_of_all _ fun v => by
    change ‖bracket v ^ a * f v‖ ≤ ‖f v‖
    rw [norm_mul, Real.norm_of_nonneg (bracket_rpow_pos _ _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      (one_le_bracket v) ha)

/-- For `a ≤ 0`, the weighted norms converge along an `L²` approximation. -/
private theorem AMUXY.JFA.weighted_velocity_norm_tendsto {a : ℝ} (ha : a ≤ 0)
    {f : V → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 volume) {F : ℕ → 𝓢(V, ℝ)}
    (h : Tendsto (fun n => eLpNorm ((F n : V → ℝ) - f) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (J a (F n)) 2 volume) atTop (𝓝 (eLpNorm (J a f) 2 volume)) := by
  have hm {q : V → ℝ} (hq : Measurable q) : Measurable (J a q) :=
    (continuous_bracket_rpow a).measurable.mul hq
  have h₂ : MemLp (J a f) 2 volume :=
    ⟨(hm hf).aestronglyMeasurable, (weighted_velocity_norm_le ha f).trans_lt hf₂.2⟩
  refine tendsto_eLpNorm_of_tendsto_eLpNorm_sub
    (fun n => (hm (F n).continuous.measurable).aestronglyMeasurable) h₂ ?_
  have he (n : ℕ) : J a (F n) - J a f = J a ((F n : V → ℝ) - f) := by
    funext v
    simp only [Pi.sub_apply, mul_sub]
  simp_rw [he]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun _ => weighted_velocity_norm_le ha _)

/-- The velocity moment bound (6.7) extends to ordinary square-integrable
inputs of finite collision energy in the soft global range. The weights
used in (6.6), namely zero and s + γ / 2, are both allowed. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_collisionForm_macroMoment_le_on_graph
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hsoft : SoftPotential s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (i : MacroMomentIdx) {f g : V → ℝ},
      Measurable f → Measurable g → MemLp f 2 volume → MemLp g 2 volume →
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ →
      ‖collisionForm K f g (macroMomentSchwartz i)‖ₑ ≤
        C * eLpNorm (J a f) 2 volume * eLpNorm (J b g) 2 volume := by
  obtain ⟨C, hC, h⟩ := hK.exists_collisionForm_macroMoment_le a b
  obtain ⟨_, _, hForm⟩ := hK.exists_collisionForm_le hγ
  refine ⟨C, hC, fun i {f g} hf hg hf₂ hg₂ hfD hgD => ?_⟩
  let H := macroMomentSchwartz i
  have hH := hK.const_energy_approximation H
  have hweight : s + γ / 2 ≤ 0 := by dsimp [SoftPotential] at hsoft; linarith
  have hfin : eLpNorm f 2 volume * eLpNorm (J (s + γ / 2) g) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top hf₂.eLpNorm_ne_top
      (ne_top_of_le_ne_top hg₂.eLpNorm_ne_top (weighted_velocity_norm_le hweight g))
  obtain ⟨F, hF⟩ := hK.exists_energy_approximation hf hfD
  obtain ⟨G, hG⟩ := hK.exists_energy_approximation hg hgD
  have hP := (hForm hf hg H.continuous.measurable hfD hgD (hH.finite_energy 0)
    (ne_top_of_le_ne_top hfin (min_le_left _ _))).1.tendsto_approximation hF hG hH
  have hP' := hP.congr fun n =>
    (hK.collisionForm_eq_smoothCollisionPairing (F n) (G n) H
      (hK.tendsto_symmetricPairing_schwartz (F n) (G n) H)).symm
  have hFt := weighted_velocity_norm_tendsto ha hf hf₂ (hF.lp_tendsto hf₂)
  have hGt := weighted_velocity_norm_tendsto hb hg hg₂ (hG.lp_tendsto hg₂)
  have hCt := ENNReal.Tendsto.const_mul hFt (a := C) (Or.inr hC)
  have hNt := ENNReal.Tendsto.mul hCt
    (Or.inr (ne_top_of_le_ne_top hg₂.eLpNorm_ne_top (weighted_velocity_norm_le hb g)))
    hGt
    (Or.inr (ENNReal.mul_ne_top hC
      (ne_top_of_le_ne_top hf₂.eLpNorm_ne_top (weighted_velocity_norm_le ha f))))
  exact le_of_tendsto_of_tendsto' hP'.enorm hNt fun n => h i (F n) (G n)

end KineticTheory.Boltzmann
