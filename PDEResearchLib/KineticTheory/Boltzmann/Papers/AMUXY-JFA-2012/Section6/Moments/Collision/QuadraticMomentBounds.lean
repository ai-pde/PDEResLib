import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Transport.SpatialMomentBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Spatial.SpatialTrilinearDerivative

/-!
# The mixed and microscopic terms in (6.6)

The bound (6.7) (p. 993), `|H(f, g)| ≲ ‖f‖_{L²_l} ‖g‖_{L²_m}` for any `l, m`, holds because the test
is a polynomial times `μ^{1/2}`. The terms `H(12)`, `H(21)`, `H(22)` of the proof of (6.6) are then
estimated by the spatial Leibniz rule with `l, m ∈ {0, s + γ/2}` and (4.5), putting the factor with
two spare derivatives in `L^∞_x`. This file proves these estimates on the phase collision graph.

## Main results

* `phaseQuadraticMoment`: the velocity collision moment of two phase fields.
* `IsPowerLawNonCutoff.exists_phaseQuadraticMoment_enorm_le`: (6.7) with both allocations.
* `IsPowerLawNonCutoff.exists_phaseQuadraticMoment_component_allocations_le`,
  `IsPowerLawNonCutoff.exists_phaseQuadraticMoment_component_le`: the spatial bounds.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "I" => PhaseDerivativeIndex
local notation "W" => SpatialDissipationSpace
local notation "D" => fun (K : CollisionKernel 3) (f : Phase → ℝ) => sliceDissipation K f ^ (1 /
  2 : ℝ)
local notation "J" => velocitySliceDissipation
local notation "L" => velocitySliceL2

/-- The velocity collision moment of two physical phase fields. -/
def AMUXY.JFA.phaseQuadraticMoment (K : CollisionKernel 3) (i : MacroMomentIdx)
    (f g : Phase → ℝ) (x : V) : ℝ :=
  collisionForm K (fun v => f (x, v)) (fun v => g (x, v)) (macroMomentSchwartz i)

/-- For almost every `x`, the `L²_v` norm and the non-isotropic norm of the slice `f(x, ·)` are the
slice profiles `L K f x` and `J K f x`. -/
private theorem AMUXY.JFA.velocitySlice_norm_eq {K : CollisionKernel 3} {f : Phase → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) (hfD : sliceDissipation K f ≠ ⊤) :
    ∀ᵐ x ∂(volume : Measure V),
      eLpNorm (fun v => f (x, v)) 2 volume = L K f x ∧
        (nonIsotropicEnergy K (fun v => f (x, v))) ^ (1 / 2 : ℝ) = J K f x := by
  filter_upwards [ae_velocitySliceL2_sq hf hf₂ hfD, ae_velocitySliceDissipation_sq hf hf₂ hfD]
    with x hL hD
  constructor
  · rw [← eLpNorm_two_sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast] at hL
    have hRoot := congrArg (fun r : ℝ≥0∞ => r ^ (1 / 2 : ℝ)) hL
    simpa only [← ENNReal.rpow_mul, show (↑(2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      ENNReal.rpow_one] using hRoot.symm
  · rw [← hD, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num

/-- On the phase collision graph, (6.7) gives both allocations of the
ordinary velocity norm and the collision norm in a quadratic moment. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseQuadraticMoment_enorm_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g : Phase → ℝ},
      Measurable f → Measurable g → MemLp f 2 volume → MemLp g 2 volume →
      sliceDissipation K f ≠ ⊤ → sliceDissipation K g ≠ ⊤ → ∀ i : MacroMomentIdx,
      ∀ᵐ x ∂(volume : Measure V),
        ‖phaseQuadraticMoment K i f g x‖ₑ ≤ C * (L K f x * J K g x) ∧
        ‖phaseQuadraticMoment K i f g x‖ₑ ≤ C * (J K f x * L K g x) := by
  let r := s + γ / 2
  have hr : r ≤ 0 := by dsimp [r]; linarith [show γ + 2 * s ≤ 0 from hsoft]
  obtain ⟨C₁, hC₁, h₁⟩ := hK.exists_collisionForm_macroMoment_le_on_graph hsoft hγ
    (a := 0) (b := r) le_rfl hr
  obtain ⟨C₂, hC₂, h₂⟩ := hK.exists_collisionForm_macroMoment_le_on_graph hsoft hγ
    (a := r) (b := 0) hr le_rfl
  obtain ⟨A, hA, hWeight⟩ := hK.exists_weightedL2_le_collisionRoot
  refine ⟨(C₁ + C₂) * A, ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩) hA,
    fun {f g} hf hg hf₂ hg₂ hfD hgD i => ?_⟩
  filter_upwards [ae_finite_velocity_section hf hf₂ hfD, ae_finite_velocity_section hg hg₂ hgD,
    velocitySlice_norm_eq hf hf₂ hfD, velocitySlice_norm_eq hg hg₂ hgD] with x hF hG hLf hLg
  let F (v : V) := f (x, v)
  let G (v : V) := g (x, v)
  have hF₀ : Measurable F := hf.comp (by fun_prop)
  have hG₀ : Measurable G := hg.comp (by fun_prop)
  have q₁ := h₁ i hF₀ hG₀ hF.1 hG.1 hF.2.1 hG.2.1
  have q₂ := h₂ i hF₀ hG₀ hF.1 hG.1 hF.2.1 hG.2.1
  have e : (γ + 2 * s) / 2 = r := by dsimp [r]; ring
  have hWF := hWeight hF₀
  have hWG := hWeight hG₀
  rw [e, hLf.2] at hWF
  rw [e, hLg.2] at hWG
  simp only [Real.rpow_zero, one_mul] at q₁ q₂
  have hLF : eLpNorm F 2 volume = L K f x := hLf.1
  have hLG : eLpNorm G 2 volume = L K g x := hLg.1
  rw [hLF] at q₁
  rw [hLG] at q₂
  constructor
  · have hC : C₁ ≤ C₁ + C₂ := le_self_add
    exact q₁.trans ((mul_le_mul' (mul_le_mul' hC le_rfl) hWG).trans_eq (by ac_rfl))
  · have hC : C₂ ≤ C₁ + C₂ := le_add_self
    exact q₂.trans ((mul_le_mul' (mul_le_mul' hC hWF) le_rfl).trans_eq (by ac_rfl))

/-- Both allocations of the collision norm persist after taking the
spatial L² norm. The factor with two spare spatial derivatives goes in
L∞, independently of which factor carries the collision norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseQuadraticMoment_component_allocations_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {N : ℕ}, 3 ≤ N → ∀ f g : W K N,
      ∀ a b : I (derivativeOrders N 0), (∑ j, (a.val + b.val) j) ≤ N → ∀ i : MacroMomentIdx,
      let Q := eLpNorm (phaseQuadraticMoment K i (spatialComponents f.toEnergy a.val)
        (spatialComponents g.toEnergy b.val)) 2 volume
      Q ≤ C * (‖f.toEnergy‖ₑ * phaseDissipation K g.toEnergy ^ (1 / 2 : ℝ)) ∧
      Q ≤ C * (phaseDissipation K f.toEnergy ^ (1 / 2 : ℝ) * ‖g.toEnergy‖ₑ) := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_phaseQuadraticMoment_enorm_le hsoft hγ
  obtain ⟨B, hB, hEmb⟩ := hK.exists_velocitySlice_spatialComponents_le hsoft
  refine ⟨C * B, ENNReal.mul_ne_top hC hB, fun {N} hN f g a b hab i => ?_⟩
  let F := spatialComponents f.toEnergy a.val
  let G := spatialComponents g.toEnergy b.val
  have hF : Measurable F := measurable_spatialComponents _ _
  have hG : Measurable G := measurable_spatialComponents _ _
  have hF₂ : MemLp F 2 volume := memLp_spatialComponents _ a
  have hG₂ : MemLp G 2 volume := memLp_spatialComponents _ b
  have hFLe := sliceDissipation_spatialComponents_le f a
  have hGLe := sliceDissipation_spatialComponents_le g b
  have hFTop := ne_top_of_le_ne_top f.finite_dissipation hFLe
  have hGTop := ne_top_of_le_ne_top g.finite_dissipation hGLe
  have hP := hBound hF hG hF₂ hG₂ hFTop hGTop i
  have hlow : (∑ j, a.val j) + 2 ≤ N ∨ (∑ j, b.val j) + 2 ≤ N := by
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hab
    omega
  let q := phaseQuadraticMoment K i F G
  have hJ {h : Phase → ℝ} (hm : Measurable h) (h₂ : MemLp h 2 volume)
      (hD : sliceDissipation K h ≠ ⊤) (M : ℝ≥0∞) (hM : M ≠ ⊤)
      (hM' : ∀ᵐ x ∂(volume : Measure V), ‖q x‖ₑ ≤ M * J K h x) :
      eLpNorm q 2 volume ≤ M * D K h := by
    have hh := eLpNorm_le_of_enorm_le hM hM'
    have he := lintegral_velocitySliceDissipation_sq hm h₂ hD
    simp only [ENNReal.rpow_two] at he
    rw [he] at hh
    exact hh
  have hL (u : W K N) (d : I (derivativeOrders N 0)) (M : ℝ≥0∞) (hM : M ≠ ⊤)
      (hM' : ∀ᵐ x ∂(volume : Measure V),
        ‖q x‖ₑ ≤ M * L K (spatialComponents u.toEnergy d.val) x) :
      eLpNorm q 2 volume ≤ M * ‖u.toEnergy‖ₑ := by
    let h := spatialComponents u.toEnergy d.val
    have hD := ne_top_of_le_ne_top u.finite_dissipation (sliceDissipation_spatialComponents_le u d)
    have hh := eLpNorm_le_of_enorm_le hM hM'
    have he := lintegral_velocitySliceL2_sq (measurable_spatialComponents _ _)
      (memLp_spatialComponents _ d) hD
    simp only [ENNReal.rpow_two] at he
    rw [he, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hh
    norm_num at hh
    refine hh.trans (mul_le_mul_right ?_ _)
    change eLpNorm h 2 volume ≤ _
    rw [show h = (u.toEnergy.components d : Phase → ℝ) from spatialComponents_apply _ _,
      ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.toEnergy.components d)
  have hD₁ := ENNReal.rpow_le_rpow hFLe (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  have hD₂ := ENNReal.rpow_le_rpow hGLe (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  rcases hlow with ha | hb
  · constructor
    · refine (hJ hG hG₂ hGTop (C * (B * ‖f.toEnergy‖ₑ)) (by finiteness) ?_).trans ?_
      · filter_upwards [hP, hEmb f a ha] with x hx hfx
        exact hx.1.trans ((mul_le_mul' le_rfl (mul_le_mul' hfx.1 le_rfl)).trans_eq (by ac_rfl))
      · calc
          _ ≤ (C * (B * ‖f.toEnergy‖ₑ)) * phaseDissipation K g.toEnergy ^ (1 / 2 : ℝ) := by
            exact mul_le_mul' le_rfl hD₂
          _ = _ := by ac_rfl
    · refine (hL g b (C * (B * phaseDissipation K f.toEnergy ^ (1 / 2 : ℝ))) (by
        exact ENNReal.mul_ne_top hC (ENNReal.mul_ne_top hB (by
          finiteness [f.finite_dissipation]))) ?_).trans_eq (by ac_rfl)
      filter_upwards [hP, hEmb f a ha] with x hx hfx
      exact hx.2.trans ((mul_le_mul' le_rfl (mul_le_mul' hfx.2 le_rfl)).trans_eq (by ac_rfl))
  · constructor
    · refine (hL f a (C * (B * phaseDissipation K g.toEnergy ^ (1 / 2 : ℝ))) (by
        exact ENNReal.mul_ne_top hC (ENNReal.mul_ne_top hB (by
          finiteness [g.finite_dissipation]))) ?_).trans_eq (by ac_rfl)
      filter_upwards [hP, hEmb g b hb] with x hx hgx
      exact hx.1.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hgx.2)).trans_eq (by ac_rfl))
    · refine (hJ hF hF₂ hFTop (C * (B * ‖g.toEnergy‖ₑ)) (by finiteness) ?_).trans ?_
      · filter_upwards [hP, hEmb g b hb] with x hx hgx
        exact hx.2.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hgx.1)).trans_eq (by ac_rfl))
      · calc
          _ ≤ (C * (B * ‖g.toEnergy‖ₑ)) * phaseDissipation K f.toEnergy ^ (1 / 2 : ℝ) :=
            mul_le_mul' le_rfl hD₁
          _ = _ := by ac_rfl

/-- Each differentiated mixed or microscopic contribution in (6.6) is
bounded by the product of the spatial energy and collision norms. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseQuadraticMoment_component_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {N : ℕ}, 3 ≤ N → ∀ f g : W K N,
      ∀ a b : I (derivativeOrders N 0), (∑ j, (a.val + b.val) j) ≤ N → ∀ i : MacroMomentIdx,
      eLpNorm (phaseQuadraticMoment K i (spatialComponents f.toEnergy a.val)
        (spatialComponents g.toEnergy b.val)) 2 volume ≤
      C * (‖f.toEnergy‖ₑ * phaseDissipation K g.toEnergy ^ (1 / 2 : ℝ) +
        phaseDissipation K f.toEnergy ^ (1 / 2 : ℝ) * ‖g.toEnergy‖ₑ) := by
  obtain ⟨C, hC, hBound⟩ := hK.exists_phaseQuadraticMoment_component_allocations_le hsoft hγ
  exact ⟨C, hC, fun hN f g a b hab i => (hBound hN f g a b hab i).1.trans
    (mul_le_mul' le_rfl le_self_add)⟩

end KineticTheory.Boltzmann
