import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.OrderEquivalence
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Embeddings.Interpolation

/-! # Interpolation of the velocity weight in AMSY Proposition 3.4 -/

open MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ

/-- If `0 < θ` and `θ < 1`, then the $L^2$ seminorm of `fun v => bracket v ^ (θ * a + (1 - θ) * b)
• g v` for `volume` is bounded above by `eLpNorm (fun v => bracket v ^ a • g v) 2 volume ^ θ *
eLpNorm (fun v => bracket v ^ b • g v) 2 volume ^ (1 - θ)`. -/
private theorem eLpNorm_bracketWeight_interpolate (g : S) (a b : ℝ) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    eLpNorm (fun v => bracket v ^ (θ * a + (1 - θ) * b) • g v) 2 volume ≤
      eLpNorm (fun v => bracket v ^ a • g v) 2 volume ^ θ *
        eLpNorm (fun v => bracket v ^ b • g v) 2 volume ^ (1 - θ) := by
  apply (ENNReal.pow_le_pow_left_iff two_ne_zero).mp
  rw [mul_pow]
  have hs (z : ℝ≥0∞) (r : ℝ) : (z ^ r) ^ (2 : ℕ) = (z ^ (2 : ℕ)) ^ r := by
    simp only [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_comm]
  rw [hs, hs, eLpNorm_bracket_smul_sq, eLpNorm_bracket_smul_sq, eLpNorm_bracket_smul_sq]
  simp_rw [bracket_rpow_eq, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp_rw [ofReal_rpow_mul_sq_interpolate a b hθ₀.le hθ₁.le]
  have hm (t : ℝ) : Measurable (fun v : V =>
      ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ t) * ‖g v‖ₑ ^ 2) := by fun_prop
  exact Inequalities.lintegral_rpow_mul_rpow_le (hm a).aemeasurable (hm b).aemeasurable hθ₀ hθ₁

/-- At a fixed Sobolev order, the intermediate velocity weight is bounded by
the geometric mean of the two endpoint norms. This is the velocity
interpolation used in the spatial commutator estimate (3.28). -/
theorem exists_enorm_ofSchwartz_weight_interpolate (s a b : ℝ) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : S,
      ‖(WeightedBesselPotentialSpace.ofSchwartz g : H s (θ * a + (1 - θ) * b) 2)‖ₑ ≤
        C * ‖(WeightedBesselPotentialSpace.ofSchwartz g : H s a 2)‖ₑ ^ θ *
          ‖(WeightedBesselPotentialSpace.ofSchwartz g : H s b 2)‖ₑ ^ (1 - θ) := by
  obtain ⟨A, hA, h₁⟩ := exists_eLpNorm_bracket_smul_fourier_smulLeftCLM_le (E := V) (F := ℂ)
    s (θ * a + (1 - θ) * b)
  obtain ⟨B, hB, h₂⟩ := exists_eLpNorm_bracket_smul_fourierMultiplierCLM_le (E := V) (F := ℂ) s a
  obtain ⟨D, hD, h₃⟩ := exists_eLpNorm_bracket_smul_fourierMultiplierCLM_le (E := V) (F := ℂ) s b
  let C := A * B ^ θ * D ^ (1 - θ)
  refine ⟨C, by unfold C; finiteness, fun g => ?_⟩
  let u := SchwartzMap.fourierMultiplierCLM ℂ (bracketWeight s) g
  let x := ‖(WeightedBesselPotentialSpace.ofSchwartz g : H s a 2)‖ₑ
  let y := ‖(WeightedBesselPotentialSpace.ofSchwartz g : H s b 2)‖ₑ
  have hB' : eLpNorm (fun v => bracket v ^ a • u v) 2 volume ≤ B * x := by
    simpa only [x, enorm_ofSchwartz] using h₂ g
  have hD' : eLpNorm (fun v => bracket v ^ b • u v) 2 volume ≤ D * y := by
    simpa only [y, enorm_ofSchwartz] using h₃ g
  calc
    _ ≤ A * eLpNorm (fun v => bracket v ^ (θ * a + (1 - θ) * b) • u v) 2 volume := by
      simpa only [enorm_ofSchwartz] using h₁ g
    _ ≤ A * ((B * x) ^ θ * (D * y) ^ (1 - θ)) :=
      mul_le_mul_right ((eLpNorm_bracketWeight_interpolate u a b hθ₀ hθ₁).trans
        (mul_le_mul' (ENNReal.rpow_le_rpow hB' hθ₀.le)
          (ENNReal.rpow_le_rpow hD' (sub_nonneg.mpr hθ₁.le)))) A
    _ = C * x ^ θ * y ^ (1 - θ) := by
      rw [ENNReal.mul_rpow_of_nonneg B x hθ₀.le,
        ENNReal.mul_rpow_of_nonneg D y (sub_nonneg.mpr hθ₁.le)]
      unfold C
      ac_rfl


/-- Assume `b = c`, `b ≤ a`, and `c ≤ a`. Then the extended norm of
`WeightedBesselPotentialSpace.inclusionWeight ℂ hb u` equals the extended norm of
`WeightedBesselPotentialSpace.inclusionWeight ℂ hc u`. -/
private theorem enorm_inclusionWeight_congr {s a b c : ℝ} (h : b = c)
    (hb : b ≤ a) (hc : c ≤ a) (u : H s a 2) :
    ‖WeightedBesselPotentialSpace.inclusionWeight ℂ hb u‖ₑ =
      ‖WeightedBesselPotentialSpace.inclusionWeight ℂ hc u‖ₑ := by
  subst c
  rfl

/-- The fixed-order weight interpolation estimate on the completed velocity
spaces. Each endpoint inclusion represents the same velocity distribution. -/
theorem exists_enorm_inclusionWeight_interpolate (s a b : ℝ) (hab : b ≤ a) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    let c := θ * a + (1 - θ) * b
    let hc : c ≤ a := by dsimp [c]; nlinarith
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ u : H s a 2,
      ‖WeightedBesselPotentialSpace.inclusionWeight ℂ hc u‖ₑ ≤
        D * ‖u‖ₑ ^ θ * ‖WeightedBesselPotentialSpace.inclusionWeight ℂ hab u‖ₑ ^ (1 - θ) := by
  intro c hc
  rcases hθ₀.eq_or_lt with hzero | hθ₀
  · have hb : b = c := by
      dsimp [c]
      rw [← hzero, zero_mul, sub_zero, one_mul, zero_add]
    refine ⟨1, by simp, fun u => ?_⟩
    rw [enorm_inclusionWeight_congr hb.symm hc hab, ← hzero, ENNReal.rpow_zero, sub_zero,
      ENNReal.rpow_one, one_mul, one_mul]
  obtain ⟨D, hD, hI⟩ := exists_enorm_ofSchwartz_weight_interpolate s a b hθ₀ hθ₁
  refine ⟨D, hD, fun u => ?_⟩
  let j : S → H s a 2 := WeightedBesselPotentialSpace.ofSchwartz
  let A : H s a 2 →L[ℂ] H s c 2 := WeightedBesselPotentialSpace.inclusionWeight ℂ hc
  let B : H s a 2 →L[ℂ] H s b 2 := WeightedBesselPotentialSpace.inclusionWeight ℂ hab
  have toRealBound {x y z : ℝ≥0∞} (hy : y ≠ ⊤) (hz : z ≠ ⊤)
      (h : x ≤ D * y ^ θ * z ^ (1 - θ)) :
      x.toReal ≤ D.toReal * y.toReal ^ θ * z.toReal ^ (1 - θ) := by
    have ht : D * y ^ θ * z ^ (1 - θ) ≠ ⊤ := by finiteness
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow] using ENNReal.toReal_mono ht h
  have bound : ‖A u‖ ≤ D.toReal * ‖u‖ ^ θ * ‖B u‖ ^ (1 - θ) := by
    have hA : Continuous (fun u : H s a 2 => ‖A u‖) := A.continuous.norm
    have hB : Continuous (fun u : H s a 2 => ‖B u‖) := B.continuous.norm
    have hcont : Continuous (fun u : H s a 2 =>
        D.toReal * ‖u‖ ^ θ * ‖B u‖ ^ (1 - θ)) := by
      exact (continuous_const.mul
        (continuous_norm.rpow_const fun _ => Or.inr hθ₀.le)).mul
        (hB.rpow_const fun _ => Or.inr (sub_nonneg.mpr hθ₁.le))
    refine (WeightedBesselPotentialSpace.denseRange_ofSchwartz
      (E := V) (F := ℂ) (m := s) (ℓ := a) (p := 2) ENNReal.ofNat_ne_top).induction_on u
        (isClosed_le hA hcont) fun φ => ?_
    have ha : A (j φ) = WeightedBesselPotentialSpace.ofSchwartz φ := by
      apply WeightedBesselPotentialSpace.toDistribution_injective
      simp only [A, j, WeightedBesselPotentialSpace.toDistribution_inclusionWeight,
        WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
    have hb : B (j φ) = WeightedBesselPotentialSpace.ofSchwartz φ := by
      apply WeightedBesselPotentialSpace.toDistribution_injective
      simp only [B, j, WeightedBesselPotentialSpace.toDistribution_inclusionWeight,
        WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
    change ‖A (j φ)‖ ≤ D.toReal * ‖j φ‖ ^ θ * ‖B (j φ)‖ ^ (1 - θ)
    rw [ha, hb]
    simpa only [toReal_enorm] using toRealBound (by simp) (by simp) (hI φ)
  have ht : D * ‖u‖ₑ ^ θ * ‖B u‖ₑ ^ (1 - θ) ≠ ⊤ := by finiteness
  change ‖A u‖ₑ ≤ _
  apply (ENNReal.toReal_le_toReal (by simp) ht).mp
  simpa only [toReal_enorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using bound

end KineticTheory.Boltzmann.AMSY
