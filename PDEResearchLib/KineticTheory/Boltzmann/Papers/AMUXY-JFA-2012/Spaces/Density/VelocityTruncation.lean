import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.ExpandingCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.ComponentNorm

/-! # Expanding velocity truncations for the pure dissipation domain

The dissipation `∫ |||f(x, ·)|||² dx` of [AMUXY12] controls, by Proposition 2.2, the weighted norm
`∫ ⟨v⟩^{γ+2s} f²`, but in the soft range not `‖f‖²_{L²}`. This file shows that the velocity
truncations `χ_n(v) f` lie in `L²` and approximate `f` in the dissipation, so that elements of the
pure dissipation domain can be approached by elements of the energy space.

## Main definitions

* `AMUXY.JFA.velocityCutoff n`: the expanding smooth cutoff `χ_n(0, v)` acting in velocity only.

## Main results

* `AMUXY.JFA.exists_phaseWeightedSq_le_sliceDissipation`: `∫ ⟨v⟩^{γ+2s} f² ≤ B ∫ |||f(x, ·)|||² dx`.
* `AMUXY.JFA.memLp_velocityCutoff`: `χ_n f ∈ L²` whenever a weighted `L²` norm of `f` is finite.
* `IsPowerLawNonCutoff.velocityCutoff_approximation_pureDissipation`: the truncations are in `L²`
  and converge to `f` in the dissipation.
* `AMUXY.JFA.sliceDissipation_root_eq`: `D(f)^{1/2}` is the `L²` norm of the collision vector.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal Topology NNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Idx" => PhaseMultiIndex 3 3

/-- Integrate the velocity weight controlled by Proposition 2.2:
`∫ ⟨v⟩^{γ+2s} f² ≤ B ∫ |||f(x, ·)|||² dx` for measurable `f`. -/
theorem AMUXY.JFA.exists_phaseWeightedSq_le_sliceDissipation {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f →
      (∫⁻ z : Phase, ENNReal.ofReal (bracket z.2 ^ (γ + 2 * s) * f z ^ 2)) ≤
        B * sliceDissipation K f := by
  obtain ⟨J, hJ, _, hkin, hmeasure⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨b, hb, hb'⟩ := hJ.grazing_asymptotic
  obtain ⟨_, _, a, ha, haπ, c, hc, hlo⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto J hJ.s_pos hb hJ.measurable_angular
      hJ.angular_mass_finite hb'
  obtain ⟨B, hB, h⟩ := exists_lintegral_weighted_sq_le_nonIsotropicEnergy hJ.measurable_angular
    (by decide) hJ.s_pos.le ha haπ hc hlo hkin
  refine ⟨B, hB, ?_⟩
  intro f hf
  have hm : Measurable (fun z : Phase => ENNReal.ofReal (bracket z.2 ^ (γ + 2 * s) * f z ^ 2)) :=
    (((continuous_bracket_rpow _).measurable.comp measurable_snd).mul
      (hf.pow_const 2)).ennreal_ofReal
  change (∫⁻ z, _ ∂(volume : Measure V).prod volume) ≤ _
  rw [lintegral_prod _ hm.aemeasurable, sliceDissipation,
    ← lintegral_const_mul _ (measurable_sliceEnergy K hf)]
  apply lintegral_mono
  intro x
  have hE : nonIsotropicEnergy K (fun v => f (x, v)) =
      nonIsotropicEnergy J (fun v => f (x, v)) := by
    simp only [nonIsotropicEnergy, hmeasure]
  dsimp only
  rw [hE]
  exact h _ (hf.comp (measurable_const.prodMk measurable_id))

/-- The expanding smooth compact cutoff acting only in velocity: `χ_n(0, v)`. -/
def AMUXY.JFA.velocityCutoff (n : ℕ) (z : Phase) : ℝ := phaseCutoffDerivatives n 0 (0, z.2)

/-- The cutoff is smooth in both phase variables. -/
theorem AMUXY.JFA.contDiff_velocityCutoff (n : ℕ) : ContDiff ℝ ∞ (velocityCutoff n) :=
  (contDiff_phaseCutoffDerivatives n 0).comp (contDiff_const.prodMk contDiff_snd)

/-- The velocity cutoff vanishes outside a compact set of velocities. -/
theorem AMUXY.JFA.velocityCutoff_eq_zero_of_notMem (n : ℕ) :
    ∃ S : Set V, IsCompact S ∧ ∀ z : Phase, z.2 ∉ S → velocityCutoff n z = 0 := by
  have hc := hasCompactSupport_phaseCutoffDerivatives n 0
  refine ⟨Prod.snd '' tsupport (phaseCutoffDerivatives n 0), hc.isCompact.image continuous_snd,
    fun z hz => Function.notMem_support.mp fun h => hz ?_⟩
  exact ⟨(0, z.2), subset_tsupport _ h, rfl⟩

/-- The velocity cutoff has uniform supremum and Lipschitz bounds. -/
theorem AMUXY.JFA.exists_velocityCutoff_bounds :
    ∃ A₀ L : ℝ≥0, (∀ n z, |velocityCutoff n z| ≤ A₀) ∧
      ∀ n x, LipschitzWith L (fun v : V => velocityCutoff n (x, v)) := by
  obtain ⟨C, L, hC, hL⟩ := exists_phaseCutoffCorrection_bounds (0 : Idx)
  have he (n : ℕ) (z : Phase) :
      velocityCutoff n z = phaseCutoffCorrection n 0 (0, z.2) + 1 := by
    simp [phaseCutoffCorrection, velocityCutoff]
  refine ⟨C + 1, L, ?_, ?_⟩
  · intro n z
    rw [he, NNReal.coe_add, NNReal.coe_one]
    exact (abs_add_le ..).trans (by rw [abs_one]; gcongr; exact hC n _)
  · intro n x
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [he, Real.dist_eq, add_sub_add_right_eq_sub]
    have h := (hL n).dist_le_mul ((0, v) : Phase) (0, w)
    simpa only [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using h

/-- A velocity cutoff takes weighted L² into ordinary L². -/
theorem AMUXY.JFA.memLp_velocityCutoff {f : Phase → ℝ} (hf : Measurable f)
    (b : ℝ) (hfin : (∫⁻ z : Phase, ENNReal.ofReal (bracket z.2 ^ b * f z ^ 2)) ≠ ⊤)
    (n : ℕ) : MemLp (velocityCutoff n * f) 2 volume := by
  obtain ⟨S, hS, hs⟩ := velocityCutoff_eq_zero_of_notMem n
  let r (v : V) := (velocityCutoff n (0, v)) ^ 2 * bracket v ^ (-b)
  have hr : Continuous r := (((contDiff_velocityCutoff n).continuous.comp
    (continuous_const.prodMk continuous_id)).pow 2).mul (continuous_bracket_rpow _)
  have hrc : HasCompactSupport r :=
    HasCompactSupport.of_support_subset_isCompact hS fun v hv =>
      by_contra fun h => hv (by simp [r, hs (0, v) h])
  obtain ⟨C, hC⟩ := hr.bounded_above_of_compact_support hrc
  refine ⟨((contDiff_velocityCutoff n).continuous.measurable.mul hf).aestronglyMeasurable,
    lt_top_iff_ne_top.mpr fun htop => ?_⟩
  have hm : Measurable (fun z : Phase => ENNReal.ofReal (bracket z.2 ^ b * f z ^ 2)) :=
    (((continuous_bracket_rpow _).measurable.comp measurable_snd).mul
      (hf.pow_const 2)).ennreal_ofReal
  have hle : eLpNorm (velocityCutoff n * f) 2 volume ^ 2 ≤
      ENNReal.ofReal C * ∫⁻ z : Phase, ENNReal.ofReal (bracket z.2 ^ b * f z ^ 2) := by
    rw [eLpNorm_two_sq, ← lintegral_const_mul _ hm]
    apply lintegral_mono
    intro z
    dsimp only
    rw [Pi.mul_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs, mul_pow,
      ← ENNReal.ofReal_mul (show 0 ≤ C from (norm_nonneg _).trans (hC z.2))]
    apply ENNReal.ofReal_le_ofReal
    have hbound : r z.2 ≤ C := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC z.2)
    have he : r z.2 * (bracket z.2 ^ b * f z ^ 2) = velocityCutoff n z ^ 2 * f z ^ 2 := by
      simp only [r]
      rw [← mul_assoc, mul_assoc (velocityCutoff n (0, z.2) ^ 2),
        ← Real.rpow_add (bracket_pos z.2), neg_add_cancel, Real.rpow_zero, mul_one]
      rfl
    rw [← he]
    exact mul_le_mul_of_nonneg_right hbound (mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _))
  rw [htop, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at hle
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (top_le_iff.mp hle)

/-- The cutoff converges pointwise to one. -/
theorem AMUXY.JFA.tendsto_velocityCutoff (n : Phase) :
    Tendsto (fun k => velocityCutoff k n) atTop (𝓝 1) := by
  have h := (tendsto_phaseCutoffCorrection (0 : Idx) (0, n.2)).add_const 1
  simpa [phaseCutoffCorrection, velocityCutoff] using h

/-- Velocity truncations approximate a field in pure dissipation, with each
truncated field also lying in the ordinary L² domain. -/
theorem NonCutoff.IsPowerLawNonCutoff.velocityCutoff_approximation_pureDissipation
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {f : Phase → ℝ} (hf : Measurable f)
    (hD : sliceDissipation K f ≠ ⊤) :
    let F (n : ℕ) := velocityCutoff n * f
    (∀ n, Measurable (F n) ∧ MemLp (F n) 2 volume ∧ sliceDissipation K (F n) ≠ ⊤) ∧
      Tendsto (fun n => sliceDissipation K (F n - f)) atTop (𝓝 0) := by
  intro F
  obtain ⟨A, L, hA, hL⟩ := exists_velocityCutoff_bounds
  obtain ⟨C, hC, hW⟩ := exists_phaseWeightedSq_le_sliceDissipation hK
  obtain ⟨B, hB, hMul⟩ := hK.exists_sliceDissipation_mul_le_weighted
  have hWf := ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hD) (hW hf)
  let Q := max ((L : ℝ) ^ 2) ((2 * (A : ℝ)) ^ 2)
  have hQ : 0 ≤ Q := le_max_of_le_left (sq_nonneg _)
  have hqm (n : ℕ) := (contDiff_velocityCutoff n).continuous.measurable
  have hqd (n : ℕ) :=
    sq_velocityDifference_le (hA n) (hL n)
  refine ⟨fun n => ⟨(hqm n).mul hf,
    memLp_velocityCutoff hf (γ + 2 * s) hWf n, ?_⟩, ?_⟩
  · refine ne_top_of_le_ne_top (by finiteness)
      (hMul (hqm n) hf (sq_nonneg (A : ℝ)) hQ (fun z => ?_) (hqd n))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA n z) 2
  · let q (n : ℕ) (z : Phase) := velocityCutoff n z - 1
    have he (n : ℕ) : F n - f = q n * f := funext fun z => by
      simp only [F, q, Pi.sub_apply, Pi.mul_apply, sub_mul, one_mul]
    simp_rw [he]
    refine tendsto_sliceDissipation_mul_of_tendsto_zero_weighted hK hf hWf hD
      (fun n => (hqm n).sub measurable_const) (sq_nonneg ((A : ℝ) + 1)) hQ ?_ ?_ ?_
    · intro n z
      have habs : |q n z| ≤ (A : ℝ) + 1 := by
        have h := abs_sub (velocityCutoff n z) (1 : ℝ)
        exact h.trans (by rw [abs_one]; exact add_le_add_left (hA n z) _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    · intro n x v w
      simp only [q, sub_sub_sub_cancel_right]
      exact hqd n x v w
    · intro z
      simpa only [sub_self] using (tendsto_velocityCutoff z).sub_const 1

/-- The square root of the phase dissipation equals the norm of its
collision vector in L². -/
theorem AMUXY.JFA.sliceDissipation_root_eq
    {K : CollisionKernel 3} {f : Phase → ℝ} (hf : Measurable f) :
    sliceDissipation K f ^ (1 / 2 : ℝ) =
      eLpNorm (phaseCollisionVector f) 2 (phaseCollisionMeasure K) := by
  rw [sliceDissipation_eq_eLpNorm_sq K hf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Subtraction commutes with the collision vector. -/
theorem AMUXY.JFA.phaseCollisionVector_sub (f g : Phase → ℝ) :
    phaseCollisionVector (f - g) = phaseCollisionVector f - phaseCollisionVector g := by
  funext y
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp [phaseCollisionVector] <;> ring

end KineticTheory.Boltzmann
