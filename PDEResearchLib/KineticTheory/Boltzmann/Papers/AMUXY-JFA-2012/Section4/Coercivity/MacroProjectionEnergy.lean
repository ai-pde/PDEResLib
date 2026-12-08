import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.IntegratedCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.SobolevUpper
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.VelocitySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.Toolkit.Calculus.Series.ENNRealSquareSums
import PDEResearchLib.Toolkit.MeasureTheory.Lp.LpTensorProduct

import PDEResearchLib.Toolkit.Calculus.Series.ENNRealSquareSums
import PDEResearchLib.Toolkit.MeasureTheory.Lp.LpTensorProduct

/-!
# Gaussian moments in the collision energy

This file proves the integrated coercivity (4.2) of Lemma 4.1 (p. 974):
`(η₀/2) ‖g‖²_{X⁰} − C ‖P g‖²_{L²(ℝ⁶)} ≤ (L g, g)_{L²(ℝ⁶)}`.

The paper's argument is `(L g, g) ≥ η₀ ‖(I − P) g‖²_{X⁰} ≥ (η₀/2) ‖g‖²_{X⁰} − C ‖P g‖²_{X⁰}`,
followed by `‖P g‖_{X⁰} ≲ ‖P g‖_{L²}`. The last step is the content of this file: the projection
`P g = (a + b·v + c|v|²) μ^{1/2}` is a finite sum of Schwartz velocity profiles with coefficients
that are Gaussian moments of `g`, so its non-isotropic norm is bounded by the ordinary `L²` norm.

## Main results

* `IsPowerLawNonCutoff.exists_velocityMomentEnergy_le`: finite sums of Schwartz moments and Schwartz
  profiles map `L²_v` into the collision domain.
* `IsPowerLawNonCutoff.exists_sliceDissipation_phaseMacroProjection_le`: the bound
  `‖P g‖_{X⁰} ≲ ‖g‖_{L²}`.
* `memLp_macroMoment`, `memLp_phaseMacroProjection`, `phaseMacroProjection_idempotent`: basic
  properties of the phase-space projection.
* `IsPowerLawNonCutoff.exists_phaseLinearizedCoercivity`: Lemma 4.1, equation (4.2).
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "I" => HydroIdx 3

/-- A velocity moment against a square-integrable test is bounded by Cauchy–Schwarz. -/
private theorem AMUXY.JFA.enorm_moment_le {f φ : V → ℝ} (hf : Measurable f) (hφ : Measurable φ) :
    ‖∫ v, f v * φ v‖ₑ ≤ eLpNorm f 2 volume * eLpNorm φ 2 volume := by
  have h := eLpNorm_smul_le_mul_eLpNorm (μ := (volume : Measure V)) (p := 2) (q := 2)
    (r := 1) (f := φ) (φ := f) hφ.aestronglyMeasurable hf.aestronglyMeasurable
  exact (enorm_integral_le_lintegral_enorm (fun v => f v * φ v)).trans
    (eLpNorm_one_eq_lintegral_enorm.symm.trans_le h)

/-- The collision vector commutes with the finite synthesis of velocity profiles. -/
private theorem AMUXY.JFA.velocityCollisionVector_sum_smul (a : I → ℝ) (ψ : I → S) (z : Z) :
    velocityCollisionVector (fun v => ∑ i, a i * ψ i v) z =
      ∑ i, a i • velocityCollisionVector (ψ i) z := by
  apply WithLp.ofLp_injective
  rw [WithLp.ofLp_sum]
  apply Prod.ext
  · simp only [Prod.fst_sum, WithLp.ofLp_smul, Prod.smul_fst, velocityCollisionVector,
      phaseCollisionVector, Function.comp_apply, ← Finset.sum_sub_distrib,
      Finset.mul_sum, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Prod.snd_sum, WithLp.ofLp_smul, Prod.smul_snd, velocityCollisionVector,
      phaseCollisionVector, Function.comp_apply, Finset.sum_mul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- A finite sum of Schwartz test moments and Schwartz output profiles maps
ordinary velocity (L^2) into the collision domain. This includes derivatives
of the macroscopic projection and the moments obtained by integration by parts. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_velocityMomentEnergy_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (φ ψ : I → S) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : V → ℝ}, Measurable f →
      nonIsotropicEnergy K (fun v => ∑ i, (∫ w, f w * φ i w) * ψ i v) ≤
        C * eLpNorm f 2 volume ^ 2 := by
  let B (i : I) := eLpNorm (velocityCollisionVector (ψ i)) 2 K.collisionMeasure
  let C := ∑ i, eLpNorm (φ i : V → ℝ) 2 volume * B i
  obtain ⟨D, hD, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hB (i : I) : B i ≠ ⊤ := by
    have he : nonIsotropicEnergy K (ψ i) ≠ ⊤ :=
      ne_top_of_le_ne_top (by finiteness) (hSch (ψ i))
    rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K
      (ψ i).continuous.measurable] at he
    intro ht
    exact he (show B i ^ 2 = ⊤ by rw [ht]; simp)
  have hC : C ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ =>
      ENNReal.mul_ne_top ((φ i).memLp 2 volume).eLpNorm_ne_top (hB i)
  refine ⟨C ^ 2, ENNReal.pow_ne_top hC, fun {f} hf => ?_⟩
  let a (i : I) := ∫ v, f v * φ i v
  let u (v : V) := ∑ i, a i * ψ i v
  have hm : Measurable u :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (ψ i).continuous.measurable
  rw [nonIsotropicEnergy_eq_eLpNorm_velocityCollisionVector_sq K hm, ← mul_pow]
  refine pow_le_pow_left' ?_ 2
  have he : velocityCollisionVector u = ∑ i, a i • velocityCollisionVector (ψ i) := by
    funext z
    simpa only [Finset.sum_apply, Pi.smul_apply, u] using velocityCollisionVector_sum_smul a ψ z
  rw [he]
  calc
    _ ≤ ∑ i, ‖a i‖ₑ * B i := by
      simp only [B, ← eLpNorm_const_smul]
      refine eLpNorm_sum_le (fun i _ => ?_) (by norm_num)
      have hm' : Measurable (a i • velocityCollisionVector (ψ i)) :=
        (measurable_velocityCollisionVector (ψ i).continuous.measurable).const_smul (a i)
      exact hm'.aestronglyMeasurable
    _ ≤ C * eLpNorm f 2 volume := by
      rw [mul_comm C, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_left (enorm_moment_le hf (φ i).continuous.measurable) _

/-- The Gaussian macroscopic projection is bounded in the integrated collision
energy by the ordinary square-integrable phase field. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_sliceDissipation_phaseMacroProjection_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f →
      sliceDissipation K (phaseMacroProjection f) ≤ C * eLpNorm f 2 volume ^ 2 := by
  obtain ⟨C, hC, h⟩ :=
    hK.exists_velocityMomentEnergy_le (macroBasisSchwartz (d := 3)) macroBasisSchwartz
  refine ⟨C, hC, fun {f} hf => ?_⟩
  have hm : Measurable (fun z : Phase => ‖f z‖ₑ ^ (2 : ℕ)) := hf.enorm.pow_const _
  rw [sliceDissipation, eLpNorm_two_sq]
  change _ ≤ C * ∫⁻ z : Phase, ‖f z‖ₑ ^ (2 : ℕ) ∂(volume.prod volume)
  rw [lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul _ hm.lintegral_prod_right']
  refine lintegral_mono fun x => ?_
  rw [← eLpNorm_two_sq]
  have hx : Measurable (fun v : V => f (x, v)) := hf.comp (by fun_prop)
  change nonIsotropicEnergy K (fun v => phaseMacroProjection f (x, v)) ≤
    C * eLpNorm (fun v => f (x, v)) 2 volume ^ 2
  simpa only [phaseMacroProjection, macroProj, macroBasisSchwartz_apply] using h hx

/-- The coefficients of the macroscopic projection lie in ordinary spatial (L^2). -/
private theorem AMUXY.JFA.memLp_macroMoment {f : Phase → ℝ} (hf : Measurable f)
    (hf₂ : MemLp f 2 volume) (i : I) :
    MemLp (fun x : V => ∫ v, f (x, v) * macroBasis 0 1 i v) 2 volume := by
  let φ := macroBasis 0 1 i
  let a (x : V) := ∫ v, f (x, v) * φ v
  have hφ := (continuous_macroBasis (u := (0 : V)) (θ := 1) i).measurable
  have hm : Measurable (fun z : Phase => f z * φ z.2) :=
    hf.mul (hφ.comp measurable_snd)
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable, ?_⟩
  have hmf : Measurable (fun z : Phase => ‖f z‖ₑ ^ (2 : ℕ)) := hf.enorm.pow_const _
  have hle : eLpNorm a 2 volume ^ 2 ≤
      eLpNorm φ 2 volume ^ 2 * eLpNorm f 2 volume ^ 2 := by
    rw [eLpNorm_two_sq (g := a), eLpNorm_two_sq (g := f)]
    change _ ≤ _ * ∫⁻ z : Phase, ‖f z‖ₑ ^ (2 : ℕ) ∂(volume.prod volume)
    rw [lintegral_prod _ hmf.aemeasurable, ← lintegral_const_mul _ hmf.lintegral_prod_right']
    refine lintegral_mono fun x => ?_
    rw [← eLpNorm_two_sq]
    rw [← mul_pow, mul_comm]
    have hx : Measurable (fun v : V => f (x, v)) := hf.comp (by fun_prop)
    exact pow_le_pow_left' (enorm_moment_le hx hφ) 2
  apply lt_top_iff_ne_top.mpr
  intro ht
  have hb := (memLp_macroBasis (u := (0 : V)) one_pos i).eLpNorm_ne_top
  have hfin : eLpNorm a 2 volume ^ 2 ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top hb) (ENNReal.pow_ne_top hf₂.eLpNorm_ne_top)) hle
  exact hfin (show eLpNorm a 2 volume ^ 2 = ⊤ by rw [ht]; simp)

/-- The phase projection takes ordinary (L^2) fields into ordinary (L^2). -/
theorem AMUXY.JFA.memLp_phaseMacroProjection {f : Phase → ℝ} (hf : Measurable f)
    (hf₂ : MemLp f 2 volume) : MemLp (phaseMacroProjection f) 2 volume := by
  have h (i : I) : MemLp (fun z : Phase =>
      (∫ v, f (z.1, v) * macroBasis 0 1 i v) * macroBasis 0 1 i z.2) 2 volume :=
    (memLp_macroMoment hf hf₂ i).mul_prod (by norm_num) (memLp_macroBasis one_pos i)
  unfold phaseMacroProjection macroProj
  simpa only [Finset.sum_apply] using (memLp_finsetSum Finset.univ fun i _ => h i)

/-- The macroscopic phase projection is idempotent on the chosen slice representatives. -/
theorem AMUXY.JFA.phaseMacroProjection_idempotent (f : Phase → ℝ) :
    phaseMacroProjection (phaseMacroProjection f) = phaseMacroProjection f := by
  funext z
  exact congrFun (macroProj_macroProj one_pos (by decide : 0 < 3) (fun v => f (z.1, v))) z.2

/-- Twice the sum of the two squared dissipation norms bounds the norm of a sum. -/
private theorem AMUXY.JFA.sliceDissipation_add_le (K : CollisionKernel 3) {f g : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    sliceDissipation K (f + g) ≤ 2 * (sliceDissipation K f + sliceDissipation K g) := by
  rw [sliceDissipation_eq_eLpNorm_sq K (hf.add hg), sliceDissipation_eq_eLpNorm_sq K hf,
    sliceDissipation_eq_eLpNorm_sq K hg]
  have he : phaseCollisionVector (f + g) = phaseCollisionVector f + phaseCollisionVector g :=
    funext (phaseCollisionVector_add f g)
  rw [he]
  refine (pow_le_pow_left' ?_ 2).trans (ENNReal.add_sq_le_two_mul _ _)
  exact eLpNorm_add_le (measurable_phaseCollisionVector hf).aestronglyMeasurable
    (measurable_phaseCollisionVector hg).aestronglyMeasurable (by norm_num)

/-- Lemma 4.1, equation (4.2) (p. 974), on the phase-space form domain: there are `c > 0` and `C`
with `c ‖g‖²_{X⁰} − C ‖P g‖²_{L²(ℝ⁶)} ≤ (L g, g) ≤ 2 (L₁ g, g) ≤ ‖g‖²_{X⁰}` for every measurable
`g ∈ L²(ℝ⁶)` of finite integrated collision energy. The macroscopic remainder uses precisely the
ordinary phase-space `L²` norm of the projection, as in the paper. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseLinearizedCoercivity
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {f : Phase → ℝ}, Measurable f →
      MemLp f 2 volume → sliceDissipation K f ≠ ⊤ →
      c * (sliceDissipation K f).toReal -
          C * (eLpNorm (phaseMacroProjection f) 2 volume ^ 2).toReal ≤
        (phaseLinearizedEnergy K f).toReal ∧
      (phaseLinearizedEnergy K f).toReal ≤ 2 * (phaseParticleEnergy K f).toReal ∧
      (phaseParticleEnergy K f).toReal ≤ (sliceDissipation K f).toReal := by
  obtain ⟨A, hA, hA', hMic⟩ := hK.exists_phaseMicroscopicEnergy_le
  obtain ⟨B, hB, hMac⟩ := hK.exists_sliceDissipation_phaseMacroProjection_le
  have hA₀ := ENNReal.toReal_pos hA.ne' hA'
  refine ⟨(2 * A.toReal)⁻¹, (2 * B.toReal) / (2 * A.toReal), by positivity, by positivity,
    fun {f} hf hf₂ hE => ?_⟩
  let P := phaseMacroProjection f
  have hP := measurable_phaseMacroProjection hf
  have hP₂ := memLp_phaseMacroProjection hf hf₂
  obtain ⟨hL, hL₁⟩ := hK.phaseLinearizedEnergy_le_two_mul_phaseParticleEnergy hf
  have hL₁' := ne_top_of_le_ne_top hE hL₁
  have hL' := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hL₁') hL
  have hP' : sliceDissipation K P ≤ B * eLpNorm P 2 volume ^ 2 := by
    have h := hMac hP
    change sliceDissipation K (phaseMacroProjection (phaseMacroProjection f)) ≤ _ at h
    rw [phaseMacroProjection_idempotent] at h
    exact h
  have hMain : sliceDissipation K f ≤
      2 * (A * phaseLinearizedEnergy K f + B * eLpNorm P 2 volume ^ 2) := by
    have h := sliceDissipation_add_le K (hf.sub hP) hP
    rw [sub_add_cancel] at h
    exact h.trans (mul_le_mul_right (add_le_add (hMic hf hf₂ hE) hP') 2)
  have hFin : 2 * (A * phaseLinearizedEnergy K f + B * eLpNorm P 2 volume ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hA' hL', ENNReal.mul_ne_top hB (ENNReal.pow_ne_top hP₂.eLpNorm_ne_top)⟩)
  have hh := ENNReal.toReal_mono hFin hMain
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add
    (ENNReal.mul_ne_top hA' hL') (ENNReal.mul_ne_top hB (ENNReal.pow_ne_top hP₂.eLpNorm_ne_top)),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hh
  refine ⟨?_, ?_, ENNReal.toReal_mono hE hL₁⟩
  · rw [← div_eq_inv_mul, div_mul_eq_mul_div, ← sub_div,
      div_le_iff₀ (by positivity : 0 < 2 * A.toReal)]
    linarith only [hh]
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hL₁') hL

end KineticTheory.Boltzmann
