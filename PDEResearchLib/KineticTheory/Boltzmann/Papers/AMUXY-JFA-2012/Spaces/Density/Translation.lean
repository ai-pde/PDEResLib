import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SliceEnergy
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Calculus.Density
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Mollification in the integrated velocity fractional seminorm

On functions with compact velocity support, the phase dissipation of [AMUXY12] is comparable to the
integrated fractional seminorm `∫_x ‖f(x, ·)‖²_{Ḣ^s_v} dx` plus `‖f‖²_{L²}` (`CompactSupport`). This
file writes this seminorm in translation form,

  `∫_{ℝ³} ‖f(· + (0, h)) - f‖²_{L²(ℝ⁶)} / |h|^{3+2s} dh`,

which commutes with phase convolution, and proves that mollification converges in it.

## Main definitions

* `velocityIncrement f h`: `z ↦ f(z + (0, h)) - f(z)`.
* `velocityFractionalEnergy s f`: the translation form above.

## Main results

* `velocityFractionalEnergy_eq_slices`: equality with the integral of the squared Gagliardo
  seminorms of the velocity slices.
* `velocityIncrement_normed_convolution`: translation in `v` commutes with convolution.
* `tendsto_velocityFractionalEnergy_mollification`: convergence of mollifications for `f ∈ L²`
  with finite fractional energy.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory MeasureTheory.Measure Metric PDEResLib Set
open scoped Convolution ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real scalar multiplication as a continuous bilinear map. -/
local notation "L" => ContinuousLinearMap.lsmul ℝ ℝ

/-- Phase volume is the product of the two Lebesgue Haar measures. -/
instance phaseVolumeIsAddHaarMeasure : IsAddHaarMeasure (volume : Measure Phase) :=
  prod.instIsAddHaarMeasure _ _

/-- Phase volume is invariant under simultaneous negation of position and velocity. -/
instance phaseVolumeIsNegInvariant : IsNegInvariant (volume : Measure Phase) := by
  constructor
  change map (Prod.map Neg.neg Neg.neg) ((volume : Measure V).prod volume) = _
  rw [← map_prod_map _ _ measurable_neg measurable_neg, map_neg_eq_self]
  rfl

/-- Translation of a phase field in velocity alone, followed by subtraction:
`f(x, v + h) - f(x, v)`. -/
def velocityIncrement (f : Phase → ℝ) (h : V) (z : Phase) : ℝ :=
  f (z + (0, h)) - f z

/-- The squared fractional velocity seminorm in translation coordinates:
`∫ ‖f(· + (0, h)) - f‖²_{L²} |h|^{-3-2s} dh`. -/
def velocityFractionalEnergy (s : ℝ) (f : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ h : V, eLpNorm (velocityIncrement f h) 2 volume ^ 2 / ‖h‖ₑ ^ (3 + 2 * s)

/-- The integrand in the translation representation is measurable. -/
theorem measurable_velocityFractionalIntegrand (s : ℝ) {f : Phase → ℝ}
    (hf : Measurable f) :
    Measurable (fun h : V => eLpNorm (velocityIncrement f h) 2 volume ^ 2 /
      ‖h‖ₑ ^ (3 + 2 * s)) := by
  simp_rw [eLpNorm_two_sq]
  apply Measurable.div _ (measurable_enorm.pow_const _)
  apply Measurable.lintegral_prod_right
  unfold velocityIncrement
  fun_prop

/-- The translation representation equals the spatial integral of the
squared fractional seminorm of the velocity slices (Tonelli), and the slice seminorms are
measurable in `x`. -/
private theorem velocityFractionalEnergy_data (s : ℝ) {f : Phase → ℝ} (hf : Measurable f) :
    let S (x : V) := fracDiffENorm volume univ 2 s (fun v => f (x, v)) ^ (2 : ℝ)
    Measurable S ∧ velocityFractionalEnergy s f = ∫⁻ x : V, S x := by
  intro S
  let G (h x v : V) := ‖f (x, v + h) - f (x, v)‖ₑ ^ (2 : ℕ)
  let D (h : V) := ‖h‖ₑ ^ (3 + 2 * s)
  have hG (h : V) : Measurable (fun p : V × V => G h p.1 p.2) := by
    unfold G
    fun_prop
  have hGv (h x : V) : Measurable (G h x) := (hG h).comp (measurable_const.prodMk measurable_id)
  have hGx (h : V) : Measurable (fun x => ∫⁻ v, G h x v) := (hG h).lintegral_prod_right'
  have hm : Measurable (fun z : (V × V) × V => G z.1.1 z.1.2 z.2 / D z.1.1) := by
    unfold G D
    fun_prop
  have hm' : Measurable (fun z : V × V => (∫⁻ v, G z.1 z.2 v) / D z.1) := by
    convert hm.lintegral_prod_right' (ν := (volume : Measure V)) using 1
    funext z
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (hGv z.1 z.2)]
  have hSlice (x : V) : (∫⁻ h : V, (∫⁻ v : V, G h x v) / D h) = S x := by
    have hf' : Measurable (fun v : V => f (x, v)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    have e := fracDiffENorm_rpow_eq_lintegral_translation (μ := (volume : Measure V))
      (s := s) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf'.aestronglyMeasurable
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two, finrank_euclideanSpace_fin,
      Nat.cast_ofNat, eLpNorm_two_sq] at e
    simpa only [S, G, D, ENNReal.rpow_two, mul_comm (2 : ℝ) s] using e.symm
  refine ⟨?_, ?_⟩
  · exact (funext hSlice) ▸ hm'.lintegral_prod_left'
  unfold velocityFractionalEnergy
  simp_rw [eLpNorm_two_sq]
  calc
    _ = ∫⁻ h : V, ∫⁻ x : V, (∫⁻ v : V, G h x v) / D h := by
      apply lintegral_congr
      intro h
      have he : (fun z : Phase => ‖velocityIncrement f h z‖ₑ ^ 2) =
          fun z => G h z.1 z.2 := by
        funext z
        rcases z with ⟨x, v⟩
        simp [velocityIncrement, G]
      rw [he]
      change ((∫⁻ p : V × V, G h p.1 p.2 ∂(volume : Measure V).prod volume) / D h) = _
      rw [lintegral_prod _ (hG h).aemeasurable, div_eq_mul_inv,
        ← lintegral_mul_const _ (hGx h)]
      rfl
    _ = ∫⁻ x : V, ∫⁻ h : V, (∫⁻ v : V, G h x v) / D h :=
      lintegral_lintegral_swap hm'.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      exact hSlice x

/-- The squared fractional velocity seminorm of a measurable field is measurable in position. -/
theorem measurable_velocityFractionalSlice (s : ℝ) {f : Phase → ℝ} (hf : Measurable f) :
    Measurable (fun x : V => fracDiffENorm volume univ 2 s (fun v => f (x, v)) ^ (2 : ℝ)) :=
  (velocityFractionalEnergy_data s hf).1

/-- The squared translation norm equals the integral of the squared slice norms. -/
theorem velocityFractionalEnergy_eq_slices (s : ℝ) {f : Phase → ℝ} (hf : Measurable f) :
    velocityFractionalEnergy s f =
      ∫⁻ x : V, fracDiffENorm volume univ 2 s (fun v => f (x, v)) ^ (2 : ℝ) :=
  (velocityFractionalEnergy_data s hf).2

/-- Shifting in velocity commutes with convolution in the full phase space. -/
theorem velocityIncrement_normed_convolution (φ : ContDiffBump (0 : Phase))
    {f : Phase → ℝ} (hf : LocallyIntegrable f volume) (h : V) :
    velocityIncrement (φ.normed volume ⋆[L, volume] f) h =
      φ.normed volume ⋆[L, volume] velocityIncrement f h := by
  funext z
  exact normed_convolution_comp_add_sub φ hf (0, h) z

/-- Mollification of a phase-space `L²` field converges in the integrated
velocity fractional seminorm when this seminorm is finite. For each `h` the increment converges in
`L²`, and dominated convergence in `h` uses `‖φ * u‖_{L²} ≤ ‖u‖_{L²}` for the normalized mollifier.
-/
theorem tendsto_velocityFractionalEnergy_mollification
    {s : ℝ} {f : Phase → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 volume)
    (hfD : velocityFractionalEnergy s f ≠ ⊤) {φ : ℕ → ContDiffBump (0 : Phase)}
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n => velocityFractionalEnergy s
      ((φ n).normed volume ⋆[L, volume] f - f)) atTop (𝓝 0) := by
  let u (n : ℕ) := (φ n).normed volume ⋆[L, volume] f - f
  have hloc := hf₂.locallyIntegrable (by norm_num)
  have hu (n : ℕ) : Measurable (u n) :=
    (((φ n).hasCompactSupport_normed (μ := (volume : Measure Phase))).continuous_convolution_left L
      (φ n).continuous_normed hloc).measurable.sub hf
  have hi (n : ℕ) (h : V) :
      velocityIncrement (u n) h =
        (φ n).normed volume ⋆[L, volume] velocityIncrement f h - velocityIncrement f h := by
    funext z
    have he := congrFun (velocityIncrement_normed_convolution (φ n) hloc h) z
    simp only [velocityIncrement, Pi.sub_apply, u] at he ⊢
    rw [← he]
    abel
  have hg (h : V) : MemLp (velocityIncrement f h) 2 volume :=
    (hf₂.comp_measurePreserving (measurePreserving_add_right volume (0, h))).sub hf₂
  change Tendsto (fun n => ∫⁻ h : V, eLpNorm (velocityIncrement (u n) h) 2 volume ^ 2 /
    ‖h‖ₑ ^ (3 + 2 * s)) atTop (𝓝 0)
  rw [← lintegral_zero]
  refine tendsto_lintegral_of_dominated_convergence
    (fun h : V => 4 * (eLpNorm (velocityIncrement f h) 2 volume ^ 2 / ‖h‖ₑ ^ (3 + 2 * s)))
    (fun n => measurable_velocityFractionalIntegrand s (hu n))
    (fun n => ae_of_all _ fun h => ?_) ?_ (ae_of_all _ fun h => ?_)
  · change eLpNorm (velocityIncrement (u n) h) 2 volume ^ 2 / ‖h‖ₑ ^ (3 + 2 * s) ≤
      4 * (eLpNorm (velocityIncrement f h) 2 volume ^ 2 / ‖h‖ₑ ^ (3 + 2 * s))
    rw [hi, ← mul_div_assoc, show (4 : ℝ≥0∞) = 2 ^ (2 : ℕ) by norm_num, ← mul_pow]
    gcongr
    have hC : AEStronglyMeasurable
        ((φ n).normed volume ⋆[L, volume] velocityIncrement f h) volume :=
      ((φ n).hasCompactSupport_normed.continuous_convolution_left L
        (φ n).continuous_normed ((hg h).locallyIntegrable (by norm_num))).aestronglyMeasurable
    refine (eLpNorm_sub_le hC (hg h).1 (by norm_num)).trans ?_
    rw [two_mul]
    have hle := eLpNorm_normed_convolution_le (μ := (volume : Measure Phase))
      (p := (2 : ℝ≥0∞)) (φ n) (by norm_num) (hg h).1
    exact add_le_add hle le_rfl
  · rw [lintegral_const_mul _ (measurable_velocityFractionalIntegrand s hf)]
    exact ENNReal.mul_ne_top (by norm_num) hfD
  · change Tendsto (fun n => eLpNorm (velocityIncrement (u n) h) 2 volume ^ 2 /
      ‖h‖ₑ ^ (3 + 2 * s)) atTop (𝓝 ((fun _ : V => (0 : ℝ≥0∞)) h))
    by_cases hh : h = 0
    · subst h
      have hz (g : Phase → ℝ) : velocityIncrement g 0 = 0 := by
        funext z
        simp [velocityIncrement, Prod.mk_zero_zero]
      simp_rw [hz, eLpNorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.zero_div]
      exact tendsto_const_nhds
    · simp_rw [hi]
      have ht := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
        (tendsto_eLpNorm_normed_convolution_sub hφ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hg h))
      have h₀ : ‖h‖ₑ ^ (3 + 2 * s) ≠ 0 :=
        (ENNReal.rpow_pos (enorm_pos.2 hh) enorm_ne_top).ne'
      simpa using ENNReal.Tendsto.div_const ht (Or.inr h₀)

end KineticTheory.Boltzmann.AMUXY.JFA
