import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Decompositions.FrequencyDecomposition
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.Space.SchwartzFrequencyNorm
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.RadialMultiplierProfile

/-!
# Reconstruction by finite frequency sums before removing the projections

For the signed Schwartz weak form, each finite frequency sum has an angular
limit. These limits converge to the full form as the frequency projections
are removed.
-/

open MeasureTheory ComplexConjugate Filter Metric
open scoped FourierTransform SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- For Schwartz inputs the integral of the cutoff Fourier collision density equals the signed
weak collision pairing on the real velocity representatives. -/
private theorem Cutoff.integral_fourierCollisionDensity_eq_signed_schwartz
    {K : CollisionKernel d} (hK : Cutoff.IsGradCutoff K) (hb : Measurable K.ang)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d => φ ‖z‖))
    (g h f : 𝓢(Vel d, ℂ)) (hg : ∀ v, (g v).im = 0)
    (hh : ∀ v, (h v).im = 0) (hf : ∀ v, (f v).im = 0) :
    (∫ x, fourierCollisionDensity K (𝓕 (fun v : Vel d => (φ ‖v‖ : ℂ)))
      (𝓕 (g : Vel d → ℂ)) (𝓕 (h : Vel d → ℂ)) (𝓕 (f : Vel d → ℂ)) x
        ∂(volume.prod ((sphereMeasure d).prod volume))) =
      Cutoff.signedWeakCollision K φ (fun v => (g v).re) (fun v => (h v).re) f := by
  let G := g.postcompCLM Complex.reCLM
  let H := h.postcompCLM Complex.reCLM
  have hcast (u : 𝓢(Vel d, ℂ)) (hu : ∀ v, (u v).im = 0) :
      (fun v => ((u v).re : ℂ)) = u :=
    funext fun v => Complex.ext rfl (by simpa only [Complex.ofReal_im] using (hu v).symm)
  have hc (v : Vel d) : conj (f v) = f v := by
    have he : ((f v).re : ℂ) = f v := congrFun (hcast f hf) v
    rw [← he, Complex.conj_ofReal]
  have hgh : Integrable (fun p : Vel d × Vel d => G p.2 * H p.1 * φ ‖p.1 - p.2‖)
      (volume.prod volume) := by
    have hshift := measurePreserving_prod_sub_swap (volume : Measure (Vel d)) volume
    have hi := hshift.integrable_comp_of_integrable (G.integrable.mul_prod hΦ)
    refine (hi.mul_bdd (H.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => SchwartzMap.norm_le_seminorm ℝ H p.1)).congr
        (ae_of_all _ fun p => ?_)
    change G p.2 * φ ‖p.1 - p.2‖ * H p.1 = G p.2 * H p.1 * φ ‖p.1 - p.2‖
    ring
  have hHf : Integrable (𝓕 (fun v => (H v : ℂ))) := by
    change Integrable (𝓕 (fun v => ((h v).re : ℂ)))
    rw [hcast h hh, ← SchwartzMap.fourier_coe]
    exact (𝓕 h).integrable
  have hFf : Integrable (𝓕 (f : Vel d → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  have he := Cutoff.signedWeakCollision_eq_integral_fourierCollisionDensity
    hK hb hφ hΦ G.integrable H.integrable hHf H.continuous hgh
    f.integrable hFf f.continuous
  change _ = Cutoff.signedWeakCollision K φ G H f
  have hG : (fun v => (G v : ℂ)) = g := hcast g hg
  have hH : (fun v => (H v : ℂ)) = h := hcast h hh
  rw [hG, hH, funext hc] at he
  exact he.symm

/-- The angular cutoff limit of a Fourier density with real Schwartz data
is the signed weak form. This also applies to a Fourier-localized kinetic factor. -/
theorem tendsto_integral_fourierCollisionDensity_angularTruncation
    {K : CollisionKernel d} (hK : HasFiniteMomentumTransfer K)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d => φ ‖z‖))
    (hI : Integrable (fun z : Vel d => φ ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)))
    (g h f : 𝓢(Vel d, ℂ)) (hg : ∀ v, (g v).im = 0)
    (hh : ∀ v, (h v).im = 0) (hf : ∀ v, (f v).im = 0) :
    Tendsto (fun ε => ∫ x, fourierCollisionDensity (K.angularTruncation ε)
      (𝓕 (fun z : Vel d => (φ ‖z‖ : ℂ))) (𝓕 (g : Vel d → ℂ))
      (𝓕 (h : Vel d → ℂ)) (𝓕 (f : Vel d → ℂ)) x
        ∂(volume.prod ((sphereMeasure d).prod volume))) (𝓝[>] 0)
      (𝓝 (signedWeakCollision K φ (fun v => (g v).re) (fun v => (h v).re) f)) := by
  let R := SchwartzMap.postcompCLM (E := Vel d) Complex.reCLM
  have hlim := tendsto_signedWeakCollision_angularTruncation_of_integrable_radial_moment
    hK hφ hI (R g) (R h) f
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (Cutoff.integral_fourierCollisionDensity_eq_signed_schwartz
    (K.isGradCutoff_angularTruncation hK hε)
    (K.measurable_angularTruncation_ang hK.measurable_ang ε) hφ hΦ g h f hg hh hf).symm

/-- This cutoff limit can be applied directly to the projected Fourier
inputs in each of the four grouped sums. The conjugate symmetry condition
on a symbol ensures that the projection preserves real inputs. -/
theorem tendsto_integral_projected_fourierCollisionDensity_angularTruncation
    {K : CollisionKernel d} (hK : HasFiniteMomentumTransfer K)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d => φ ‖z‖))
    (hI : Integrable (fun z : Vel d => φ ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)))
    (g h f a b c : 𝓢(Vel d, ℂ)) (hg : ∀ v, (g v).im = 0)
    (hh : ∀ v, (h v).im = 0) (hf : ∀ v, (f v).im = 0)
    (ha : ∀ ξ, a (-ξ) = star (a ξ)) (hb : ∀ ξ, b (-ξ) = star (b ξ))
    (hc : ∀ ξ, c (-ξ) = star (c ξ)) :
    let G := SchwartzMap.fourierMultiplierCLM ℂ (a : Vel d → ℂ) g
    let H := SchwartzMap.fourierMultiplierCLM ℂ (b : Vel d → ℂ) h
    let T := SchwartzMap.fourierMultiplierCLM ℂ (c : Vel d → ℂ) f
    Tendsto (fun ε => ∫ x, fourierCollisionDensity (K.angularTruncation ε)
      (𝓕 (fun z : Vel d => (φ ‖z‖ : ℂ)))
      (fun ξ => a ξ * 𝓕 (g : Vel d → ℂ) ξ)
      (fun ξ => b ξ * 𝓕 (h : Vel d → ℂ) ξ)
      (fun ξ => c ξ * 𝓕 (f : Vel d → ℂ) ξ) x
        ∂(volume.prod ((sphereMeasure d).prod volume))) (𝓝[>] 0)
      (𝓝 (signedWeakCollision K φ (fun v => (G v).re) (fun v => (H v).re) T)) := by
  intro G H T
  have hF (u m : 𝓢(Vel d, ℂ)) :
      𝓕 (⇑(SchwartzMap.fourierMultiplierCLM ℂ (m : Vel d → ℂ) u)) =
        fun ξ => m ξ * 𝓕 (u : Vel d → ℂ) ξ := by
    funext ξ
    rw [← SchwartzMap.fourier_coe, SchwartzMap.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth,
      SchwartzMap.fourier_coe, smul_eq_mul]
  have ht := tendsto_integral_fourierCollisionDensity_angularTruncation hK hφ hΦ hI G H T
    (PDEResLib.im_fourierMultiplierCLM_eq_zero_of_conj a.hasTemperateGrowth ha g hg)
    (PDEResLib.im_fourierMultiplierCLM_eq_zero_of_conj b.hasTemperateGrowth hb h hh)
    (PDEResLib.im_fourierMultiplierCLM_eq_zero_of_conj c.hasTemperateGrowth hc f hf)
  simpa only [G, H, T, hF] using ht

/-- Remove the angular cutoff at each finite frequency truncation of (2.3),
then remove the frequency truncation. This order of limits applies to a
signed radial kinetic block on the real Schwartz core. -/
theorem tendsto_signed_fourierInteractionPartialSum_angular_first
    (χ : Besov.Cutoff (Vel d)) (hχ : ∀ v, χ (-v) = χ v)
    {K : CollisionKernel d} (hK : HasFiniteMomentumTransfer K)
    (hfwd : NonCutoff.IsForwardSupported K)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d => φ ‖z‖))
    (hI : Integrable (fun z : Vel d => φ ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)))
    (g h f : 𝓢(Vel d, ℂ)) (hg : ∀ v, (g v).im = 0)
    (hh : ∀ v, (h v).im = 0) (hf : ∀ v, (f v).im = 0) :
    ∃ S : ℕ → ℂ,
      (∀ n, Tendsto (fun ε => fourierInteractionPartialSum χ (K.angularTruncation ε) ρ
        (𝓕 (fun z : Vel d => (φ ‖z‖ : ℂ))) (𝓕 (g : Vel d → ℂ))
        (𝓕 (h : Vel d → ℂ)) (𝓕 (f : Vel d → ℂ)) n) (𝓝[>] 0) (𝓝 (S n))) ∧
      Tendsto S atTop
        (𝓝 (signedWeakCollision K φ (fun v => (g v).re) (fun v => (h v).re) f)) := by
  let P (n : ℕ) (u : 𝓢(Vel d, ℂ)) := χ.schwartzLowOp n u
  let R := SchwartzMap.postcompCLM (E := Vel d) Complex.reCLM
  let Φ := fun z : Vel d => (φ ‖z‖ : ℂ)
  have hreal (n : ℕ) (u : 𝓢(Vel d, ℂ)) (hu : ∀ v, (u v).im = 0) :
      ∀ v, (P n u v).im = 0 := by
    simp only [P, Besov.Cutoff.schwartzLowOp]
    apply PDEResLib.im_fourierMultiplierCLM_eq_zero_of_conj
      (χ.lowSchwartz n).hasTemperateGrowth _ u hu
    intro ξ
    simp only [Besov.Cutoff.lowSchwartz_apply, Besov.Cutoff.low, smul_neg, hχ,
      Complex.star_def, Complex.conj_ofReal]
  refine ⟨fun n => signedWeakCollision K φ (R (P n g)) (R (P n h)) (P n f), ?_, ?_⟩
  · intro n
    have ht := tendsto_signedWeakCollision_angularTruncation_of_integrable_radial_moment
      hK hφ hI (R (P n g)) (R (P n h)) (P n f)
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    let K' := K.angularTruncation ε
    have hK' := K.isGradCutoff_angularTruncation hK hε
    have hb := K.measurable_angularTruncation_ang hK.measurable_ang ε
    have hhi : Integrable (𝓕 (h : Vel d → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 h).integrable
    have hfi : Integrable (𝓕 (f : Vel d → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 f).integrable
    have hi := integrable_fourierCollisionDensity hK' hb
      (FourierL2.continuous_fourier_of_integrable (hΦ.ofReal (𝕜 := ℂ))).measurable
      (FourierL2.continuous_fourier_of_integrable g.integrable).measurable
      (FourierL2.continuous_fourier_of_integrable h.integrable).measurable
      (FourierL2.continuous_fourier_of_integrable f.integrable).measurable hhi hfi
      (integral_nonneg fun _ => norm_nonneg _) (FourierL2.norm_fourier_le Φ)
      (FourierL2.norm_fourier_le (g : Vel d → ℂ))
    have he := integral_low_mul_eq_fourierInteractionPartialSum χ K'
      (hfwd.angularTruncation ε) hρ (𝓕 Φ) (𝓕 (g : Vel d → ℂ))
        (𝓕 (h : Vel d → ℂ)) (𝓕 (f : Vel d → ℂ)) hi n
    have hp := Cutoff.integral_fourierCollisionDensity_eq_signed_schwartz hK' hb hφ hΦ
      (P n g) (P n h) (P n f) (hreal n g hg) (hreal n h hh) (hreal n f hf)
    refine hp.symm.trans (Eq.trans ?_ he)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [P, fourierCollisionDensity, Besov.Cutoff.fourier_schwartzLowOp_apply, map_mul,
      Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_mul]
    ring
  · have hp (u : 𝓢(Vel d, ℂ)) : Tendsto (fun n => P n u) atTop (𝓝 u) :=
      χ.tendsto_schwartz_fourierLow u
    change Tendsto (fun n => signedWeakCollision K φ (R (P n g)) (R (P n h)) (P n f)) atTop
      (𝓝 (signedWeakCollision K φ (R g) (R h) f))
    exact tendsto_signedWeakCollision_of_schwartz hK hφ hI
      ((R.continuous.tendsto g).comp (hp g)) ((R.continuous.tendsto h).comp (hp h)) (hp f)

end KineticTheory.Boltzmann
