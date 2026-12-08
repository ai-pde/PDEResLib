import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.SchwartzProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundCollisionPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.CutoffVelocityLeibniz
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.SobolevUpper

/-! # Removing the angular cutoff in the tested velocity Leibniz rule

The velocity Leibniz rule (4.4) of [AMUXY12] involves the trilinear operator
`T(f, g, m) = ∫∫ B m_* (f'_* g' - f_* g) dv_* dσ`, in which the background `m` is a derivative of
the square-root Maxwellian `μ^{1/2}`. Tested against `h`, its pre/post-collisional symmetrization is

  `(T(f, g, m), h) = ½ ∫∫∫ B (f'_* g' - f_* g) (m_* h - m'_* h') dv dv_* dσ`,

which is absolutely convergent without angular cutoff once `m` and `∇m` have Gaussian decay. This
file identifies the cutoff pairing `testedCollisionT` with this symmetric form for every positive
cutoff `ε`, proves the convergence as `ε → 0`, and passes the cutoff Leibniz rule of
`CutoffVelocityLeibniz` to the limit.

## Main definitions

* `AMUXY.JFA.backgroundCollisionPairing K m f g h`: the symmetric tested form above.

## Main results

* `AMUXY.JFA.testedCollisionT_eq_background_of_integrable`: reversal identity, assuming the
  unsymmetrized integrand is integrable.
* `IsPowerLawNonCutoff.integrable_backgroundCollisionIntegrand_schwartz`: integrability of the
  symmetric integrand when `|m|, |∇m| ≤ A exp(-3|v|²/16)`.
* `IsPowerLawNonCutoff.tendsto_testedCollisionT_cutoff`: the cutoff pairings converge to the
  symmetric form.
* `IsPowerLawNonCutoff.backgroundCollisionPairing_lineDeriv_test`: the tested velocity Leibniz
  rule `-(T(f, g, m), ∂_e h) = (T(∂_e f, g, m), h) + (T(f, ∂_e g, m), h) + (T(f, g, ∂_e m), h)`.

## Implementation notes

The convergence statement is reduced to a kernel whose kinetic factor is exactly `|v - v_*|^γ`
(`exists_kinetic_representative_eq_ang`), which has the same cutoff collision measures.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib
open KineticTheory.Boltzmann.NonCutoff
open scoped ENNReal SchwartzMap LineDeriv Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "P" => (V × V) × (V × V)
local notation "G" => backgroundGaussian

/-- The symmetric tested form with background `m`:
`½ ∫ (f'_* g' - f_* g) (m_* h - m'_* h') dμ_K`, where `dμ_K = B dv dv_* dσ` is the collision
measure of `K`. For `m = μ^{1/2}` it is the tested collision form `(Γ(f, g), h)`. -/
def AMUXY.JFA.backgroundCollisionPairing (K : CollisionKernel 3) (m f g h : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : Z, backgroundCollisionIntegrand m f g h x ∂K.collisionMeasure

/-- Pre/post reversal distributes the collision difference over the inputs
and the background-weighted test when the unsymmetrized form is integrable:
`∫ (f'_* g' - f_* g) m_* h dμ_J` equals the symmetric form `backgroundCollisionPairing J m f g h`.
The kernel `J` only needs measurable kinetic and angular parts. -/
theorem AMUXY.JFA.testedCollisionT_eq_background_of_integrable
    (J : CollisionKernel 3) (hk : Measurable J.kin) (hb : Measurable J.ang) (m f g h : S)
    (hI : Integrable (fun x : Z => perturbationInputDifference f g (collisionPair x) *
      (m x.1.2 * h x.1.1)) J.collisionMeasure) :
    testedCollisionT J f g m h = backgroundCollisionPairing J m f g h := by
  let F (p : P) := perturbationInputDifference f g p * (m p.1.2 * h p.1.1)
  have hm : Continuous F := by unfold F perturbationInputDifference; fun_prop
  have hF : Integrable (fun x : Z => F (collisionPair x)) J.collisionMeasure := hI
  have hF' := (integrable_comp_collisionPair_iff J hk hb hm.stronglyMeasurable).mp hF
  have hsym := integral_comp_collisionPair_eq J hk hb hm.stronglyMeasurable
  have he (x : Z) : backgroundCollisionIntegrand m f g h x =
      F (collisionPair x) + F (collisionPair x).swap := by
    simp only [backgroundCollisionIntegrand, backgroundTestDifference, F,
      perturbationInputDifference, Prod.fst_swap, Prod.snd_swap]
    ring
  change (∫ x : Z, F (collisionPair x) ∂J.collisionMeasure) =
    (1 / 2 : ℝ) * ∫ x : Z, backgroundCollisionIntegrand m f g h x ∂J.collisionMeasure
  simp_rw [he]
  rw [integral_add hF hF', ← hsym]
  ring

/-- The angular cutoff supplies the integrability required by reversal, so the cutoff tested
operator equals the symmetric form of the truncated kernel for every Schwartz `m, f, g, h`. -/
private theorem AMUXY.JFA.testedCollisionT_cutoff_eq_background {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {ε : ℝ} (hε : 0 < ε) (m f g h : S) :
    testedCollisionT (K.angularTruncation ε) f g m h =
      backgroundCollisionPairing (K.angularTruncation ε) m f g h :=
  testedCollisionT_eq_background_of_integrable (K.angularTruncation ε) hk
    (K.measurable_angularTruncation_ang hK.measurable_angular ε) m f g h
    (integrable_testedCollisionT_cutoff hK hk hkin hε f g m h)

/-- Uses the bounded first-input estimate to give finite input energy on Schwartz fields.
The Gaussian-weighted input square of `(f, g)` is bounded by the Lipschitz constant and sup norm
of `f`, the non-isotropic energy of `g` and its weighted `L²` norm, all finite here. -/
private theorem NonCutoff.IsPowerLawNonCutoff.gaussianWeightedInputEnergy_ne_top_schwartz
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (f g : S) :
    gaussianWeightedInputEnergy K 1 f g ≠ ⊤ := by
  obtain ⟨U, _, hU, _, hb, _⟩ := hK.exists_lipschitz_redistributed_squares_le hk hkin
  obtain ⟨C, hC, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hE : nonIsotropicEnergy K g ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hSch g)
  let L := (SchwartzMap.seminorm ℝ 0 1 f).toNNReal
  have hLip : LipschitzWith L (f : V → ℝ) := by
    apply lipschitzWith_of_nnnorm_fderiv_le f.differentiable
    intro v
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (apply_nonneg _ _)]
    simpa only [norm_iteratedFDeriv_one] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 1 v
  have hb' := hb (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) f)
    (fun v => SchwartzMap.norm_le_seminorm ℝ f v) hLip g.continuous.measurable hE
  have hgW := weightedVelocityEnergy_ne_top_ofSchwartz (γ + 2 * s) g
  exact ne_top_of_le_ne_top (by finiteness) hb'

/-- The symmetric background integrand is absolutely integrable on the
velocity core when the background and its derivative have Gaussian decay. The proof combines the
Cauchy–Schwarz bound `exists_lintegral_backgroundCollisionIntegrand_le` with finiteness of the
input energy of `(f, g)` and of the non-isotropic energy of `h`. -/
theorem NonCutoff.IsPowerLawNonCutoff.integrable_backgroundCollisionIntegrand_schwartz
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (m f g h : S) {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ v : V, ‖m v‖ ≤ A * G (3 / 16 : ℝ) v)
    (hd : ∀ v : V, ‖fderiv ℝ m v‖ ≤ A * G (3 / 16 : ℝ) v) :
    Integrable (backgroundCollisionIntegrand m f g h) K.collisionMeasure := by
  obtain ⟨J, hJ, hk, hkin, hmeasure⟩ := hK.exists_measurable_kinetic_representative
  rw [hmeasure]
  obtain ⟨C, hC, hSch⟩ := hJ.exists_schwartz_energy_le_weightedSobolev
  have hhE : nonIsotropicEnergy J h ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hSch h)
  have hIn := hJ.gaussianWeightedInputEnergy_ne_top_schwartz hk hkin f g
  obtain ⟨D, hD, hBound⟩ := hJ.exists_lintegral_backgroundCollisionIntegrand_le
  have hm' : Measurable (backgroundCollisionIntegrand m f g h) := by
    unfold backgroundCollisionIntegrand backgroundTestDifference perturbationInputDifference
    fun_prop
  exact ⟨hm'.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2
    ((hBound m hA hm hd f.continuous.measurable g.continuous.measurable
      h.continuous.measurable hhE).trans_lt (by finiteness))⟩

/-- Convergence of the cutoff tested collision for a background with Gaussian
decay of itself and its gradient: as `ε → 0⁺`, `testedCollisionT (K.angularTruncation ε) f g m h`
tends to `backgroundCollisionPairing K m f g h`. The symmetric integrand vanishes on the diagonal,
so dominated convergence applies to the truncated measures. -/
theorem NonCutoff.IsPowerLawNonCutoff.tendsto_testedCollisionT_cutoff
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (m f g h : S) {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ v : V, ‖m v‖ ≤ A * G (3 / 16 : ℝ) v)
    (hd : ∀ v : V, ‖fderiv ℝ m v‖ ≤ A * G (3 / 16 : ℝ) v) :
    Tendsto (fun ε => testedCollisionT (K.angularTruncation ε) f g m h)
      (𝓝[>] (0 : ℝ)) (𝓝 (backgroundCollisionPairing K m f g h)) := by
  obtain ⟨J, hJ, hk, hkin, he, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  have hI := hJ.integrable_backgroundCollisionIntegrand_schwartz m f g h hA hm hd
  let P₀ (p : P) := perturbationInputDifference f g p * backgroundTestDifference m h p
  have hP₀ (p : V × V) : P₀ (p, p) = 0 := by
    simp only [P₀, perturbationInputDifference, sub_self, zero_mul]
  have ht := tendsto_integral_collisionPair_angularTruncation J hk hJ.measurable_angular hP₀ hI
  have ht' := ht.const_mul (1 / 2 : ℝ)
  change Tendsto (fun ε => backgroundCollisionPairing (J.angularTruncation ε) m f g h)
    (𝓝[>] (0 : ℝ)) (𝓝 (backgroundCollisionPairing J m f g h)) at ht'
  have he' : backgroundCollisionPairing J m f g h = backgroundCollisionPairing K m f g h := by
    simp only [backgroundCollisionPairing, he]
  rw [he'] at ht'
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  have hCut : (K.angularTruncation ε).collisionMeasure = (J.angularTruncation ε).collisionMeasure :=
    collisionMeasure_congr_kin_of_pos
      (fun r hr => (hK.kinetic_power r hr).trans (hkin r hr.le).symm)
      (by simp only [CollisionKernel.angularTruncation, hAng])
  rw [← testedCollisionT_cutoff_eq_background hJ hk hkin hε' m f g h]
  simp only [testedCollisionT, hCut]

/-- The full velocity Leibniz rule, tested with the background and its
derivative in the Gaussian class. The derivative `∂_e` of the test is moved onto the two inputs
and the background; this is the tested form of one step of (4.4) in [AMUXY12]. The proof takes
the limit `ε → 0` in the cutoff identity `testedCollisionT_cutoff_lineDeriv_test`. -/
theorem NonCutoff.IsPowerLawNonCutoff.backgroundCollisionPairing_lineDeriv_test
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (e : V) (m f g h : S) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm : ∀ v : V, ‖m v‖ ≤ A * G (3 / 16 : ℝ) v)
    (hd : ∀ v : V, ‖fderiv ℝ m v‖ ≤ A * G (3 / 16 : ℝ) v)
    (hm' : ∀ v : V, ‖(∂_{e} m) v‖ ≤ B * G (3 / 16 : ℝ) v)
    (hd' : ∀ v : V, ‖fderiv ℝ (∂_{e} m : S) v‖ ≤ B * G (3 / 16 : ℝ) v) :
    -backgroundCollisionPairing K m f g (∂_{e} h : S) =
      backgroundCollisionPairing K m (∂_{e} f : S) g h +
        backgroundCollisionPairing K m f (∂_{e} g : S) h +
        backgroundCollisionPairing K (∂_{e} m : S) f g h := by
  have h₁ := (hK.tendsto_testedCollisionT_cutoff m f g (∂_{e} h) hA hm hd).neg
  have h₂ := ((hK.tendsto_testedCollisionT_cutoff m (∂_{e} f) g h hA hm hd).add
    (hK.tendsto_testedCollisionT_cutoff m f (∂_{e} g) h hA hm hd)).add
    (hK.tendsto_testedCollisionT_cutoff (∂_{e} m) f g h hB hm' hd')
  apply tendsto_nhds_unique h₁
  refine h₂.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hK.testedCollisionT_cutoff_lineDeriv_test hε e f g m h).symm

end KineticTheory.Boltzmann
