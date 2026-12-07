import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Decompositions.SchwartzFrequencyDecomposition
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Decompositions.FrequencyRegrouping

/-!
# The angular limit of a finite grouped frequency sum
-/

open MeasureTheory Filter
open scoped FourierTransform SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- If `∀ x, χ (-x) = χ x`, then `(∀ j ξ, χ.lowSchwartz j (-ξ) = star (χ.lowSchwartz j ξ))` and
`(∀ j ξ, χ.blockSchwartz j (-ξ) = star (χ.blockSchwartz j ξ))`. -/
private theorem conjSymmetric_cutoff_symbols (χ : Besov.Cutoff (Vel d))
    (heven : ∀ x, χ (-x) = χ x) :
    (∀ j ξ, χ.lowSchwartz j (-ξ) = star (χ.lowSchwartz j ξ)) ∧
    (∀ j ξ, χ.blockSchwartz j (-ξ) = star (χ.blockSchwartz j ξ)) := by
  have hlo (j : ℕ) (v : Vel d) : χ.low j (-v) = χ.low j v := by
    unfold Besov.Cutoff.low
    rw [smul_neg, heven]
  constructor
  · simp only [Besov.Cutoff.lowSchwartz_apply, hlo, Complex.star_def, Complex.conj_ofReal]
    exact fun _ _ => True.intro
  · intro j ξ
    simp only [Besov.Cutoff.blockSchwartz_apply, Complex.star_def, Complex.conj_ofReal]
    congr 1
    cases j with
    | zero => exact hlo 0 ξ
    | succ j => simp only [Besov.Cutoff.block_succ, hlo]

/-- The four sums of signed weak forms at a fixed frequency truncation. -/
def groupedWeakCollisionSum
    (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d)
    (φ : ℝ → ℝ) (φa : ℕ → ℝ → ℝ) (g h f : 𝓢(Vel d, ℂ)) (N : ℕ) : ℂ :=
    let M := Finset.range (N + 1)
    let S (p : ℕ) := M.filter (fun l => l < p + 5 ∧ p < l + 5)
    let U (p : ℕ) := M.filter (fun m => p ≤ m + 10 ∧ m ≤ p + 10)
    let wide (p : ℕ) : 𝓢(Vel d, ℂ) := χ.lowSchwartz (p + 2) - χ.lowSchwartz (p - 4)
    let withLow (m : 𝓢(Vel d, ℂ)) : 𝓢(Vel d, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (χ.lowSchwartz N : Vel d → ℂ) m
    let Q (ψ : ℝ → ℝ) (a b c : 𝓢(Vel d, ℂ)) :=
      let G := SchwartzMap.fourierMultiplierCLM ℂ (a : Vel d → ℂ) g
      let H := SchwartzMap.fourierMultiplierCLM ℂ (b : Vel d → ℂ) h
      let T := SchwartzMap.fourierMultiplierCLM ℂ (c : Vel d → ℂ) f
      signedWeakCollision K ψ (fun v => (G v).re) (fun v => (H v).re) T
    (∑ p ∈ M, ∑ l ∈ M.filter (fun l => l + 5 ≤ p),
              Q (φa p) (χ.blockSchwartz p) (χ.blockSchwartz l) (withLow (wide p))) +
        (∑ l ∈ M.filter (fun l => 5 ≤ l),
          Q φ (χ.lowSchwartz (l - 5)) (χ.blockSchwartz l) (withLow (wide l))) +
        (∑ p ∈ M, Q φ (χ.blockSchwartz p) (∑ l ∈ S p, χ.blockSchwartz l)
          (∑ m ∈ U p, χ.blockSchwartz m)) +
        (∑ p ∈ M, ∑ m ∈ M.filter (fun m => m + 10 < p),
          Q (φa p) (χ.blockSchwartz p) (withLow (wide p)) (χ.blockSchwartz m))

set_option maxHeartbeats 400000 in
/-- At a finite frequency truncation the four grouped Fourier sums converge,
as the angular cutoff is removed, to the corresponding signed collision
forms. Both the full and annular kinetic symbols are represented by their
radial velocity profiles. -/
theorem tendsto_fourierInteractionPartialSum_grouped_angularTruncation
    (χ : Besov.Cutoff (Vel d)) (heven : ∀ x, χ (-x) = χ x)
    {K : CollisionKernel d} (hK : HasFiniteMomentumTransfer K)
    (hfwd : NonCutoff.IsForwardSupported K)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ)
    (φ : ℝ → ℝ) (φa : ℕ → ℝ → ℝ)
    (hφ : Measurable φ) (hφa : ∀ p, Measurable (φa p))
    (hi : Integrable (fun z : Vel d => φ ‖z‖))
    (hia : ∀ p, Integrable (fun z : Vel d => φa p ‖z‖))
    (hm : Integrable (fun z : Vel d => φ ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)))
    (hma : ∀ p, Integrable (fun z : Vel d => φa p ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)))
    (g h f : 𝓢(Vel d, ℂ)) (hg : ∀ v, (g v).im = 0)
    (hh : ∀ v, (h v).im = 0) (hf : ∀ v, (f v).im = 0)
    (N : ℕ) :
    let F := 𝓕 (fun v : Vel d => (φ ‖v‖ : ℂ))
    ∀ (_ha : ∀ p, 𝓕 (fun v : Vel d => (φa p ‖v‖ : ℂ)) = separatedKineticSymbol ρ p F),
    Tendsto (fun ε => fourierInteractionPartialSum χ (K.angularTruncation ε) ρ F
      (𝓕 (g : Vel d → ℂ)) (𝓕 (h : Vel d → ℂ)) (𝓕 (f : Vel d → ℂ)) N) (𝓝[>] 0)
      (𝓝 (groupedWeakCollisionSum χ K φ φa g h f N)) := by
  intro F ha
  unfold groupedWeakCollisionSum
  let M := Finset.range (N + 1)
  let S (p : ℕ) := M.filter (fun l => l < p + 5 ∧ p < l + 5)
  let U (p : ℕ) := M.filter (fun m => p ≤ m + 10 ∧ m ≤ p + 10)
  let wide (p : ℕ) : 𝓢(Vel d, ℂ) := χ.lowSchwartz (p + 2) - χ.lowSchwartz (p - 4)
  let withLow (m : 𝓢(Vel d, ℂ)) : 𝓢(Vel d, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (χ.lowSchwartz N : Vel d → ℂ) m
  let Q (ψ : ℝ → ℝ) (a b c : 𝓢(Vel d, ℂ)) :=
    let G := SchwartzMap.fourierMultiplierCLM ℂ (a : Vel d → ℂ) g
    let H := SchwartzMap.fourierMultiplierCLM ℂ (b : Vel d → ℂ) h
    let T := SchwartzMap.fourierMultiplierCLM ℂ (c : Vel d → ℂ) f
    signedWeakCollision K ψ (fun v => (G v).re) (fun v => (H v).re) T
  obtain ⟨hreL, hreB⟩ := conjSymmetric_cutoff_symbols χ heven
  have hreS (V : Finset ℕ) (ξ : Vel d) :
      (∑ l ∈ V, χ.blockSchwartz l) (-ξ) = star ((∑ l ∈ V, χ.blockSchwartz l) ξ) := by
    simp only [Complex.star_def] at hreB ⊢
    simp only [sum_apply, hreB, map_sum]
  have hreW (p : ℕ) (ξ : Vel d) : wide p (-ξ) = star (wide p ξ) := by
    simp only [Complex.star_def] at hreL ⊢
    simp only [wide, sub_apply, hreL, map_sub]
  have hval (p : ℕ) (v : Vel d) :
      withLow (wide p) v = ((χ.low N v * separatedOutputCutoff χ p v : ℝ) : ℂ) := by
    dsimp only [withLow]
    rw [SchwartzMap.smulLeftCLM_apply_apply (χ.lowSchwartz N).hasTemperateGrowth]
    simp only [wide, sub_apply, Besov.Cutoff.lowSchwartz_apply, separatedOutputCutoff,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
  have hreLW (p : ℕ) (ξ : Vel d) :
      withLow (wide p) (-ξ) = star (withLow (wide p) ξ) := by
    simp only [Complex.star_def] at hreW hreL ⊢
    simp only [withLow, SchwartzMap.smulLeftCLM_apply_apply (χ.lowSchwartz N).hasTemperateGrowth,
      smul_eq_mul, hreL, hreW, map_mul]
  let I (ψ : ℝ → ℝ) (a b c : 𝓢(Vel d, ℂ)) (ε : ℝ) :=
    ∫ x, fourierCollisionDensity (K.angularTruncation ε)
      (𝓕 (fun z : Vel d => (ψ ‖z‖ : ℂ)))
      (fun ξ => a ξ * 𝓕 (g : Vel d → ℂ) ξ)
      (fun ξ => b ξ * 𝓕 (h : Vel d → ℂ) ξ)
      (fun ξ => c ξ * 𝓕 (f : Vel d → ℂ) ξ) x
        ∂(volume.prod ((sphereMeasure d).prod volume))
  have hlim {ψ : ℝ → ℝ} (hψ : Measurable ψ)
      (hψi : Integrable (fun z : Vel d => ψ ‖z‖))
      (hψm : Integrable (fun z : Vel d => ψ ‖z‖ *
        ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)))
      (a b c : 𝓢(Vel d, ℂ)) (h₁ : ∀ ξ, a (-ξ) = star (a ξ))
      (h₂ : ∀ ξ, b (-ξ) = star (b ξ)) (h₃ : ∀ ξ, c (-ξ) = star (c ξ)) :
      Tendsto (I ψ a b c) (𝓝[>] 0) (𝓝 (Q ψ a b c)) :=
    tendsto_integral_projected_fourierCollisionDensity_angularTruncation hK hψ hψi hψm
      g h f a b c hg hh hf h₁ h₂ h₃
  have h₁ := tendsto_finsetSum M fun p _ =>
    tendsto_finsetSum (M.filter (fun l => l + 5 ≤ p)) fun l _ =>
      hlim (hφa p) (hia p) (hma p) _ _ _ (hreB p) (hreB l) (hreLW p)
  have h₂ := tendsto_finsetSum (M.filter (fun l => 5 ≤ l)) fun l _ =>
    hlim hφ hi hm _ _ _ (hreL (l - 5)) (hreB l) (hreLW l)
  have h₃ := tendsto_finsetSum M fun p _ =>
    hlim hφ hi hm _ _ _ (hreB p) (hreS (S p)) (hreS (U p))
  have h₄ := tendsto_finsetSum M fun p _ =>
    tendsto_finsetSum (M.filter (fun m => m + 10 < p)) fun m _ =>
      hlim (hφa p) (hia p) (hma p) _ _ _ (hreB p) (hreLW p) (hreB m)
  refine (((h₁.add h₂).add h₃).add h₄).congr' ?_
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
  have hI := integrable_fourierCollisionDensity hK' hb
    (FourierL2.continuous_fourier_of_integrable (hi.ofReal (𝕜 := ℂ))).measurable
    (FourierL2.continuous_fourier_of_integrable g.integrable).measurable
    (FourierL2.continuous_fourier_of_integrable h.integrable).measurable
    (FourierL2.continuous_fourier_of_integrable f.integrable).measurable hhi hfi
    (integral_nonneg fun _ => norm_nonneg _) (FourierL2.norm_fourier_le _)
    (FourierL2.norm_fourier_le (g : Vel d → ℂ))
  symm
  have he := fourierInteractionPartialSum_eq_grouped χ heven K' (hfwd.angularTruncation ε)
    hρ F (𝓕 (g : Vel d → ℂ)) (𝓕 (h : Vel d → ℂ)) (𝓕 (f : Vel d → ℂ)) hI N
  dsimp only at he
  simpa only [Pi.add_apply, Finset.sum_apply, I, ha, hval, Besov.Cutoff.lowSchwartz_apply,
    Besov.Cutoff.blockSchwartz_apply, sum_apply, Complex.ofReal_sum, M, S, U] using he

/-- The grouped signed weak forms reconstruct the full kinetic block as
the finite frequency truncation is removed. -/
theorem tendsto_groupedWeakCollisionSum
    (χ : Besov.Cutoff (Vel d)) (heven : ∀ x, χ (-x) = χ x)
    {K : CollisionKernel d} (hK : HasFiniteMomentumTransfer K)
    (hfwd : NonCutoff.IsForwardSupported K)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ)
    (φ : ℝ → ℝ) (φa : ℕ → ℝ → ℝ)
    (hφ : Measurable φ) (hφa : ∀ p, Measurable (φa p))
    (hi : Integrable (fun z : Vel d => φ ‖z‖))
    (hia : ∀ p, Integrable (fun z : Vel d => φa p ‖z‖))
    (hm : Integrable (fun z : Vel d => φ ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)))
    (hma : ∀ p, Integrable (fun z : Vel d => φa p ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)))
    (ha : ∀ p, 𝓕 (fun v : Vel d => (φa p ‖v‖ : ℂ)) =
      separatedKineticSymbol ρ p (𝓕 (fun v : Vel d => (φ ‖v‖ : ℂ))))
    (g h f : 𝓢(Vel d, ℂ)) (hg : ∀ v, (g v).im = 0)
    (hh : ∀ v, (h v).im = 0) (hf : ∀ v, (f v).im = 0) :
    Tendsto (groupedWeakCollisionSum χ K φ φa g h f) atTop
      (𝓝 (signedWeakCollision K φ (fun v => (g v).re) (fun v => (h v).re) f)) := by
  obtain ⟨S, hS, hlim⟩ := tendsto_signed_fourierInteractionPartialSum_angular_first
    χ heven hK hfwd hρ hφ hi hm g h f hg hh hf
  have he (n : ℕ) : S n = groupedWeakCollisionSum χ K φ φa g h f n :=
    tendsto_nhds_unique (hS n)
      (tendsto_fourierInteractionPartialSum_grouped_angularTruncation χ heven hK hfwd hρ
        φ φa hφ hφa hi hia hm hma g h f hg hh hf n ha)
  exact hlim.congr he

end KineticTheory.Boltzmann

namespace KineticTheory.Boltzmann.NonCutoff

/-- The angular remainder is integrable for a measurable radial factor with two moments. -/
theorem integrable_radial_remainderWeight_of_moments
    {K : CollisionKernel 3} (hK : HasFiniteMomentumTransfer K) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hi₁ : Integrable (fun z : Vel 3 => φ ‖z‖ * ‖z‖))
    (hi₂ : Integrable (fun z : Vel 3 => φ ‖z‖ * ‖z‖ ^ 2)) :
    Integrable (fun z : Vel 3 => φ ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)) := by
  obtain ⟨C, hC, hb⟩ := hK.angularKernel.remainderWeight_le
  refine ((hi₁.norm.add hi₂.norm).const_mul C).mono' ((hφ.comp measurable_norm).mul
    ((measurable_const.add measurable_norm.inv).mul
      (measurable_remainderWeight K.angularKernel measurable_const hK.measurable_ang))
        |>.aestronglyMeasurable) ?_
  refine ae_of_all _ fun z => ?_
  have hw : 0 ≤ remainderWeight K.angularKernel z := remainderWeight_nonneg _ _
  have hb' : remainderWeight K.angularKernel z ≤ C * ‖z‖ ^ 2 := by
    simpa only [CollisionKernel.angularKernel_kin, one_mul] using hb z
  have ha : (1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z ≤ C * (‖z‖ + ‖z‖ ^ 2) := by
    refine (mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq ?_
    by_cases hz : z = 0
    · simp [hz]
    · have hzn := (norm_pos_iff.mpr hz).ne'
      field_simp
      ring
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (by positivity) hw)]
  refine (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans_eq ?_
  simp only [Pi.add_apply, norm_mul, Real.norm_of_nonneg (norm_nonneg z),
    Real.norm_of_nonneg (sq_nonneg ‖z‖)]
  ring

/-- Radial Schwartz factors have the first two moments needed for the angular limit. -/
theorem integrable_radial_schwartz_remainderWeight
    {K : CollisionKernel 3} (hK : HasFiniteMomentumTransfer K) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (P : 𝓢(Vel 3, ℂ)) (hP : ∀ z, (φ ‖z‖ : ℂ) = P z) :
    Integrable (fun z : Vel 3 => φ ‖z‖ *
      ((1 + ‖z‖⁻¹) * remainderWeight K.angularKernel z)) := by
  have hmoment (n : ℕ) : Integrable (fun z : Vel 3 => φ ‖z‖ * ‖z‖ ^ n) := by
    apply (integrable_norm_iff (((hφ.comp measurable_norm).mul
      (measurable_norm.pow_const n)).aestronglyMeasurable)).mp
    refine (P.integrable_pow_mul volume n).congr (ae_of_all _ fun z => ?_)
    have hr : ‖P z‖ = ‖φ ‖z‖‖ := by rw [← hP, Complex.norm_real]
    change ‖z‖ ^ n * ‖P z‖ = ‖φ ‖z‖ * ‖z‖ ^ n‖
    rw [hr, norm_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) n), mul_comm]
  exact integrable_radial_remainderWeight_of_moments hK hφ
    (by simpa only [pow_one] using hmoment 1) (hmoment 2)

end KineticTheory.Boltzmann.NonCutoff
