import PDEResLib.KineticTheory.Boltzmann.NonCutoff.BobylevFormula.Basic
import PDEResLib.KineticTheory.Boltzmann.WeakForm
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierCharacter
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable

set_option synthInstance.maxSize 512

/-!
# Bobylev's formula for an integrable kinetic factor

For a collision kernel `B(z, σ) = Φ(|z|) b(⟪ẑ, σ⟫)` whose kinetic factor `z ↦ Φ(|z|)` is integrable
(e.g. the dyadic pieces `Φ_k` of `|z|^γ`), the Fourier transform of `Q(g, h)` is

  `⟨Q(g, h), e_ξ⟩ = ∫_σ b(⟪ξ̂, σ⟫) ∫_{η⋆} [Φ̂(η⋆ − ξ⁻) − Φ̂(η⋆)] ĝ(η⋆) ĥ(ξ − η⋆) dη⋆ dσ`,

`e_ξ(v) = e^{−2πi⟪v, ξ⟫}`, `ξ⁻ = (ξ − |ξ|σ)/2`, `Φ̂ = 𝓕(Φ(|·|))`; tested against `f`,

  `⟨Q(g, h), f⟩ = ∫_ξ conj(f̂(ξ)) ∫_σ b(⟪ξ̂, σ⟫) ∫_{η⋆} [Φ̂(η⋆ − ξ⁻) − Φ̂(η⋆)] ĝ(η⋆) ĥ(ξ − η⋆)`,

the left side being the weak form with test function `conj f`, i.e. `∫ Q(g, h) conj(f)`, which is
`⟨𝓕Q(g, h), 𝓕f⟩` by Plancherel. This is formula (2.2) of L.-B. He, *Sharp bounds for Boltzmann and
Landau collision operators*, Ann. Sci. ÉNS 51 (2018), stated there without proof ("We recall that
the Bobylev's formula of the operator can be stated as …"), with Mathlib's normalisation of `𝓕`.

## Main statements

* `Cutoff.weakCollision_fourierChar_eq_integral_fourier_kin`: the formula at a fixed frequency;
* `Cutoff.weakCollision_conj_eq_integral_fourier_kin`: He (2.2), tested against `f`; its
  measure-theoretic input is the absolute convergence of the loss term
  (`Cutoff.IsGradCutoff.integrable_B_mul_mul`, via `CollisionKernel.exists_integral_ang_le`);
* `tendsto_integral_angularTruncation_fourier_kin`,
  `tendsto_integral_conj_angularTruncation_fourier_kin`: non-cutoff kernels, as the limit of the
  angular truncations `b 1_{θ > ε}` (the papers' meaning of `Q` without cutoff).

## Hypotheses compared with He (2018)

He uses (2.2) for `Q_k(g, h)` with `Φ_k` smooth, `b` satisfying his (A1)–(A2) (forward-supported,
non-cutoff), and `g, h, f` in weighted Sobolev spaces (decision H-7: `g` measurable, `h, f`
Schwartz). Ours, at a fixed frequency: Grad's cutoff (or, for the limit, finite momentum transfer),
`z ↦ Φ(|z|)` integrable, `g ∈ L¹`, and `h` integrable and continuous with `ĥ ∈ L¹` (true for
Schwartz `h`); no forward support, every dimension `d`. The `ĥ ∈ L¹` hypothesis is what the proof
uses: one of the three factors `g, h, Φ` must be written as a Fourier integral. Tested against
`f`: additionally `b` measurable (He's kernels are) and `f` integrable and continuous with
`f̂ ∈ L¹`; for the non-cutoff limit, `Φ` measurable, `conj f ∈ W^{2,∞}` and the moment hypothesis of
the truncation theorem (finite for `g ∈ L¹_{(γ+2s)⁺}`-type weights, see `Boltzmann/WeakForm`).
He's `Φ_k` is smooth, so `Φ` measurable is weaker than He. Forward support of `b` (He's standing
assumption, needed elsewhere in his proof for the bilinear `Q(g, h)`) is not used here.
-/

open MeasureTheory Metric Filter Topology FourierTransform ComplexConjugate
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- A continuous integrable function with integrable Fourier transform is bounded by `‖ĥ‖_{L¹}`
(Fourier inversion). -/
private theorem norm_le_integral_norm_fourier {h : Vel d → ℝ} (hh : Integrable h)
    (hFh : Integrable (𝓕 (fun v => (h v : ℂ)))) (hhc : Continuous h) (x : Vel d) :
    ‖h x‖ ≤ ∫ ζ, ‖𝓕 (fun v => (h v : ℂ)) ζ‖ := by
  have hinv := congrFun ((show Continuous (fun v => (h v : ℂ)) by fun_prop).fourierInv_fourier_eq
    hh.ofReal hFh) x
  rw [← Complex.norm_real, ← hinv, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp_rw [Circle.norm_smul]

/-- `∫∫ |g(v⋆)| |h(v)| Φ(|v − v⋆|) < ∞` for `g, Φ(|·|) ∈ L¹` and `h` bounded. -/
private theorem integrable_mul_mul_kin {K : CollisionKernel d}
    (hΦ : Integrable (fun z : Vel d => K.kin ‖z‖)) {g h : Vel d → ℝ} (hg : Integrable g)
    (hhc : Continuous h) {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C) :
    Integrable (fun p : Vel d × Vel d => g p.2 * h p.1 * K.kin ‖p.1 - p.2‖)
      ((volume : Measure (Vel d)).prod volume) := by
  have h1 := hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hΦ
  refine (h1.bdd_mul (f := fun p : Vel d × Vel d => h p.1) (c := C)
    (hhc.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p => hC p.1)).congr
    (ae_of_all _ fun p => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  ring

/-- **Bobylev's formula for an integrable kinetic factor**, at a fixed frequency (He 2018, (2.2)
before pairing with `f̂`): under Grad's cutoff, for `z ↦ Φ(|z|)` and `g` integrable and `h`
integrable and continuous with `ĥ ∈ L¹`,
`⟨Q(g, h), e_ξ⟩ = ∫_σ b(⟪ξ̂, σ⟫) ∫_η [Φ̂(η − ξ⁻) − Φ̂(η)] ĝ(η) ĥ(ξ − η) dη dσ`. No forward support,
no measurability of `Φ` or `b`, every dimension. -/
theorem Cutoff.weakCollision_fourierChar_eq_integral_fourier_kin {K : CollisionKernel d}
    (hK : Cutoff.IsGradCutoff K) (hΦ : Integrable (fun z : Vel d => K.kin ‖z‖))
    {g h : Vel d → ℝ} (hg : Integrable g) (hh : Integrable h)
    (hFh : Integrable (𝓕 (fun v => (h v : ℂ)))) (hhc : Continuous h) (ξ : Vel d) :
    Cutoff.weakCollision K g h (fun v => (𝐞 (-⟪v, ξ⟫) : ℂ)) =
      ∫ σ : sphere (0 : Vel d) 1, K.ang (⟪ξ, σ⟫ / ‖ξ‖) •
        (∫ η : Vel d, (𝓕 (fun z : Vel d => (K.kin ‖z‖ : ℂ)) (η - postVelStar ξ 0 σ) -
            𝓕 (fun z : Vel d => (K.kin ‖z‖ : ℂ)) η) *
          𝓕 (fun v => (g v : ℂ)) η * 𝓕 (fun v => (h v : ℂ)) (ξ - η)) ∂(sphereMeasure d) := by
  have hgh := integrable_mul_mul_kin hΦ hg hhc (norm_le_integral_norm_fourier hh hFh hhc)
  rw [Cutoff.weakCollision_fourierChar_eq_integral_sphere hK hgh]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only
  congr 1
  have hint : ∀ a b : Vel d, Integrable (fun p : Vel d × Vel d =>
      ((g p.2 * h p.1 * K.kin ‖p.1 - p.2‖ : ℝ) : ℂ) * (𝐞 (-(⟪p.1, a⟫ + ⟪p.2, b⟫)) : ℂ))
      ((volume : Measure (Vel d)).prod volume) := fun a b =>
    (hgh.ofReal (𝕜 := ℂ)).mul_bdd (g := fun p : Vel d × Vel d =>
      (𝐞 (-(⟪p.1, a⟫ + ⟪p.2, b⟫)) : ℂ)) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p => (Circle.norm_coe _).le)
  have key : ∀ a b : Vel d, ∫ p : Vel d × Vel d,
      ((g p.2 * h p.1 * K.kin ‖p.1 - p.2‖ : ℝ) : ℂ) * (𝐞 (-(⟪p.1, a⟫ + ⟪p.2, b⟫)) : ℂ)
      ∂((volume : Measure (Vel d)).prod volume) =
      ∫ η : Vel d, 𝓕 (fun v => (g v : ℂ)) η * 𝓕 (fun v => (h v : ℂ)) (a + b - η) *
        𝓕 (fun z : Vel d => (K.kin ‖z‖ : ℂ)) (η - b) := fun a b =>
    Eq.trans (integral_congr_ae (ae_of_all _ fun p => by push_cast; ring))
      (PDEResLib.integral_prod_fourierChar_mul_mul_mul_sub (g := fun v => (g v : ℂ))
        (h := fun v => (h v : ℂ)) (k := fun z : Vel d => (K.kin ‖z‖ : ℂ)) hg.ofReal hh.ofReal hFh
        (by fun_prop) hΦ.ofReal a b)
  have hη : ∀ b : Vel d, Integrable (fun η : Vel d => 𝓕 (fun v => (g v : ℂ)) η *
      𝓕 (fun v => (h v : ℂ)) (ξ - η) * 𝓕 (fun z : Vel d => (K.kin ‖z‖ : ℂ)) (η - b)) :=
    fun b => by
      have hcg : Continuous (𝓕 (fun v => (g v : ℂ))) := VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg.ofReal
      have hck : Continuous (𝓕 (fun z : Vel d => (K.kin ‖z‖ : ℂ))) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hΦ.ofReal
      refine ((hFh.comp_sub_left ξ).bdd_mul (f := fun η => 𝓕 (fun v => (g v : ℂ)) η *
        𝓕 (fun z : Vel d => (K.kin ‖z‖ : ℂ)) (η - b))
        (c := (∫ v, ‖(g v : ℂ)‖) * ∫ v : Vel d, ‖(K.kin ‖v‖ : ℂ)‖)
        (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun η => ?_)).congr
        (ae_of_all _ fun η => by simp only; ring)
      rw [norm_mul]
      exact mul_le_mul (FourierL2.norm_fourier_le _ _) (FourierL2.norm_fourier_le _ _)
        (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  have hsplit : ∀ p : Vel d × Vel d, ((g p.2 * h p.1 * K.kin ‖p.1 - p.2‖ : ℝ) : ℂ) *
      ((𝐞 (-(⟪p.1, postVel ξ 0 σ⟫ + ⟪p.2, postVelStar ξ 0 σ⟫)) : ℂ) - 𝐞 (-⟪p.1, ξ⟫)) =
      ((g p.2 * h p.1 * K.kin ‖p.1 - p.2‖ : ℝ) : ℂ) *
        (𝐞 (-(⟪p.1, postVel ξ 0 σ⟫ + ⟪p.2, postVelStar ξ 0 σ⟫)) : ℂ) -
      ((g p.2 * h p.1 * K.kin ‖p.1 - p.2‖ : ℝ) : ℂ) * (𝐞 (-(⟪p.1, ξ⟫ + ⟪p.2, 0⟫)) : ℂ) :=
    fun p => by rw [inner_zero_right, add_zero, mul_sub]
  have hξ : postVel ξ 0 σ + postVelStar ξ 0 σ = ξ := by
    rw [postVel_add_postVelStar, add_zero]
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_sub (hint _ _) (hint _ _), key, key, hξ,
    add_zero, ← integral_sub (hη _) ((hη 0).congr (ae_of_all _ fun η => by simp only))]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [sub_zero]
  ring

/-! ### Pairing with a test function -/

/-- `∫ b(⟪ẑ, σ⟫) dσ` is bounded uniformly in `z`: it is the same constant for every `z ≠ 0`
(rotation invariance) and `b(0)|S^{d−1}|` at `z = 0`. -/
theorem CollisionKernel.exists_integral_ang_le (K : CollisionKernel d) :
    ∃ C, ∀ z : Vel d, ∫ σ : sphere (0 : Vel d) 1, K.ang (⟪z, σ⟫ / ‖z‖) ∂(sphereMeasure d) ≤ C := by
  have h0 : ∫ σ : sphere (0 : Vel d) 1, K.ang (⟪(0 : Vel d), σ⟫ / ‖(0 : Vel d)‖)
      ∂(sphereMeasure d) = (sphereMeasure d).real Set.univ * K.ang 0 := by
    simp [integral_const, smul_eq_mul]
  have hnn : 0 ≤ (sphereMeasure d).real Set.univ * K.ang 0 :=
    mul_nonneg measureReal_nonneg (K.ang_nonneg 0)
  by_cases h : ∃ z₀ : Vel d, z₀ ≠ 0
  · obtain ⟨z₀, hz₀⟩ := h
    refine ⟨(∫ σ : sphere (0 : Vel d) 1, K.ang (⟪z₀, σ⟫ / ‖z₀‖) ∂(sphereMeasure d)) +
      (sphereMeasure d).real Set.univ * K.ang 0, fun z => ?_⟩
    rcases eq_or_ne z 0 with rfl | hz
    · rw [h0]
      exact le_add_of_nonneg_left (integral_nonneg fun _ => K.ang_nonneg _)
    · refine le_add_of_le_of_nonneg (le_of_eq ?_) hnn
      simp only [inner_div_norm_eq_inner_inv_smul]
      exact PDEResLib.integral_toSphere_comp_inner_of_norm_eq
        ((norm_smul_inv_norm (𝕜 := ℝ) hz).trans (norm_smul_inv_norm (𝕜 := ℝ) hz₀).symm) K.ang
  · simp only [not_exists, not_not] at h
    refine ⟨(sphereMeasure d).real Set.univ * K.ang 0, fun z => ?_⟩
    rw [h z, h0]

/-- The loss-term integrand `B(v − v⋆, σ) g(v⋆) h(v)` is integrable on `ℝᵈ × ℝᵈ × S^{d−1}` under
Grad's cutoff, for `b` measurable and `∫∫ |g(v⋆)| |h(v)| Φ(|v − v⋆|) < ∞`. -/
theorem Cutoff.IsGradCutoff.integrable_B_mul_mul {K : CollisionKernel d}
    (hK : Cutoff.IsGradCutoff K) (hb : Measurable K.ang)
    (hΦ : AEStronglyMeasurable (fun z : Vel d => K.kin ‖z‖)) {g h : Vel d → ℝ}
    (hg : AEStronglyMeasurable g) (hh : AEStronglyMeasurable h)
    (hgh : Integrable (fun p : Vel d × Vel d => g p.2 * h p.1 * K.kin ‖p.1 - p.2‖)
      ((volume : Measure (Vel d)).prod volume)) :
    Integrable (fun q : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
      K.B (q.1.1 - q.1.2) q.2 * g q.1.2 * h q.1.1)
      (((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)) := by
  obtain ⟨C, hC⟩ := K.exists_integral_ang_le
  have hmeas : AEStronglyMeasurable (fun q : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
      K.B (q.1.1 - q.1.2) q.2 * g q.1.2 * h q.1.1)
      (((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)) := by
    have hk := (hΦ.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub volume volume)).comp_fst (ν := sphereMeasure d)
    have ha : Measurable fun q : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
        K.ang (⟪q.1.1 - q.1.2, (q.2 : Vel d)⟫ / ‖q.1.1 - q.1.2‖) :=
      hb.comp (by fun_prop)
    exact ((hk.mul ha.aestronglyMeasurable).mul (hg.comp_snd.comp_fst)).mul hh.comp_fst.comp_fst
  refine (integrable_prod_iff hmeas).2 ⟨ae_of_all _ fun p => ?_, ?_⟩
  · refine ((hK.integrable_ang (p.1 - p.2)).const_mul
      (K.kin ‖p.1 - p.2‖ * g p.2 * h p.1)).congr (ae_of_all _ fun σ => ?_)
    simp only [CollisionKernel.B]
    ring
  · refine ((hgh.norm.mul_const C)).mono' hmeas.norm.integral_prod_right'
      (ae_of_all _ fun p => ?_)
    have heq : ∫ σ : sphere (0 : Vel d) 1, ‖K.B (p.1 - p.2) σ * g p.2 * h p.1‖ ∂(sphereMeasure d)
        = ‖g p.2 * h p.1 * K.kin ‖p.1 - p.2‖‖ * ∫ σ : sphere (0 : Vel d) 1,
          K.ang (⟪p.1 - p.2, σ⟫ / ‖p.1 - p.2‖) ∂(sphereMeasure d) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [CollisionKernel.B, norm_mul, Real.norm_of_nonneg (K.kin_nonneg _),
        Real.norm_of_nonneg (K.ang_nonneg _)]
      ring
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

/-- If `F` is integrable, then `fun x => conj (F x)` is integrable. -/
private theorem integrable_conj {F : Vel d → ℂ} (hF : Integrable F) :
    Integrable (fun x => conj (F x)) :=
  hF.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hF.1)
    (ae_of_all _ fun x => by simp)

/-- Fourier inversion, conjugated: `conj f(w) = ∫ conj(f̂(ξ)) e^{−2πi⟪w, ξ⟫} dξ`. -/
private theorem conj_eq_integral_conj_fourier {f : Vel d → ℂ} (hf : Integrable f)
    (hFf : Integrable (𝓕 f)) (hfc : Continuous f) (w : Vel d) :
    conj (f w) = ∫ ξ, conj (𝓕 f ξ) * (𝐞 (-⟪w, ξ⟫) : ℂ) := by
  rw [← congrFun (hfc.fourierInv_fourier_eq hf hFf) w, Real.fourierInv_eq, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, real_inner_comm w ξ]
  ring

/-- A cutoff collision pairing against a Fourier-invertible test is the
integral of its Fourier-character pairings. The only collision-side
condition is absolute integrability of the cutoff loss factor. -/
theorem Cutoff.weakCollision_conj_eq_integral_weakCollision_fourierChar
    (K : CollisionKernel d) (g h : Vel d → ℝ)
    (hWig : Integrable
      (fun q : (Vel d × Vel d) × sphere (0 : Vel d) 1 =>
        K.B (q.1.1 - q.1.2) q.2 * g q.1.2 * h q.1.1)
      (((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)))
    {f : Vel d → ℂ} (hf : Integrable f) (hFf : Integrable (𝓕 f)) (hfc : Continuous f) :
    Cutoff.weakCollision K g h (fun v => conj (f v)) =
      ∫ ξ : Vel d, conj (𝓕 f ξ) *
        Cutoff.weakCollision K g h (fun v => (𝐞 (-⟪v, ξ⟫) : ℂ)) := by
  set μ : Measure ((Vel d × Vel d) × sphere (0 : Vel d) 1) :=
    ((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d) with hμ
  set W : (Vel d × Vel d) × sphere (0 : Vel d) 1 → ℝ := fun q =>
    K.B (q.1.1 - q.1.2) q.2 * g q.1.2 * h q.1.1 with hW
  set D : ((Vel d × Vel d) × sphere (0 : Vel d) 1) × Vel d → ℂ := fun r =>
    (𝐞 (-⟪postVel r.1.1.1 r.1.1.2 r.1.2, r.2⟫) : ℂ) - 𝐞 (-⟪r.1.1.1, r.2⟫) with hD
  have hDc : Continuous D := by
    simp only [hD]
    fun_prop
  have hDb : ∀ r, ‖D r‖ ≤ 2 := fun r => (norm_sub_le _ _).trans
    (by rw [Circle.norm_coe, Circle.norm_coe]; norm_num)
  have hWi : Integrable W μ := hWig
  have hcf := integrable_conj hFf
  set H : (Vel d × Vel d) × sphere (0 : Vel d) 1 → Vel d → ℂ := fun q ξ =>
    W q • (conj (𝓕 f ξ) * D (q, ξ)) with hH
  have hHi : Integrable (Function.uncurry H) (μ.prod volume) := by
    refine ((hWi.smul_prod hcf).mul_bdd (g := D) hDc.aestronglyMeasurable
      (ae_of_all _ hDb)).congr (ae_of_all _ fun r => ?_)
    simp only [hH, Function.uncurry, smul_mul_assoc]
  have hq : ∀ q : (Vel d × Vel d) × sphere (0 : Vel d) 1,
      W q • (conj (f (postVel q.1.1 q.1.2 q.2)) - conj (f q.1.1)) = ∫ ξ, H q ξ := by
    intro q
    rw [conj_eq_integral_conj_fourier hf hFf hfc, conj_eq_integral_conj_fourier hf hFf hfc,
      ← integral_sub, ← integral_smul]
    · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [hH, hD, mul_sub]
    all_goals
      refine hcf.mul_bdd ?_ (ae_of_all _ fun ξ => (Circle.norm_coe _).le)
      exact Continuous.aestronglyMeasurable (by fun_prop)
  have hξ : ∀ ξ, ∫ q, H q ξ ∂μ =
      conj (𝓕 f ξ) * Cutoff.weakCollision K g h (fun v => (𝐞 (-⟪v, ξ⟫) : ℂ)) := fun ξ => by
    have hWD : Integrable (fun q => W q • D (q, ξ)) μ :=
      hWi.smul_bdd 2 (hDc.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun q => hDb _)
    calc ∫ q, H q ξ ∂μ = conj (𝓕 f ξ) * ∫ q, W q • D (q, ξ) ∂μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun q => ?_)
          simp only [hH, mul_smul_comm]
      _ = _ := by
          rw [← integral_integral_integral_eq_integral_prod hWD]
          rfl
  have hWF : Integrable (fun q => W q • (conj (f (postVel q.1.1 q.1.2 q.2)) - conj (f q.1.1))) μ :=
    hHi.integral_prod_left.congr (ae_of_all _ fun q => (hq q).symm)
  calc Cutoff.weakCollision K g h (fun v => conj (f v))
      = ∫ q, W q • (conj (f (postVel q.1.1 q.1.2 q.2)) - conj (f q.1.1)) ∂μ := by
        rw [← integral_integral_integral_eq_integral_prod hWF]
        rfl
    _ = ∫ q, (∫ ξ, H q ξ) ∂μ := integral_congr_ae (ae_of_all _ hq)
    _ = _ := by
        rw [integral_integral_swap hHi]
        simp only [hξ]

/-- **He's form of Bobylev's formula** (L.-B. He 2018, (2.2)): under Grad's cutoff with `b`
measurable, for `z ↦ Φ(|z|)` and `g` integrable, `h` and the test function `f` integrable and
continuous with integrable Fourier transforms,
`⟨Q(g, h), f⟩ = ∫_ξ conj(f̂(ξ)) ∫_σ b(⟪ξ̂, σ⟫) ∫_η [Φ̂(η − ξ⁻) − Φ̂(η)] ĝ(η) ĥ(ξ − η)`, where the
left side is the weak form with test function `conj f` (`= ∫ Q(g, h) conj f = ⟨𝓕Q, 𝓕f⟩`).
He assumes `h, f` Schwartz (decision H-7); ours is weaker. -/
theorem Cutoff.weakCollision_conj_eq_integral_fourier_kin {K : CollisionKernel d}
    (hK : Cutoff.IsGradCutoff K) (hb : Measurable K.ang)
    (hΦ : Integrable (fun z : Vel d => K.kin ‖z‖)) {g h : Vel d → ℝ} (hg : Integrable g)
    (hh : Integrable h) (hFh : Integrable (𝓕 (fun v => (h v : ℂ)))) (hhc : Continuous h)
    {f : Vel d → ℂ} (hf : Integrable f) (hFf : Integrable (𝓕 f)) (hfc : Continuous f) :
    Cutoff.weakCollision K g h (fun v => conj (f v)) =
      ∫ ξ : Vel d, conj (𝓕 f ξ) * ∫ σ : sphere (0 : Vel d) 1, K.ang (⟪ξ, σ⟫ / ‖ξ‖) •
        (∫ η : Vel d, (𝓕 (fun z : Vel d => (K.kin ‖z‖ : ℂ)) (η - postVelStar ξ 0 σ) -
            𝓕 (fun z : Vel d => (K.kin ‖z‖ : ℂ)) η) *
          𝓕 (fun v => (g v : ℂ)) η * 𝓕 (fun v => (h v : ℂ)) (ξ - η)) ∂(sphereMeasure d) := by
  rw [Cutoff.weakCollision_conj_eq_integral_weakCollision_fourierChar K g h
    (hK.integrable_B_mul_mul hb hΦ.1 hg.1 hhc.aestronglyMeasurable
      (integrable_mul_mul_kin hΦ hg hhc (norm_le_integral_norm_fourier hh hFh hhc))) hf hFf hfc]
  simp only [Cutoff.weakCollision_fourierChar_eq_integral_fourier_kin hK hΦ hg hh hFh hhc]

/-! ### Non-cutoff kernels -/

section NonCutoff

variable {K : CollisionKernel d} {g h : Vel d → ℝ}

/-- **He's form of Bobylev's formula without cutoff**, at a fixed frequency, as the limit of the
angular truncations `b 1_{θ > ε}`: under finite momentum transfer (ADVW (10)), `Φ` measurable with
`z ↦ Φ(|z|)` integrable, the hypotheses on `g, h` of the cutoff formula and the moment hypothesis of
the truncation theorem `tendsto_weakCollision_angularTruncation`. -/
theorem tendsto_integral_angularTruncation_fourier_kin (hK : HasFiniteMomentumTransfer K)
    (hk : Measurable K.kin) (hΦ : Integrable (fun z : Vel d => K.kin ‖z‖)) (hg : Integrable g)
    (hh : Integrable h) (hFh : Integrable (𝓕 (fun v => (h v : ℂ)))) (hhc : Continuous h)
    (hgh : Integrable (fun p : Vel d × Vel d =>
      g p.2 * h p.1 * ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2)))) (ξ : Vel d) :
    Tendsto (fun ε => ∫ σ : sphere (0 : Vel d) 1, (K.angularTruncation ε).ang (⟪ξ, σ⟫ / ‖ξ‖) •
        (∫ η : Vel d, (𝓕 (fun z : Vel d => (K.kin ‖z‖ : ℂ)) (η - postVelStar ξ 0 σ) -
            𝓕 (fun z : Vel d => (K.kin ‖z‖ : ℂ)) η) *
          𝓕 (fun v => (g v : ℂ)) η * 𝓕 (fun v => (h v : ℂ)) (ξ - η)) ∂(sphereMeasure d))
      (𝓝[>] 0) (𝓝 (weakCollision K g h (fun v => (𝐞 (-⟪v, ξ⟫) : ℂ)))) := by
  refine (tendsto_weakCollision_angularTruncation hK hk hg.aemeasurable hh.aemeasurable
    (PDEResLib.differentiable_fourierChar_neg_inner ξ) (fun v => (Circle.norm_coe _).le)
    (PDEResLib.norm_fderiv_fourierChar_neg_inner_le ξ)
    (PDEResLib.lipschitzWith_fderiv_fourierChar_neg_inner ξ) hgh).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact Cutoff.weakCollision_fourierChar_eq_integral_fourier_kin
    (K.isGradCutoff_angularTruncation hK hε) hΦ hg hh hFh hhc ξ

/-- **He (2018), (2.2), without cutoff**: tested against `f ∈ W^{2,∞} ∩ L¹` with `f̂ ∈ L¹`
(e.g. Schwartz), the right-hand sides of the angular truncations converge to the
non-cutoff weak form `⟨Q(g, h), f⟩ = weakCollision K g h (conj f)`. -/
theorem tendsto_integral_conj_angularTruncation_fourier_kin (hK : HasFiniteMomentumTransfer K)
    (hk : Measurable K.kin) (hΦ : Integrable (fun z : Vel d => K.kin ‖z‖)) (hg : Integrable g)
    (hh : Integrable h) (hFh : Integrable (𝓕 (fun v => (h v : ℂ)))) (hhc : Continuous h)
    (hgh : Integrable (fun p : Vel d × Vel d =>
      g p.2 * h p.1 * ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2))))
    {f : Vel d → ℂ} (hf : Integrable f) (hFf : Integrable (𝓕 f)) {C₀ C₁ : ℝ} {L : NNReal}
    (hfd : Differentiable ℝ (fun v => conj (f v))) (hf₀ : ∀ v, ‖conj (f v)‖ ≤ C₀)
    (hf₁ : ∀ v, ‖fderiv ℝ (fun v => conj (f v)) v‖ ≤ C₁)
    (hf₂ : LipschitzWith L (fderiv ℝ (fun v => conj (f v)))) :
    Tendsto (fun ε => ∫ ξ : Vel d, conj (𝓕 f ξ) * ∫ σ : sphere (0 : Vel d) 1,
        (K.angularTruncation ε).ang (⟪ξ, σ⟫ / ‖ξ‖) •
        (∫ η : Vel d, (𝓕 (fun z : Vel d => (K.kin ‖z‖ : ℂ)) (η - postVelStar ξ 0 σ) -
            𝓕 (fun z : Vel d => (K.kin ‖z‖ : ℂ)) η) *
          𝓕 (fun v => (g v : ℂ)) η * 𝓕 (fun v => (h v : ℂ)) (ξ - η)) ∂(sphereMeasure d))
      (𝓝[>] 0) (𝓝 (weakCollision K g h (fun v => conj (f v)))) := by
  have hfc : Continuous f := by
    have := hfd.continuous.star
    simpa only [Pi.star_def, starRingEnd_apply, star_star] using this
  refine (tendsto_weakCollision_angularTruncation hK hk hg.aemeasurable hh.aemeasurable
    hfd hf₀ hf₁ hf₂ hgh).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact Cutoff.weakCollision_conj_eq_integral_fourier_kin (K.isGradCutoff_angularTruncation hK hε)
    (K.measurable_angularTruncation_ang hK.measurable_ang ε) hΦ hg hh hFh hhc hf hFf hfc

end NonCutoff

end KineticTheory.Boltzmann
