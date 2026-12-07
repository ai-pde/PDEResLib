import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.GrazingCancellation

/-!
# Proposition 4.2 of AMSY: the singular part `Λ₁`

AMSY, Proposition 4.2: with `b₁ = b 1_{θ > ε}`, `Φ₁ = Φ χ`, `Φ₂ = Φ (1 - χ)` and `χ = 1` on
`[δ, δ⁻¹]`,

  `⟨L(µ)_{Φ₂,b₁} h - µ^{-1/2} Q⁻_{Φ₁,b₁}(µ, µ^{1/2} h), h⟩ ≤ -(c/2) ‖b₁‖ ‖⟨v⟩^{γ/2} h‖²`

once `δ^γ < (c/2C) ε^{2γ}`. In the Dirichlet-form realization,
`-⟨L(µ)_{Φ₂,b₁} h, h⟩ = ¼ ∫ Δ² dµ_{Φ₂b₁}` and
`⟨µ^{-1/2} Q⁻_{Φ₁,b₁}(µ, µ^{1/2} h), h⟩ = ∫ µ⋆ h² dµ_{Φ₁b₁}`.

The proof follows the paper. The Dirichlet form of `Φ₂ b₁` splits (pre/post and label symmetry)
into the loss `∫ µ⋆ h²`, the term `⟨µ^{-1/2} Q⁻(µ^{1/2} h, µ), h⟩` and the two gain terms; together
with the loss of `Φ₁ b₁` the losses give `∫ (Φ b₁ ∗ µ) h² ≥ c ‖b₁‖ ‖⟨v⟩^{γ/2} h‖²` ((4.11)). The
three remaining terms are bounded as in (4.9)–(4.10) — the paper treats one of them and leaves "the
other two to the reader"; all three are written out here — by `Φ₂ ≤ 4 δ^γ ⟨v⟩^{2γ} ⟨v⋆⟩^{2γ}` and
the Gaussian decay `µ⋆^{1/2} µ(w)^{1/2} ≲ e^{-|v⋆|²/8} e^{-t²|v|²/64}` whenever
`|w - v⋆| ≥ t |v - v⋆|`, with `t = ε/π`.

## Deviation from the paper (recorded in the design note)

The paper's `b₁` is supported in `|sin θ| ≥ ε`; the library's is `b 1_{θ > ε}`, which keeps the
backward angles `θ` near `π`. There the term `⟨µ^{-1/2} Q⁺(µ^{1/2} h, µ), h⟩` (with `v′` close to
`v⋆`) is of loss type and carries no small factor. It is bounded by `C m_π ‖⟨v⟩^{γ/2} h‖²`, where
`m_π = ‖b 1_{θ > π/2}‖` does not depend on `ε` or `δ`; Theorem 4.1 absorbs it, since
`‖b₁‖ ≳ ε^{-2s} → ∞`. The term vanishes for kernels supported in `θ ≤ π/2`.

## Main results

* `cutoffAngularMass`, `backwardAngularMass`: `‖b₁‖_{L¹_θ}` and `m_π`.
* `exists_cutoff_dissipation`: Proposition 4.2, with the explicit error terms.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel 3 => Real.sqrt (stdMaxwellian 3 v)

/-! ### Angular masses -/

/-- The angular mass `∫_0^π sin θ A(cos θ) dθ` of an angular function `A`. -/
def angularMass (A : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin θ) * ENNReal.ofReal (A (Real.cos θ))

/-- `‖b₁‖_{L¹_θ}` for `b₁ = b 1_{θ > ε}`. -/
def cutoffAngularMass (K : CollisionKernel 3) (ε : ℝ) : ℝ≥0∞ :=
  angularMass (K.angularTruncation ε).ang

/-- The backward part `b 1_{θ > π/2}` of the angular kernel. -/
def backwardAngular (K : CollisionKernel 3) (t : ℝ) : ℝ :=
  if t < 0 then K.ang t else 0

/-- `m_π = ‖b 1_{θ > π/2}‖_{L¹_θ}`. -/
def backwardAngularMass (K : CollisionKernel 3) : ℝ≥0∞ :=
  angularMass (backwardAngular K)

/-- If `K.ang` is measurable, then `(K.angularTruncation ε).ang` is measurable. -/
theorem measurable_angularTruncation_ang {K : CollisionKernel 3} (hb : Measurable K.ang)
    (ε : ℝ) : Measurable (K.angularTruncation ε).ang := by
  change Measurable fun t => Boltzmann.angularTruncation (fun _ t => K.ang t) ε 0 t
  unfold Boltzmann.angularTruncation
  exact Measurable.ite (measurableSet_lt measurable_const Real.continuous_arccos.measurable) hb
    measurable_const

/-- If `K.ang` is measurable, then `backwardAngular K` is measurable. -/
theorem measurable_backwardAngular {K : CollisionKernel 3} (hb : Measurable K.ang) :
    Measurable (backwardAngular K) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) hb measurable_const

/-- `(K.angularTruncation ε).ang t` is nonnegative. -/
theorem angularTruncation_ang_nonneg (K : CollisionKernel 3) (ε t : ℝ) :
    0 ≤ (K.angularTruncation ε).ang t :=
  (K.angularTruncation ε).ang_nonneg t

/-- `backwardAngular K t` is nonnegative. -/
theorem backwardAngular_nonneg (K : CollisionKernel 3) (t : ℝ) : 0 ≤ backwardAngular K t := by
  unfold backwardAngular; split_ifs
  exacts [K.ang_nonneg t, le_rfl]

/-- The angular integral in any direction is `|S¹|` times the angular mass. -/
theorem lintegral_sphere_eq_angularMass {A : ℝ → ℝ} (hA : Measurable A) {e : Vel 3}
    (he : ‖e‖ = 1) :
    ∫⁻ σ : sphere (0 : Vel 3) 1, ENNReal.ofReal (A ⟪e, (σ : Vel 3)⟫) ∂sphereMeasure 3 =
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1)) * angularMass A := by
  have h := PDEResLib.lintegral_toSphere_comp_inner (E := Vel 3) (by simp) he hA.ennreal_ofReal
  rw [finrank_euclideanSpace_fin] at h
  change ∫⁻ σ : sphere (0 : Vel 3) 1, _ ∂(volume : Measure (Vel 3)).toSphere = _
  rw [h]
  congr 1
  refine lintegral_congr fun θ => ?_
  rw [show (3 : ℕ) - 2 = 1 from rfl, pow_one]

/-- Integrals of `A(cos θ) H(v, v⋆)` against `dv dv⋆ dσ`. -/
theorem lintegral_angular_mul_fst {A : ℝ → ℝ} (hA : Measurable A)
    {H : Vel 3 × Vel 3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x : Z, ENNReal.ofReal (A (⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖)) * H x.1
        ∂((volume.prod volume).prod (sphereMeasure 3)) =
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1)) * angularMass A *
        ∫⁻ y, H y ∂(volume.prod volume) := by
  have hm : Measurable fun x : Z =>
      ENNReal.ofReal (A (⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖)) * H x.1 :=
    (hA.comp (by fun_prop)).ennreal_ofReal.mul (hH.comp measurable_fst)
  rw [lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul _ hH]
  have hset : MeasurableSet {p : Vel 3 × Vel 3 | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hp : ∀ᵐ p : Vel 3 × Vel 3 ∂(volume.prod volume), p.1 ≠ p.2 := by
    rw [Measure.ae_prod_iff_ae_ae hset]
    exact ae_of_all _ fun v => by
      filter_upwards [(volume : Measure (Vel 3)).ae_ne v] with w hw
      exact Ne.symm hw
  refine lintegral_congr_ae ?_
  filter_upwards [hp] with y hy
  have he : ‖‖y.1 - y.2‖⁻¹ • (y.1 - y.2)‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hy)
  have hmσ : Measurable fun σ : sphere (0 : Vel 3) 1 =>
      ENNReal.ofReal (A (⟪y.1 - y.2, (σ : Vel 3)⟫ / ‖y.1 - y.2‖)) :=
    (hA.comp (by fun_prop)).ennreal_ofReal
  rw [lintegral_mul_const _ hmσ]
  congr 1
  simp only [inner_div_norm_eq_inner_inv_smul]
  exact lintegral_sphere_eq_angularMass hA he

/-- If `HasAngularTailBound K s C` and `ε ∈ Ioc 0 Real.pi`, then `cutoffAngularMass K ε` is
bounded above by `C * ENNReal.ofReal (ε ^ (-2 * s))`. -/
theorem cutoffAngularMass_le {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) {ε : ℝ} (hε : ε ∈ Ioc 0 Real.pi) :
    cutoffAngularMass K ε ≤ C * ENNReal.ofReal (ε ^ (-2 * s)) := by
  refine le_trans ?_ (h.lintegral_Ioc_le ε hε)
  unfold cutoffAngularMass angularMass
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun θ => ?_
  by_cases hθ : θ ∈ Ioo 0 Real.pi
  · rw [indicator_of_mem hθ]
    simp only [CollisionKernel.angularTruncation, Boltzmann.angularTruncation,
      Real.arccos_cos hθ.1.le hθ.2.le]
    split_ifs with hεθ
    · rw [indicator_of_mem (show θ ∈ Ioc ε Real.pi from ⟨hεθ, hθ.2.le⟩),
        show (3 : ℕ) - 2 = 1 from rfl, pow_one,
        ← ENNReal.ofReal_mul (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)]
    · simp
  · rw [indicator_of_notMem hθ]; exact zero_le

/-- If `HasAngularTailBound K s C`, then `backwardAngularMass K` is bounded above by `C *
ENNReal.ofReal ((Real.pi / 2) ^ (-2 * s))`. -/
theorem backwardAngularMass_le {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) :
    backwardAngularMass K ≤ C * ENNReal.ofReal ((Real.pi / 2) ^ (-2 * s)) := by
  refine le_trans ?_ (h.lintegral_Ioc_le (Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩)
  unfold backwardAngularMass angularMass
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun θ => ?_
  by_cases hθ : θ ∈ Ioo 0 Real.pi
  · rw [indicator_of_mem hθ]
    simp only [backwardAngular]
    split_ifs with hc
    · have hθ2 : Real.pi / 2 < θ := by
        by_contra hle
        exact (not_lt.2 (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], not_lt.1 hle⟩)) hc
      rw [indicator_of_mem (show θ ∈ Ioc (Real.pi / 2) Real.pi from ⟨hθ2, hθ.2.le⟩),
        show (3 : ℕ) - 2 = 1 from rfl, pow_one,
        ← ENNReal.ofReal_mul (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)]
    · simp
  · rw [indicator_of_notMem hθ]; exact zero_le

/-! ### Pointwise bounds -/

/-- Local notation for `(2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2)`. -/
local notation "c₀" => (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2)

/-- The Gaussian weight `⟨v⟩² e^{-|v|²/8}` collecting the `v⋆`-dependence of the error terms. -/
def cutoffGaussianWeight (v : Vel 3) : ℝ :=
  bracket v ^ 2 * Real.exp (-(‖v‖ ^ 2 / 8))

/-- `cutoffGaussianWeight v` is nonnegative. -/
theorem cutoffGaussianWeight_nonneg (v : Vel 3) : 0 ≤ cutoffGaussianWeight v := by
  unfold cutoffGaussianWeight; positivity

/-- `cutoffGaussianWeight` is measurable. -/
theorem measurable_cutoffGaussianWeight : Measurable cutoffGaussianWeight := by
  unfold cutoffGaussianWeight
  have := continuous_bracket (E := Vel 3)
  fun_prop

/-- `∫⁻ v : Vel 3, ENNReal.ofReal (cutoffGaussianWeight v)` is finite. -/
theorem lintegral_cutoffGaussianWeight_ne_top :
    ∫⁻ v : Vel 3, ENNReal.ofReal (cutoffGaussianWeight v) ≠ ⊤ := by
  obtain ⟨C, hC, hb⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le (E := Vel 3)
    0 2 0 (by simp) (ρ := 1 / 8) (by norm_num)
  refine ne_top_of_le_ne_top (by finiteness : C * ENNReal.ofReal (bracket (0 : Vel 3) ^ (0 + 2 : ℝ))
    ≠ ⊤) ((le_of_eq (lintegral_congr fun v => ?_)).trans (hb 0))
  congr 1
  simp only [cutoffGaussianWeight, Real.rpow_zero, one_mul, mul_one, add_zero]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring_nf

/-- `|v - v⋆|^γ ≤ 2 ⟨v⟩^γ ⟨v⋆⟩^γ` for `0 ≤ γ ≤ 1`. -/
theorem norm_sub_rpow_le_two_mul_bracket {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (v vs : Vel 3) :
    ‖v - vs‖ ^ γ ≤ 2 * (bracket v ^ γ * bracket vs ^ γ) := by
  have hbv := one_le_bracket v
  have hbs := one_le_bracket vs
  have h1 : ‖v - vs‖ ≤ 2 * (bracket v * bracket vs) := by
    have := norm_sub_le v vs
    nlinarith [norm_le_bracket v, norm_le_bracket vs, mul_nonneg (sub_nonneg.2 hbv)
      (sub_nonneg.2 hbs)]
  calc ‖v - vs‖ ^ γ ≤ (2 * (bracket v * bracket vs)) ^ γ :=
        Real.rpow_le_rpow (norm_nonneg _) h1 hγ
    _ = 2 ^ γ * (bracket v ^ γ * bracket vs ^ γ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ 2 * (bracket v ^ γ * bracket vs ^ γ) := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ').trans_eq (Real.rpow_one 2)

/-- **The tail kinetic factor**: if `χ = 1` on `[δ, δ⁻¹]`, then
`Φ₂ = |u|^γ (1 - χ(|u|)) ≤ 4 δ^γ ⟨v⟩^{2γ} ⟨v⋆⟩^{2γ}` (AMSY, proof of Prop 4.2). -/
theorem tail_kin_le {γ δ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hδ : 0 < δ) {χ : SpeedCutoff}
    (hχ : ∀ r, δ ≤ r → r ≤ δ⁻¹ → χ r = 1) (v vs : Vel 3) :
    ‖v - vs‖ ^ γ * (1 - χ ‖v - vs‖) ≤
      4 * δ ^ γ * ((bracket v ^ γ) ^ 2 * (bracket vs ^ γ) ^ 2) := by
  set r := ‖v - vs‖
  have hr : 0 ≤ r := norm_nonneg _
  have h01 : 0 ≤ 1 - χ r := χ.one_sub_nonneg r
  have h1 : 1 - χ r ≤ 1 := by linarith [χ.nonneg r]
  have hbv : 1 ≤ bracket v ^ γ := Real.one_le_rpow (one_le_bracket v) hγ
  have hbs : 1 ≤ bracket vs ^ γ := Real.one_le_rpow (one_le_bracket vs) hγ
  have hB := norm_sub_rpow_le_two_mul_bracket hγ hγ' v vs
  have hδγ : 0 < δ ^ γ := Real.rpow_pos_of_pos hδ γ
  have hrγ : 0 ≤ r ^ γ := Real.rpow_nonneg hr γ
  by_cases hlo : r < δ
  · have : 1 ≤ (bracket v ^ γ) ^ 2 * (bracket vs ^ γ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hbv) (one_le_pow₀ hbs)
    calc r ^ γ * (1 - χ r) ≤ δ ^ γ * 1 :=
          mul_le_mul (Real.rpow_le_rpow hr hlo.le hγ) h1 h01 hδγ.le
      _ ≤ _ := by nlinarith
  by_cases hhi : r ≤ δ⁻¹
  · rw [hχ r (not_lt.1 hlo) hhi, sub_self, mul_zero]; positivity
  · push Not at hhi
    have hδr : 1 ≤ δ * r := by
      have := mul_lt_mul_of_pos_left hhi hδ
      rw [mul_inv_cancel₀ hδ.ne'] at this; linarith
    have hδrγ : 1 ≤ (δ * r) ^ γ := Real.one_le_rpow hδr hγ
    calc r ^ γ * (1 - χ r) ≤ r ^ γ := mul_le_of_le_one_right hrγ h1
      _ ≤ r ^ γ * (δ * r) ^ γ := le_mul_of_one_le_right hrγ hδrγ
      _ = δ ^ γ * (r ^ γ) ^ 2 := by rw [Real.mul_rpow hδ.le hr]; ring
      _ ≤ δ ^ γ * (2 * (bracket v ^ γ * bracket vs ^ γ)) ^ 2 := by gcongr
      _ = _ := by ring

/-- **Gaussian decay off the diagonal**: if `t |v - v⋆| ≤ |w - v⋆|` with `0 ≤ t ≤ 1`, then
`µ⋆^{1/2} µ(w)^{1/2} ≤ (2π)^{-3/2} e^{-|v⋆|²/8} e^{-t²|v|²/64}` (AMSY, proof of Prop 4.2). -/
theorem sqrt_stdMaxwellian_mul_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {v vs w : Vel 3}
    (hw : t * ‖v - vs‖ ≤ ‖w - vs‖) :
    Real.sqrt (stdMaxwellian 3 vs) * Real.sqrt (stdMaxwellian 3 w) ≤
      c₀ * (Real.exp (-(‖vs‖ ^ 2 / 8)) * Real.exp (-(t ^ 2 * ‖v‖ ^ 2 / 64))) := by
  have hc₀ : 0 ≤ c₀ := by positivity
  have hq : (Real.sqrt (stdMaxwellian 3 vs) * Real.sqrt (stdMaxwellian 3 w)) ^ 2 =
      c₀ ^ 2 * (Real.exp (-‖vs‖ ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2)) := by
    rw [mul_pow, Real.sq_sqrt (stdMaxwellian_pos vs).le, Real.sq_sqrt (stdMaxwellian_pos w).le,
      stdMaxwellian_def, stdMaxwellian_def]
    push_cast
    ring
  have h1 : t * ‖v‖ ≤ ‖w‖ + 2 * ‖vs‖ := by
    have a := norm_sub_norm_le v vs
    have b := norm_sub_le w vs
    nlinarith [norm_nonneg vs, norm_nonneg (v - vs)]
  have h2 : (t * ‖v‖) ^ 2 ≤ (‖w‖ + 2 * ‖vs‖) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [← sq_le_sq₀ (by positivity) (by positivity), hq, mul_pow c₀]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hR : Real.exp (-(‖vs‖ ^ 2 / 8)) ^ 2 * Real.exp (-(t ^ 2 * ‖v‖ ^ 2 / 64)) ^ 2 =
      Real.exp (-(‖vs‖ ^ 2 / 4) + -(t ^ 2 * ‖v‖ ^ 2 / 32)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [mul_pow, hR, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [sq_nonneg (‖w‖ - 2 * ‖vs‖)]

/-- `⟨v⟩^{2γ} e^{-t²|v|²/64} ≤ 64 t^{-2γ}` for `0 < t ≤ 1`, `0 ≤ γ ≤ 1`. -/
theorem sq_bracket_rpow_mul_exp_le {γ t : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (ht : 0 < t)
    (ht1 : t ≤ 1) (v : Vel 3) :
    (bracket v ^ γ) ^ 2 * Real.exp (-(t ^ 2 * ‖v‖ ^ 2 / 64)) ≤ 64 * t ^ (-2 * γ) := by
  set x := t ^ 2 * ‖v‖ ^ 2
  have hx : 0 ≤ x := by positivity
  set y := t * bracket v
  have hy : 0 ≤ y := mul_nonneg ht.le (bracket_pos v).le
  have hyγ : y ^ γ ≤ max 1 y := by
    rcases le_total y 1 with h | h
    · exact (Real.rpow_le_one hy h hγ).trans (le_max_left _ _)
    · exact ((Real.rpow_le_rpow_of_exponent_le h hγ').trans_eq (Real.rpow_one y)).trans
        (le_max_right _ _)
  have hy2 : y ^ 2 ≤ 1 + x := by
    simp only [y, x, mul_pow, bracket_sq]
    nlinarith [pow_le_one₀ ht.le ht1 (n := 2)]
  have h1 : (t ^ γ) ^ 2 * (bracket v ^ γ) ^ 2 ≤ 1 + x := by
    rw [← mul_pow, ← Real.mul_rpow ht.le (bracket_pos v).le]
    calc (y ^ γ) ^ 2 ≤ (max 1 y) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hy _) hyγ 2
      _ ≤ 1 + x := by
        rcases le_total y 1 with h | h
        · rw [max_eq_left h]; linarith
        · rw [max_eq_right h]; exact hy2
  have h2 : (1 + x) * Real.exp (-(x / 64)) ≤ 64 := by
    have := Real.add_one_le_exp (x / 64)
    have he : Real.exp (x / 64) * Real.exp (-(x / 64)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-(x / 64))]
  have ht2 : t ^ (-2 * γ) * (t ^ γ) ^ 2 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    norm_num
    rw [show -(2 * γ) + γ * 2 = 0 by ring, Real.rpow_zero]
  have htn : 0 ≤ t ^ (-2 * γ) := Real.rpow_nonneg ht.le _
  calc (bracket v ^ γ) ^ 2 * Real.exp (-(x / 64))
      = t ^ (-2 * γ) * ((t ^ γ) ^ 2 * (bracket v ^ γ) ^ 2) * Real.exp (-(x / 64)) := by
        rw [← mul_assoc, ht2, one_mul]
    _ ≤ t ^ (-2 * γ) * (1 + x) * Real.exp (-(x / 64)) := by gcongr
    _ ≤ t ^ (-2 * γ) * 64 := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 htn
    _ = 64 * t ^ (-2 * γ) := mul_comm _ _

/-- If `γ ≤ 1`, then `(bracket v ^ γ) ^ 2` is bounded above by `bracket v ^ 2`. -/
theorem rpow_sq_le_sq_bracket {γ : ℝ} (hγ' : γ ≤ 1) (v : Vel 3) :
    (bracket v ^ γ) ^ 2 ≤ bracket v ^ 2 :=
  pow_le_pow_left₀ (Real.rpow_nonneg (bracket_pos v).le _)
    ((Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) hγ').trans_eq (Real.rpow_one _)) 2

/-- **The main error bound** (AMSY (4.9)–(4.10)): off the diagonal in the sense
`t |v - v⋆| ≤ |w - v⋆|`,
`Φ₂ µ⋆^{1/2} µ(w)^{1/2} ≤ 256 (2π)^{-3/2} δ^γ t^{-2γ} ⟨v⋆⟩² e^{-|v⋆|²/8}`. -/
theorem tail_mul_sqrt_le {γ δ t : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hδ : 0 < δ)
    {χ : SpeedCutoff} (hχ : ∀ r, δ ≤ r → r ≤ δ⁻¹ → χ r = 1) (ht : 0 < t) (ht1 : t ≤ 1)
    {v vs w : Vel 3} (hw : t * ‖v - vs‖ ≤ ‖w - vs‖) :
    ‖v - vs‖ ^ γ * (1 - χ ‖v - vs‖) *
        (Real.sqrt (stdMaxwellian 3 vs) * Real.sqrt (stdMaxwellian 3 w)) ≤
      256 * c₀ * δ ^ γ * t ^ (-2 * γ) * cutoffGaussianWeight vs := by
  have hK := tail_kin_le hγ hγ' hδ hχ v vs
  have hG := sqrt_stdMaxwellian_mul_le ht.le ht1 hw
  have hE := sq_bracket_rpow_mul_exp_le hγ hγ' ht ht1 v
  have hS := rpow_sq_le_sq_bracket hγ' vs
  have hc₀ : 0 ≤ c₀ := by positivity
  have hδγ : 0 ≤ δ ^ γ := (Real.rpow_pos_of_pos hδ γ).le
  have hΦ : 0 ≤ ‖v - vs‖ ^ γ * (1 - χ ‖v - vs‖) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (χ.one_sub_nonneg _)
  set ev := Real.exp (-(t ^ 2 * ‖v‖ ^ 2 / 64))
  set es := Real.exp (-(‖vs‖ ^ 2 / 8))
  calc _ ≤ (4 * δ ^ γ * ((bracket v ^ γ) ^ 2 * (bracket vs ^ γ) ^ 2)) * (c₀ * (es * ev)) :=
        mul_le_mul hK hG (by positivity) (by positivity)
    _ = 4 * δ ^ γ * c₀ * ((bracket v ^ γ) ^ 2 * ev) * ((bracket vs ^ γ) ^ 2 * es) := by ring
    _ ≤ 4 * δ ^ γ * c₀ * (64 * t ^ (-2 * γ)) * (bracket vs ^ 2 * es) := by gcongr
    _ = _ := by unfold cutoffGaussianWeight; ring

/-- **The backward error bound**: `Φ₂ µ⋆^{1/2} µ(w)^{1/2} ≤ 2 (2π)^{-3/2} ⟨v⟩^γ ⟨v⋆⟩² e^{-|v⋆|²/8}`
for any `w`. -/
theorem tail_mul_sqrt_le_backward {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (χ : SpeedCutoff)
    (v vs w : Vel 3) :
    ‖v - vs‖ ^ γ * (1 - χ ‖v - vs‖) *
        (Real.sqrt (stdMaxwellian 3 vs) * Real.sqrt (stdMaxwellian 3 w)) ≤
      2 * c₀ * bracket v ^ γ * cutoffGaussianWeight vs := by
  have hG := sqrt_stdMaxwellian_mul_le le_rfl zero_le_one (v := v) (vs := vs) (w := w)
    (by simp)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
    neg_zero, Real.exp_zero, mul_one] at hG
  have hB := norm_sub_rpow_le_two_mul_bracket hγ hγ' v vs
  have hc₀ : 0 ≤ c₀ := by positivity
  have hbs : bracket vs ^ γ ≤ bracket vs ^ 2 :=
    ((Real.rpow_le_rpow_of_exponent_le (one_le_bracket vs) hγ').trans_eq
      (Real.rpow_one _)).trans (by nlinarith [one_le_bracket vs])
  have h01 : 1 - χ ‖v - vs‖ ≤ 1 := by linarith [χ.nonneg ‖v - vs‖]
  have hr := Real.rpow_nonneg (norm_nonneg (v - vs)) γ
  calc _ ≤ ‖v - vs‖ ^ γ * (c₀ * Real.exp (-(‖vs‖ ^ 2 / 8))) :=
        mul_le_mul (mul_le_of_le_one_right hr h01) hG (by positivity) hr
    _ ≤ 2 * (bracket v ^ γ * bracket vs ^ γ) * (c₀ * Real.exp (-(‖vs‖ ^ 2 / 8))) := by gcongr
    _ ≤ 2 * (bracket v ^ γ * bracket vs ^ 2) * (c₀ * Real.exp (-(‖vs‖ ^ 2 / 8))) := by
        have := Real.rpow_nonneg (bracket_pos v).le γ
        gcongr
    _ = _ := by unfold cutoffGaussianWeight; ring

/-! ### The splitting of the tail Dirichlet form -/

section Split

variable {J : CollisionKernel 3} (hk : Measurable J.kin) (hb : Measurable J.ang)
include hk hb

omit hk hb in
/-- If `J.kin` is measurable and `J.ang` is measurable, then `exchangeParticleLabels` pushes
`J.collisionMeasure` forward to `J.collisionMeasure`. -/
private theorem measurePreserving_exchange (hk : Measurable J.kin) (hb : Measurable J.ang) :
    MeasurePreserving exchangeParticleLabels J.collisionMeasure J.collisionMeasure := by
  apply measurePreserving_exchangeParticleLabels_withDensity
  · exact (J.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  · rintro ⟨⟨v, w⟩, σ⟩
    change ENNReal.ofReal (J.B (w - v) (-(σ : Vel 3))) = ENNReal.ofReal (J.B (v - w) σ)
    rw [show w - v = -(v - w) by abel]
    simp only [CollisionKernel.B, norm_neg, inner_neg_left, inner_neg_right, neg_neg]

omit hk hb in
/-- `∫ |T| ≤ ∫ m F²` when `|T| ≤ m |F| |G|` and a symmetry exchanges `∫ m G²` and `∫ m F²`. -/
private theorem lintegral_enorm_le_of_symm {μ : Measure Z} {T m F G : Z → ℝ}
    (hm : Measurable m) (hF : Measurable F) (hm0 : ∀ x, 0 ≤ m x)
    (hpt : ∀ x, |T x| ≤ m x * (|F x| * |G x|))
    (hsymm : ∫⁻ x, ENNReal.ofReal (m x * G x ^ 2) ∂μ = ∫⁻ x, ENNReal.ofReal (m x * F x ^ 2) ∂μ) :
    ∫⁻ x, ‖T x‖ₑ ∂μ ≤ ∫⁻ x, ENNReal.ofReal (m x * F x ^ 2) ∂μ := by
  have hpt' (x : Z) : ‖T x‖ₑ ≤ ENNReal.ofReal (2⁻¹ : ℝ) * ENNReal.ofReal (m x * F x ^ 2) +
      ENNReal.ofReal (2⁻¹ : ℝ) * ENNReal.ofReal (m x * G x ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add
        (mul_nonneg (by norm_num) (mul_nonneg (hm0 x) (sq_nonneg _)))
        (mul_nonneg (by norm_num) (mul_nonneg (hm0 x) (sq_nonneg _)))]
    refine ENNReal.ofReal_le_ofReal ((hpt x).trans ?_)
    have h := two_mul_le_add_sq |F x| |G x|
    rw [sq_abs, sq_abs] at h
    nlinarith [hm0 x]
  refine (lintegral_mono hpt').trans ?_
  rw [lintegral_add_left (by
      exact ENNReal.measurable_ofReal.const_mul _ |>.comp (hm.mul (hF.pow_const 2))),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    hsymm, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The term `⟨µ^{-1/2} Q⁻(µ^{1/2} h, µ), h⟩`: `∫ |a b| ≤ ∫ µ⋆^{1/2} µ^{1/2} h²`. -/
theorem lintegral_enorm_mul_swap_le {f : Vel 3 → ℝ} (hf : Measurable f) :
    ∫⁻ x, ‖perturbationTest f (collisionPair x).1 *
        perturbationTest f (collisionPair x).1.swap‖ₑ ∂J.collisionMeasure ≤
      ∫⁻ x, ENNReal.ofReal (q x.1.2 * q x.1.1 * f x.1.1 ^ 2) ∂J.collisionMeasure := by
  have hq : Measurable q := continuous_maxwellian.measurable.sqrt
  have hm : Measurable fun x : Z => q x.1.2 * q x.1.1 :=
    (hq.comp (measurable_snd.comp measurable_fst)).mul
      (hq.comp (measurable_fst.comp measurable_fst))
  have hF : Measurable fun x : Z => f x.1.1 := hf.comp (measurable_fst.comp measurable_fst)
  refine lintegral_enorm_le_of_symm (G := fun x => f x.1.2) hm hF
    (fun x => by positivity) (fun x => le_of_eq ?_) ?_
  · simp only [perturbationTest, collisionPair, Prod.fst_swap, Prod.snd_swap, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  · have he := measurePreserving_exchange hk hb
    have hH : Measurable fun x : Z => ENNReal.ofReal (q x.1.2 * q x.1.1 * f x.1.1 ^ 2) :=
      (hm.mul (hF.pow_const 2)).ennreal_ofReal
    rw [← he.lintegral_comp hH]
    refine lintegral_congr fun x => ?_
    rw [show (exchangeParticleLabels x).1 = x.1.swap from rfl]
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring_nf

/-- The gain term `⟨µ^{-1/2} Q⁺(µ, µ^{1/2} h), h⟩` ((4.9)): `∫ |a c| ≤ ∫ µ⋆^{1/2} µ′⋆^{1/2} h²`. -/
theorem lintegral_enorm_mul_post_le {f : Vel 3 → ℝ} (hf : Measurable f) :
    ∫⁻ x, ‖perturbationTest f (collisionPair x).1 *
        perturbationTest f (collisionPair x).2‖ₑ ∂J.collisionMeasure ≤
      ∫⁻ x, ENNReal.ofReal (q x.1.2 * q (collisionPair x).2.2 * f x.1.1 ^ 2)
        ∂J.collisionMeasure := by
  have hq : Measurable q := continuous_maxwellian.measurable.sqrt
  have hP := (continuous_collisionPair (d := 3)).measurable
  refine lintegral_enorm_le_of_symm (G := fun x => f (collisionPair x).2.1)
    ((hq.comp (measurable_snd.comp measurable_fst)).mul (hq.comp (measurable_snd.comp
      (measurable_snd.comp hP)))) (by fun_prop) (fun x => by positivity) (fun x => le_of_eq ?_) ?_
  · simp only [perturbationTest, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    change _ = q x.1.2 * q (collisionPair x).2.2 * _
    simp only [collisionPair]
    ring
  · have hF : Measurable fun p : (Vel 3 × Vel 3) × (Vel 3 × Vel 3) =>
        ENNReal.ofReal (q p.2.2 * q p.1.2 * f p.1.1 ^ 2) :=
      (((hq.comp (measurable_snd.comp measurable_snd)).mul (hq.comp (measurable_snd.comp
        measurable_fst))).mul
          ((hf.comp (measurable_fst.comp measurable_fst)).pow_const 2)).ennreal_ofReal
    have h := lintegral_collisionPair_swap_eq J hk hb hF
    simp only [Prod.fst_swap, Prod.snd_swap] at h
    refine h.trans (lintegral_congr fun x => ?_)
    simp only [collisionPair]
    ring_nf

/-- The gain term `⟨µ^{-1/2} Q⁺(µ^{1/2} h, µ), h⟩`: `∫ |a e| ≤ ∫ µ⋆^{1/2} µ′^{1/2} h²` (label
exchange, then pre/post exchange). -/
theorem lintegral_enorm_mul_post_swap_le {f : Vel 3 → ℝ} (hf : Measurable f) :
    ∫⁻ x, ‖perturbationTest f (collisionPair x).1 *
        perturbationTest f (collisionPair x).2.swap‖ₑ ∂J.collisionMeasure ≤
      ∫⁻ x, ENNReal.ofReal (q x.1.2 * q (collisionPair x).2.1 * f x.1.1 ^ 2)
        ∂J.collisionMeasure := by
  have hq : Measurable q := continuous_maxwellian.measurable.sqrt
  have hP := (continuous_collisionPair (d := 3)).measurable
  have hm : Measurable fun x : Z => q x.1.2 * q (collisionPair x).2.1 :=
    (hq.comp (measurable_snd.comp measurable_fst)).mul
      (hq.comp (measurable_fst.comp (measurable_snd.comp hP)))
  have hF : Measurable fun x : Z => f x.1.1 := hf.comp (measurable_fst.comp measurable_fst)
  refine lintegral_enorm_le_of_symm (G := fun x => f (collisionPair x).2.2) hm hF
    (fun x => by positivity) (fun x => le_of_eq ?_) ?_
  · simp only [perturbationTest, Prod.fst_swap, Prod.snd_swap, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    change _ = q x.1.2 * q (collisionPair x).2.1 * _
    simp only [collisionPair]
    ring
  · have he := measurePreserving_exchange hk hb
    have hF' : Measurable fun p : (Vel 3 × Vel 3) × (Vel 3 × Vel 3) =>
        ENNReal.ofReal (q p.1.1 * q p.2.2 * f p.2.1 ^ 2) :=
      (((hq.comp (measurable_fst.comp measurable_fst)).mul (hq.comp (measurable_snd.comp
        measurable_snd))).mul ((hf.comp (measurable_fst.comp measurable_snd)).pow_const
          2)).ennreal_ofReal
    have h1 := he.lintegral_comp (hF'.comp hP)
    simp only [Function.comp_apply, collisionPair_exchangeParticleLabels, Prod.fst_swap,
      Prod.snd_swap] at h1
    have h2 := lintegral_collisionPair_swap_eq J hk hb hF'
    simp only [Prod.fst_swap, Prod.snd_swap] at h2
    refine h1.trans (h2.symm.trans (lintegral_congr fun x => ?_))
    simp only [collisionPair]
    ring_nf

/-- **The splitting of the tail Dirichlet form** (pre/post and label symmetry): with
`a = µ⋆^{1/2} h`, `b = µ^{1/2} h⋆`, `c = µ′⋆^{1/2} h′` and `e = µ′^{1/2} h′⋆`,
`∫ a² ≤ ¼ ∫ Δ² + ∫ |a b| + ∫ |a c| + ∫ |a e|`. -/
theorem ofReal_integral_perturbationTest_sq_le {f : Vel 3 → ℝ} (hf : Measurable f)
    (haI : Integrable (fun x => perturbationTest f (collisionPair x).1 ^ 2) J.collisionMeasure) :
    ENNReal.ofReal (∫ x, perturbationTest f (collisionPair x).1 ^ 2 ∂J.collisionMeasure) ≤
      linearizedDirichletForm J f +
        ∫⁻ x, ‖perturbationTest f (collisionPair x).1 *
          perturbationTest f (collisionPair x).1.swap‖ₑ ∂J.collisionMeasure +
        ∫⁻ x, ‖perturbationTest f (collisionPair x).1 *
          perturbationTest f (collisionPair x).2‖ₑ ∂J.collisionMeasure +
        ∫⁻ x, ‖perturbationTest f (collisionPair x).1 *
          perturbationTest f (collisionPair x).2.swap‖ₑ ∂J.collisionMeasure := by
  have hs := linearizedEnergy_split_of_symmetries (map_collisionPair_eq J hk hb)
    (measurePreserving_exchange hk hb) hf haI
  change (linearizedDirichletForm J f).toReal = _ at hs
  have habs (g : Z → ℝ) : ENNReal.ofReal |∫ x, g x ∂J.collisionMeasure| ≤
      ∫⁻ x, ‖g x‖ₑ ∂J.collisionMeasure := by
    rw [← Real.enorm_eq_ofReal_abs]; exact enorm_integral_le_lintegral_enorm _
  set A := ∫ x, perturbationTest f (collisionPair x).1 ^ 2 ∂J.collisionMeasure
  set B := ∫ x, perturbationTest f (collisionPair x).1 *
    perturbationTest f (collisionPair x).1.swap ∂J.collisionMeasure with hB
  set Cc := ∫ x, perturbationTest f (collisionPair x).1 *
    perturbationTest f (collisionPair x).2 ∂J.collisionMeasure with hC
  set E := ∫ x, perturbationTest f (collisionPair x).1 *
    perturbationTest f (collisionPair x).2.swap ∂J.collisionMeasure with hE
  have hA : A ≤ (linearizedDirichletForm J f).toReal + |B| + |Cc| + |E| := by
    rw [hs]; linarith [neg_abs_le B, le_abs_self Cc, le_abs_self E]
  calc ENNReal.ofReal A ≤
        ENNReal.ofReal ((linearizedDirichletForm J f).toReal + |B| + |Cc| + |E|) :=
        ENNReal.ofReal_le_ofReal hA
    _ ≤ ENNReal.ofReal (linearizedDirichletForm J f).toReal + ENNReal.ofReal |B| +
          ENNReal.ofReal |Cc| + ENNReal.ofReal |E| := by
        refine (ENNReal.ofReal_add_le).trans (add_le_add ?_ le_rfl)
        refine (ENNReal.ofReal_add_le).trans (add_le_add ?_ le_rfl)
        exact ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add (add_le_add (add_le_add ENNReal.ofReal_toReal_le (habs _)) (habs _))
          (habs _)

end Split

/-! ### The integrals -/

/-- `∫∫ k a(v) b(v⋆) = k ∫ a ∫ b`. -/
theorem lintegral_prod_ofReal_const_mul {a b : Vel 3 → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ v, 0 ≤ a v) {k : ℝ} (hk : 0 ≤ k) :
    ∫⁻ y : Vel 3 × Vel 3, ENNReal.ofReal (k * (a y.1 * b y.2)) ∂(volume.prod volume) =
      ENNReal.ofReal k * ((∫⁻ v, ENNReal.ofReal (a v)) * ∫⁻ v, ENNReal.ofReal (b v)) := by
  have he (y : Vel 3 × Vel 3) : ENNReal.ofReal (k * (a y.1 * b y.2)) =
      ENNReal.ofReal k * (ENNReal.ofReal (a y.1) * ENNReal.ofReal (b y.2)) := by
    rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_mul (ha0 _)]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_prod_mul ha.ennreal_ofReal.aemeasurable hb.ennreal_ofReal.aemeasurable]

/-- `|v - v⋆|^γ µ⋆ ≤ 2 (2π)^{-3/2} ⟨v⟩^γ ⟨v⋆⟩² e^{-|v⋆|²/8}`. -/
theorem norm_sub_rpow_mul_stdMaxwellian_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (v vs : Vel 3) :
    ‖v - vs‖ ^ γ * stdMaxwellian 3 vs ≤ 2 * c₀ * bracket v ^ γ * cutoffGaussianWeight vs := by
  have hG := sqrt_stdMaxwellian_mul_le le_rfl zero_le_one (v := v) (vs := vs) (w := vs)
    (by simp)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
    neg_zero, Real.exp_zero, mul_one, Real.mul_self_sqrt (stdMaxwellian_pos vs).le] at hG
  have hB := norm_sub_rpow_le_two_mul_bracket hγ hγ' v vs
  have hc₀ : 0 ≤ c₀ := by positivity
  have hbs : bracket vs ^ γ ≤ bracket vs ^ 2 :=
    ((Real.rpow_le_rpow_of_exponent_le (one_le_bracket vs) hγ').trans_eq
      (Real.rpow_one _)).trans (by nlinarith [one_le_bracket vs])
  have hr := Real.rpow_nonneg (norm_nonneg (v - vs)) γ
  have := Real.rpow_nonneg (bracket_pos v).le γ
  calc _ ≤ 2 * (bracket v ^ γ * bracket vs ^ γ) * (c₀ * Real.exp (-(‖vs‖ ^ 2 / 8))) :=
        mul_le_mul hB hG (stdMaxwellian_pos vs).le
          (by have := Real.rpow_nonneg (bracket_pos vs).le γ; positivity)
    _ ≤ 2 * (bracket v ^ γ * bracket vs ^ 2) * (c₀ * Real.exp (-(‖vs‖ ^ 2 / 8))) := by gcongr
    _ = _ := by unfold cutoffGaussianWeight; ring

/-- **The error integrals** (AMSY (4.9)–(4.10) and the backward repair): if, wherever
`b₁(cos θ) ≠ 0`, either `t |v - v⋆| ≤ |w - v⋆|` or `θ > π/2`, then
`∫ Φ₂ b₁ µ⋆^{1/2} µ(w)^{1/2} h² ≲ δ^γ t^{-2γ} ‖b₁‖ ‖h‖² + m_π ‖⟨v⟩^{γ/2} h‖²`. -/
theorem lintegral_tail_sqrt_mul_le {K J : CollisionKernel 3} {γ δ ε t : ℝ} {χ : SpeedCutoff}
    (hb : Measurable K.ang) (hJkm : Measurable J.kin)
    (hJk : ∀ r ≥ 0, J.kin r = r ^ γ * (1 - χ r)) (hJa : J.ang = (K.angularTruncation ε).ang)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hδ : 0 < δ) (hχ : ∀ r, δ ≤ r → r ≤ δ⁻¹ → χ r = 1)
    (ht : 0 < t) (ht1 : t ≤ 1) {w : Z → Vel 3} (hwm : Measurable w)
    (hw : ∀ x : Z,
      (K.angularTruncation ε).ang (⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖) ≠ 0 →
        t * ‖x.1.1 - x.1.2‖ ≤ ‖w x - x.1.2‖ ∨
          ⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖ < 0)
    {f : Vel 3 → ℝ} (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (q x.1.2 * q (w x) * f x.1.1 ^ 2) ∂J.collisionMeasure ≤
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1)) * cutoffAngularMass K ε *
          (ENNReal.ofReal (256 * c₀ * δ ^ γ * t ^ (-2 * γ)) *
            ((∫⁻ v, ENNReal.ofReal (f v ^ 2)) *
              ∫⁻ v, ENNReal.ofReal (cutoffGaussianWeight v))) +
        ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1)) * backwardAngularMass K *
          (ENNReal.ofReal (2 * c₀) *
            (weightedVelocityEnergy γ f * ∫⁻ v, ENNReal.ofReal (cutoffGaussianWeight v))) := by
  set A₁ := (K.angularTruncation ε).ang
  have hA₁ : Measurable A₁ := measurable_angularTruncation_ang hb ε
  have hAπ : Measurable (backwardAngular K) := measurable_backwardAngular hb
  set k₁ : ℝ := 256 * c₀ * δ ^ γ * t ^ (-2 * γ)
  have hk₁ : 0 ≤ k₁ := by positivity
  set k₂ : ℝ := 2 * c₀
  have hk₂ : 0 ≤ k₂ := by positivity
  have hq : Measurable q := continuous_maxwellian.measurable.sqrt
  have hGw := measurable_cutoffGaussianWeight
  have hbr := (continuous_bracket_rpow (E := Vel 3) γ).measurable
  have hf2 : Measurable fun v => f v ^ 2 := hf.pow_const 2
  have hbf : Measurable fun v => bracket v ^ γ * f v ^ 2 := hbr.mul hf2
  set H₁ : Vel 3 × Vel 3 → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (k₁ * (f y.1 ^ 2 * cutoffGaussianWeight y.2))
  set H₂ : Vel 3 × Vel 3 → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (k₂ * ((bracket y.1 ^ γ * f y.1 ^ 2) * cutoffGaussianWeight y.2))
  have hH₁ : Measurable H₁ :=
    (measurable_const.mul ((hf2.comp measurable_fst).mul (hGw.comp measurable_snd))).ennreal_ofReal
  have hH₂ : Measurable H₂ :=
    (measurable_const.mul ((hbf.comp measurable_fst).mul (hGw.comp measurable_snd))).ennreal_ofReal
  have hpt (x : Z) : ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2) *
      ENNReal.ofReal (q x.1.2 * q (w x) * f x.1.1 ^ 2) ≤
      ENNReal.ofReal (A₁ (⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖)) * H₁ x.1 +
        ENNReal.ofReal (backwardAngular K (⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖)) *
          H₂ x.1 := by
    beta_reduce
    set c := ⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖
    set Φ := ‖x.1.1 - x.1.2‖ ^ γ * (1 - χ ‖x.1.1 - x.1.2‖)
    have hB : J.B (x.1.1 - x.1.2) x.2 = A₁ c * Φ := by
      simp only [CollisionKernel.B]; rw [hJk _ (norm_nonneg _), hJa]; ring
    have hA0 : 0 ≤ A₁ c := angularTruncation_ang_nonneg K ε c
    have hΦ : 0 ≤ Φ := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (χ.one_sub_nonneg _)
    have hM0 : 0 ≤ Real.sqrt (stdMaxwellian 3 x.1.2) * Real.sqrt (stdMaxwellian 3 (w x)) := by
      positivity
    have hf0 := sq_nonneg (f x.1.1)
    rw [hB, ← ENNReal.ofReal_mul (mul_nonneg hA0 hΦ)]
    by_cases hA : A₁ c = 0
    · simp [hA]
    rcases hw x hA with hmain | hback
    · have h := tail_mul_sqrt_le hγ hγ' hδ hχ ht ht1 hmain
      refine le_add_right ?_
      rw [← ENNReal.ofReal_mul hA0]
      refine ENNReal.ofReal_le_ofReal ?_
      calc A₁ c * Φ * (Real.sqrt (stdMaxwellian 3 x.1.2) * Real.sqrt (stdMaxwellian 3 (w x)) *
            f x.1.1 ^ 2) = A₁ c * ((Φ * (Real.sqrt (stdMaxwellian 3 x.1.2) *
              Real.sqrt (stdMaxwellian 3 (w x)))) * f x.1.1 ^ 2) := by ring
        _ ≤ A₁ c * ((256 * c₀ * δ ^ γ * t ^ (-2 * γ) * cutoffGaussianWeight x.1.2) *
              f x.1.1 ^ 2) := by gcongr
        _ = _ := by ring
    · have hle : A₁ c ≤ backwardAngular K c := by
        simp only [backwardAngular, A₁, CollisionKernel.angularTruncation,
          Boltzmann.angularTruncation]
        split_ifs
        exacts [le_rfl, K.ang_nonneg c]
      have h := tail_mul_sqrt_le_backward hγ hγ' χ x.1.1 x.1.2 (w x)
      refine le_add_left ?_
      rw [← ENNReal.ofReal_mul (backwardAngular_nonneg K c)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbv := Real.rpow_nonneg (bracket_pos x.1.1).le γ
      have hG0 := cutoffGaussianWeight_nonneg x.1.2
      have hAπ0 := backwardAngular_nonneg K c
      calc A₁ c * Φ * (Real.sqrt (stdMaxwellian 3 x.1.2) * Real.sqrt (stdMaxwellian 3 (w x)) *
            f x.1.1 ^ 2) = A₁ c * ((Φ * (Real.sqrt (stdMaxwellian 3 x.1.2) *
              Real.sqrt (stdMaxwellian 3 (w x)))) * f x.1.1 ^ 2) := by ring
        _ ≤ backwardAngular K c * ((2 * c₀ * bracket x.1.1 ^ γ * cutoffGaussianWeight x.1.2) *
              f x.1.1 ^ 2) := by gcongr
        _ = _ := by ring
  have hdens : Measurable fun x : Z => ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2) :=
    (J.measurable_B_comp hJkm (hJa ▸ hA₁) (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hint : Measurable fun x : Z => ENNReal.ofReal (q x.1.2 * q (w x) * f x.1.1 ^ 2) :=
    (((hq.comp (measurable_snd.comp measurable_fst)).mul (hq.comp hwm)).mul
      (hf2.comp (measurable_fst.comp measurable_fst))).ennreal_ofReal
  unfold CollisionKernel.collisionMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens hint]
  refine (lintegral_mono fun x => hpt x).trans ?_
  have hm1 : Measurable fun x : Z =>
      ENNReal.ofReal (A₁ (⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖)) * H₁ x.1 :=
    (hA₁.comp (by fun_prop)).ennreal_ofReal.mul (hH₁.comp measurable_fst)
  rw [lintegral_add_left hm1, lintegral_angular_mul_fst hA₁ hH₁, lintegral_angular_mul_fst hAπ hH₂,
    lintegral_prod_ofReal_const_mul hf2 hGw (fun v => sq_nonneg _) hk₁,
    lintegral_prod_ofReal_const_mul hbf hGw
      (fun v => mul_nonneg (Real.rpow_nonneg (bracket_pos v).le _) (sq_nonneg _)) hk₂]
  rfl

/-- **The losses** of `Φ₁ b₁` and `Φ₂ b₁` add up to the loss of `Φ b₁`:
`∫ µ⋆ h² dµ_{Φ₁b₁} + ∫ µ⋆ h² dµ_{Φ₂b₁} = |S¹| ‖b₁‖ ∫∫ |v - v⋆|^γ µ⋆ h²`. -/
theorem lintegral_cutoff_add_tail_loss {K Jc J : CollisionKernel 3} {γ ε : ℝ} {χ : SpeedCutoff}
    (hb : Measurable K.ang) (hJckm : Measurable Jc.kin) (hJkm : Measurable J.kin)
    (hJck : ∀ r ≥ 0, Jc.kin r = r ^ γ * χ r) (hJca : Jc.ang = (K.angularTruncation ε).ang)
    (hJk : ∀ r ≥ 0, J.kin r = r ^ γ * (1 - χ r)) (hJa : J.ang = (K.angularTruncation ε).ang)
    {f : Vel 3 → ℝ} (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2) ∂Jc.collisionMeasure +
        ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2) ∂J.collisionMeasure =
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1)) * cutoffAngularMass K ε *
        ∫⁻ y : Vel 3 × Vel 3, ENNReal.ofReal (‖y.1 - y.2‖ ^ γ *
          (stdMaxwellian 3 y.2 * f y.1 ^ 2)) ∂(volume.prod volume) := by
  have hμ : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  have hA₁ := measurable_angularTruncation_ang hb ε
  have hF : Measurable fun x : Z => ENNReal.ofReal (stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2) :=
    ((hμ.comp (measurable_snd.comp measurable_fst)).mul
      ((hf.comp (measurable_fst.comp measurable_fst)).pow_const 2)).ennreal_ofReal
  have hdc : Measurable fun x : Z => ENNReal.ofReal (Jc.B (x.1.1 - x.1.2) x.2) :=
    (Jc.measurable_B_comp hJckm (hJca ▸ hA₁) (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hd : Measurable fun x : Z => ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2) :=
    (J.measurable_B_comp hJkm (hJa ▸ hA₁) (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hH : Measurable fun y : Vel 3 × Vel 3 => ENNReal.ofReal (‖y.1 - y.2‖ ^ γ *
      (stdMaxwellian 3 y.2 * f y.1 ^ 2)) := by
    have : Measurable fun y : Vel 3 × Vel 3 => ‖y.1 - y.2‖ ^ γ :=
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const γ
    exact (this.mul ((hμ.comp measurable_snd).mul
      ((hf.comp measurable_fst).pow_const 2))).ennreal_ofReal
  unfold CollisionKernel.collisionMeasure
  have hm1 : Measurable fun x : Z => ENNReal.ofReal (Jc.B (x.1.1 - x.1.2) x.2) *
      ENNReal.ofReal (stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2) := hdc.mul hF
  rw [lintegral_withDensity_eq_lintegral_mul _ hdc hF,
    lintegral_withDensity_eq_lintegral_mul _ hd hF]
  simp only [Pi.mul_apply]
  rw [← lintegral_add_left hm1, cutoffAngularMass, ← lintegral_angular_mul_fst hA₁ hH]
  refine lintegral_congr fun x => ?_
  simp only [CollisionKernel.B]
  rw [hJck _ (norm_nonneg _), hJk _ (norm_nonneg _), hJca, hJa, ← add_mul]
  have hr := Real.rpow_nonneg (norm_nonneg (x.1.1 - x.1.2)) γ
  have hA0 := angularTruncation_ang_nonneg K ε
    (⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖)
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hr (χ.nonneg _)) hA0)
      (mul_nonneg (mul_nonneg hr (χ.one_sub_nonneg _)) hA0),
    ← ENNReal.ofReal_mul (add_nonneg (mul_nonneg (mul_nonneg hr (χ.nonneg _)) hA0)
      (mul_nonneg (mul_nonneg hr (χ.one_sub_nonneg _)) hA0)), ← ENNReal.ofReal_mul hA0]
  congr 1
  ring

/-- **(4.11)**: `∫∫ |v - v⋆|^γ µ⋆ h² ≥ c ‖⟨v⟩^{γ/2} h‖²`. -/
theorem exists_le_lintegral_norm_sub_rpow_mul_stdMaxwellian (γ : ℝ) :
    ∃ cL : ℝ≥0∞, cL ≠ 0 ∧ cL ≠ ⊤ ∧ ∀ {f : Vel 3 → ℝ}, Measurable f →
      cL * weightedVelocityEnergy γ f ≤
        ∫⁻ y : Vel 3 × Vel 3, ENNReal.ofReal (‖y.1 - y.2‖ ^ γ *
          (stdMaxwellian 3 y.2 * f y.1 ^ 2)) ∂(volume.prod volume) := by
  obtain ⟨C, hC, hCt, hge⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_ge (E := Vel 3)
    γ 0 (ρ := 1 / 2) (by norm_num)
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨ENNReal.ofReal c₀ * C, mul_ne_zero (by simpa using hc₀) hC.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt, fun {f} hf => ?_⟩
  have hμ : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  have hn : Measurable fun y : Vel 3 × Vel 3 => ‖y.1 - y.2‖ ^ γ :=
    (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const γ
  have hm : Measurable fun y : Vel 3 × Vel 3 => ENNReal.ofReal (‖y.1 - y.2‖ ^ γ *
      (stdMaxwellian 3 y.2 * f y.1 ^ 2)) :=
    (hn.mul ((hμ.comp measurable_snd).mul ((hf.comp measurable_fst).pow_const 2))).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  unfold weightedVelocityEnergy
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt)]
  refine lintegral_mono fun v => ?_
  have hin : ∫⁻ vs, ENNReal.ofReal (‖(v, vs).1 - (v, vs).2‖ ^ γ *
      (stdMaxwellian 3 (v, vs).2 * f (v, vs).1 ^ 2)) = ENNReal.ofReal (f v ^ 2) *
        ∫⁻ vs, ENNReal.ofReal (‖v - vs‖ ^ γ * stdMaxwellian 3 vs) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun vs => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  have hsub : ∫⁻ vs, ENNReal.ofReal (‖v - vs‖ ^ γ * stdMaxwellian 3 vs) =
      ENNReal.ofReal c₀ * ∫⁻ z, ENNReal.ofReal (‖z‖ ^ γ * bracket z ^ (0 : ℝ) *
        Real.exp (-(1 / 2 * ‖z + v‖ ^ 2))) := by
    rw [← lintegral_add_right_eq_self (fun vs => ENNReal.ofReal (‖v - vs‖ ^ γ *
      stdMaxwellian 3 vs)) v, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_mul hc₀.le]
    congr 1
    rw [stdMaxwellian_def, show v - (z + v) = -z by abel, norm_neg, Real.rpow_zero, mul_one]
    push_cast
    ring_nf
  have hg := hge v
  rw [add_zero] at hg
  rw [hin, hsub]
  calc ENNReal.ofReal c₀ * C * ENNReal.ofReal (bracket v ^ γ * f v ^ 2)
      = ENNReal.ofReal (f v ^ 2) * (ENNReal.ofReal c₀ * (C * ENNReal.ofReal (bracket v ^ γ))) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (bracket_pos v).le _)]; ring
    _ ≤ _ := by gcongr

/-! ### Collision geometry off the diagonal -/

/-- On the support of `b₁ = b 1_{θ > ε}`, `|v′⋆ - v⋆| = |u| sin(θ/2) ≥ (ε/π) |u|`. -/
theorem norm_postVelStar_sub_ge {K : CollisionKernel 3} {ε : ℝ} (hε : 0 < ε)
    (hεπ : ε ≤ Real.pi) (x : Z)
    (hA : (K.angularTruncation ε).ang (⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖) ≠ 0) :
    ε / Real.pi * ‖x.1.1 - x.1.2‖ ≤ ‖postVelStar x.1.1 x.1.2 x.2 - x.1.2‖ := by
  set u := x.1.1 - x.1.2
  have hσ : ‖(x.2 : Vel 3)‖ = 1 := norm_eq_of_mem_sphere x.2
  set c := ⟪u, (x.2 : Vel 3)⟫ / ‖u‖
  have hlt : ε < Real.arccos c := by
    by_contra hn
    exact hA (by simp only [CollisionKernel.angularTruncation, Boltzmann.angularTruncation,
      if_neg hn])
  have hc : c < Real.cos ε := by
    by_contra hn
    push Not at hn
    have h := Real.arccos_le_arccos hn
    rw [Real.arccos_cos hε.le hεπ] at h
    linarith
  rcases eq_or_ne u 0 with hu | hu
  · rw [hu, norm_zero, mul_zero]; exact norm_nonneg _
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hsq : ‖postVelStar x.1.1 x.1.2 x.2 - x.1.2‖ ^ 2 =
      (‖u‖ ^ 2 - ‖u‖ * ⟪u, (x.2 : Vel 3)⟫) / 2 := by
    rw [postVelStar_sub_self, norm_neg, norm_postVel_sub_self_sq _ _ hσ]
  have hcu : ⟪u, (x.2 : Vel 3)⟫ = c * ‖u‖ := by simp only [c]; field_simp
  have hsin : ε / Real.pi ≤ Real.sin (ε / 2) := by
    have := Real.mul_le_sin (x := ε / 2) (by positivity) (by linarith)
    calc ε / Real.pi = 2 / Real.pi * (ε / 2) := by ring
      _ ≤ _ := this
  have hcos : Real.cos ε = 1 - 2 * Real.sin (ε / 2) ^ 2 := by
    have h1 := Real.cos_sq (ε / 2)
    rw [show 2 * (ε / 2) = ε by ring] at h1
    have h2 := Real.sin_sq_add_cos_sq (ε / 2)
    linarith
  have ht2 : (ε / Real.pi) ^ 2 ≤ Real.sin (ε / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  have h1c : 2 * (ε / Real.pi) ^ 2 ≤ 1 - c := by linarith
  have hkey : (ε / Real.pi * ‖u‖) ^ 2 ≤ ‖postVelStar x.1.1 x.1.2 x.2 - x.1.2‖ ^ 2 := by
    rw [hsq, hcu]
    nlinarith [mul_le_mul_of_nonneg_left h1c (sq_nonneg ‖u‖)]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 hkey

/-- For forward angles `θ ≤ π/2`, `|v′ - v⋆| = |u| cos(θ/2) ≥ |u|/2`. -/
theorem norm_postVel_sub_ge_or {t : ℝ} (ht : t ≤ 1 / 2) (x : Z) :
    t * ‖x.1.1 - x.1.2‖ ≤ ‖postVel x.1.1 x.1.2 x.2 - x.1.2‖ ∨
      ⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖ < 0 := by
  by_cases hc : ⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖ < 0
  · exact Or.inr hc
  refine Or.inl ?_
  push Not at hc
  have hσ : ‖(x.2 : Vel 3)‖ = 1 := norm_eq_of_mem_sphere x.2
  have hinner : 0 ≤ ⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ := by
    rcases eq_or_ne (x.1.1 - x.1.2) 0 with hu | hu
    · rw [hu, inner_zero_left]
    · have hun : 0 < ‖x.1.1 - x.1.2‖ := norm_pos_iff.2 hu
      have := mul_nonneg hc hun.le
      rwa [div_mul_cancel₀ _ hun.ne'] at this
  rw [postVel_sub]
  refine le_trans ?_ (half_norm_le_norm_postVel_zero hσ hinner)
  nlinarith [norm_nonneg (x.1.1 - x.1.2)]

/-! ### Proposition 4.2 -/

/-- `UnitSphereArea.unitSphereArea (3 - 1)` is positive. -/
private theorem unitSphereArea_two_pos : 0 < UnitSphereArea.unitSphereArea (3 - 1) := by
  rw [UnitSphereArea.unitSphereArea_eq _ (by omega)]
  exact div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _)) (Real.Gamma_pos_of_pos
    (div_pos (Nat.cast_pos.2 (by omega)) two_pos))

/-- **AMSY, Proposition 4.2** (with the explicit error terms): for `0 ≤ γ ≤ 1` there are
`c, C`, independent of `δ`, `ε` and of the angular kernel, such that, for `Φ = |u|^γ`, `χ = 1` on
`[δ, δ⁻¹]`, `0 < ε ≤ π/2` and `h` with `‖⟨v⟩^{γ/2} h‖ < ∞`,

  `c ‖b₁‖ ‖⟨v⟩^{γ/2} h‖² ≤ ⟨µ^{-1/2} Q⁻_{Φ₁,b₁}(µ, µ^{1/2} h), h⟩ - ⟨L(µ)_{Φ₂,b₁} h, h⟩`
  `                       + C δ^γ ε^{-2γ} ‖b₁‖ ‖h‖² + C m_π ‖⟨v⟩^{γ/2} h‖²`.

The first two terms on the right are `∫ µ⋆ h² dµ_{Φ₁b₁}` and the Dirichlet form of `Φ₂ b₁`. The
term `m_π` is the backward repair (module docstring); `exists_cutoff_dissipation_of_small` gives
the paper's form. -/
theorem exists_cutoff_dissipation {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    ∃ c₁ C₁ : ℝ≥0∞, c₁ ≠ 0 ∧ c₁ ≠ ⊤ ∧ C₁ ≠ ⊤ ∧ ∀ {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0},
      HasAngularTailBound K s C → (∀ r > 0, K.kin r = r ^ γ) →
      ∀ {χ : SpeedCutoff} {δ ε : ℝ}, 0 < δ → (∀ r, δ ≤ r → r ≤ δ⁻¹ → χ r = 1) → 0 < ε →
      ε ≤ Real.pi / 2 → ∀ {f : Vel 3 → ℝ}, Measurable f → weightedVelocityEnergy γ f ≠ ⊤ →
      c₁ * cutoffAngularMass K ε * weightedVelocityEnergy γ f ≤
        ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2)
            ∂(cutoffKernel K χ ε).collisionMeasure +
          linearizedDirichletForm (tailKernel K χ ε) f +
          C₁ * ENNReal.ofReal (δ ^ γ * ε ^ (-2 * γ)) * cutoffAngularMass K ε *
            (∫⁻ v, ENNReal.ofReal (f v ^ 2)) +
          C₁ * backwardAngularMass K * weightedVelocityEnergy γ f := by
  obtain ⟨cL, hcL, hcLt, hLB⟩ := exists_le_lintegral_norm_sub_rpow_mul_stdMaxwellian γ
  set S := ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1))
  have hS0 : S ≠ 0 := by simpa [S] using unitSphereArea_two_pos
  set G := ∫⁻ v : Vel 3, ENNReal.ofReal (cutoffGaussianWeight v)
  have hG : G ≠ ⊤ := lintegral_cutoffGaussianWeight_ne_top
  set P := ENNReal.ofReal (256 * c₀ * Real.pi ^ 2)
  set Q := ENNReal.ofReal (2 * c₀)
  refine ⟨S * cL, 3 * (S * G * (P + Q)), mul_ne_zero hS0 hcL, by finiteness, by finiteness, ?_⟩
  intro K s C h hk χ δ ε hδ hχ hε hεπ f hf hW
  have hb := h.measurable_ang
  -- the kinetic factor `|r|^γ` everywhere (the collision measures do not see `r = 0`)
  set K' : CollisionKernel 3 :=
    ⟨fun r => |r| ^ γ, K.ang, fun r => Real.rpow_nonneg (abs_nonneg r) γ, K.ang_nonneg⟩
  have hcut : (cutoffKernel K χ ε).collisionMeasure = (cutoffKernel K' χ ε).collisionMeasure :=
    collisionMeasure_congr_kin_of_pos (fun r hr => by
      simp only [cutoffKernel, K']; rw [hk r hr, abs_of_pos hr]) rfl
  have htail : (tailKernel K χ ε).collisionMeasure = (tailKernel K' χ ε).collisionMeasure :=
    collisionMeasure_congr_kin_of_pos (fun r hr => by
      simp only [tailKernel, K']; rw [hk r hr, abs_of_pos hr]) rfl
  have hD : linearizedDirichletForm (tailKernel K χ ε) f =
      linearizedDirichletForm (tailKernel K' χ ε) f := by
    unfold linearizedDirichletForm; rw [htail]
  have hM : cutoffAngularMass K ε = cutoffAngularMass K' ε := rfl
  have hMπ : backwardAngularMass K = backwardAngularMass K' := rfl
  rw [hcut, hD, hM, hMπ]
  set Jc := cutoffKernel K' χ ε
  set J := tailKernel K' χ ε
  have hkm' : Measurable K'.kin := continuous_abs.measurable.pow_const γ
  have hJckm : Measurable Jc.kin := hkm'.mul χ.measurable_toFun
  have hJkm : Measurable J.kin := hkm'.mul (measurable_const.sub χ.measurable_toFun)
  have hJck : ∀ r ≥ 0, Jc.kin r = r ^ γ * χ r := fun r hr => by
    simp only [Jc, cutoffKernel, K']; rw [abs_of_nonneg hr]
  have hJk : ∀ r ≥ 0, J.kin r = r ^ γ * (1 - χ r) := fun r hr => by
    simp only [J, tailKernel, K']; rw [abs_of_nonneg hr]
  have hJca : Jc.ang = (K'.angularTruncation ε).ang := rfl
  have hJa : J.ang = (K'.angularTruncation ε).ang := rfl
  have hJb : Measurable J.ang := measurable_angularTruncation_ang (K := K') hb ε
  have hfinM : cutoffAngularMass K' ε ≠ ⊤ := ne_top_of_le_ne_top (by finiteness)
    (cutoffAngularMass_le h ⟨hε, by linarith [Real.pi_pos]⟩)
  -- the losses
  have hLF := lintegral_cutoff_add_tail_loss (K := K') hb hJckm hJkm hJck hJca hJk hJa hf
  set Y := ∫⁻ y : Vel 3 × Vel 3, ENNReal.ofReal (‖y.1 - y.2‖ ^ γ *
    (stdMaxwellian 3 y.2 * f y.1 ^ 2)) ∂(volume.prod volume)
  have hY : Y ≤ Q * (weightedVelocityEnergy γ f * G) := by
    refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_).trans_eq
      (lintegral_prod_ofReal_const_mul (a := fun v => bracket v ^ γ * f v ^ 2)
        ((continuous_bracket_rpow (E := Vel 3) γ).measurable.mul (hf.pow_const 2))
        measurable_cutoffGaussianWeight
        (fun v => mul_nonneg (Real.rpow_nonneg (bracket_pos v).le _) (sq_nonneg _))
        (by positivity))
    have := norm_sub_rpow_mul_stdMaxwellian_le hγ hγ' y.1 y.2
    calc ‖y.1 - y.2‖ ^ γ * (stdMaxwellian 3 y.2 * f y.1 ^ 2) =
        (‖y.1 - y.2‖ ^ γ * stdMaxwellian 3 y.2) * f y.1 ^ 2 := by ring
      _ ≤ (2 * c₀ * bracket y.1 ^ γ * cutoffGaussianWeight y.2) * f y.1 ^ 2 := by gcongr
      _ = _ := by ring
  have hYfin : Y ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hY
  set La := ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2) ∂J.collisionMeasure
  have hLa_fin : La ≠ ⊤ := ne_top_of_le_ne_top (by finiteness : S * cutoffAngularMass K' ε * Y ≠ ⊤)
    (le_add_self.trans_eq hLF)
  -- the splitting
  have ha2 (x : Z) : perturbationTest f (collisionPair x).1 ^ 2 =
      stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2 := by
    simp only [perturbationTest, collisionPair]
    rw [mul_pow, Real.sq_sqrt (stdMaxwellian_pos _).le]
  have hμ : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  have hF : Measurable fun x : Z => stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2 :=
    (hμ.comp (measurable_snd.comp measurable_fst)).mul
      ((hf.comp (measurable_fst.comp measurable_fst)).pow_const 2)
  have hF0 : 0 ≤ᵐ[J.collisionMeasure] fun x : Z => stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2 :=
    ae_of_all _ fun x => mul_nonneg (stdMaxwellian_pos _).le (sq_nonneg _)
  have hInt : Integrable (fun x : Z => stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2) J.collisionMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable hF0).1 hLa_fin
  have haI : Integrable (fun x => perturbationTest f (collisionPair x).1 ^ 2) J.collisionMeasure :=
    by simp_rw [ha2]; exact hInt
  have hsplit := ofReal_integral_perturbationTest_sq_le hJkm hJb hf haI
  simp_rw [ha2] at hsplit
  rw [ofReal_integral_eq_lintegral_ofReal hInt hF0] at hsplit
  -- the three error terms
  set t := ε / Real.pi
  have ht : 0 < t := by positivity
  have ht2 : t ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith
  have ht1 : t ≤ 1 := by linarith
  have hab := (lintegral_enorm_mul_swap_le hJkm hJb hf).trans
    (lintegral_tail_sqrt_mul_le (K := K') hb hJkm hJk hJa hγ hγ' hδ hχ ht ht1
      (w := fun x => x.1.1) (measurable_fst.comp measurable_fst)
      (fun x _ => Or.inl (by nlinarith [norm_nonneg (x.1.1 - x.1.2)])) hf)
  have hac := (lintegral_enorm_mul_post_le hJkm hJb hf).trans
    (lintegral_tail_sqrt_mul_le (K := K') hb hJkm hJk hJa hγ hγ' hδ hχ ht ht1
      (w := fun x => (collisionPair x).2.2)
      (measurable_snd.comp (measurable_snd.comp (continuous_collisionPair (d := 3)).measurable))
      (fun x hA => Or.inl (norm_postVelStar_sub_ge hε (by linarith [Real.pi_pos]) x hA)) hf)
  have hae := (lintegral_enorm_mul_post_swap_le hJkm hJb hf).trans
    (lintegral_tail_sqrt_mul_le (K := K') hb hJkm hJk hJa hγ hγ' hδ hχ ht ht1
      (w := fun x => (collisionPair x).2.1)
      (measurable_fst.comp (measurable_snd.comp (continuous_collisionPair (d := 3)).measurable))
      (fun x _ => norm_postVel_sub_ge_or ht2 x) hf)
  -- `t^{-2γ} ≤ π² ε^{-2γ}`
  set X := ENNReal.ofReal (δ ^ γ * ε ^ (-2 * γ))
  have hk₁ : ENNReal.ofReal (256 * c₀ * δ ^ γ * t ^ (-2 * γ)) ≤ P * X := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htp : t ^ (-2 * γ) ≤ Real.pi ^ 2 * ε ^ (-2 * γ) := by
      rw [Real.div_rpow hε.le Real.pi_pos.le, div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le,
        show -(-2 * γ) = 2 * γ by ring, mul_comm]
      gcongr
      calc Real.pi ^ (2 * γ) ≤ Real.pi ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
        _ = Real.pi ^ 2 := Real.rpow_two _
    have hδγ := Real.rpow_nonneg hδ.le γ
    have hc₀ : 0 ≤ c₀ := by positivity
    calc 256 * c₀ * δ ^ γ * t ^ (-2 * γ) ≤ 256 * c₀ * δ ^ γ * (Real.pi ^ 2 * ε ^ (-2 * γ)) := by
          gcongr
      _ = _ := by ring
  set L2 := ∫⁻ v, ENNReal.ofReal (f v ^ 2)
  set W := weightedVelocityEnergy γ f
  set M := cutoffAngularMass K' ε
  set Mπ := backwardAngularMass K'
  set E := S * M * (ENNReal.ofReal (256 * c₀ * δ ^ γ * t ^ (-2 * γ)) * (L2 * G)) +
    S * Mπ * (Q * (W * G)) with hEdef
  have hE : 3 * E ≤ 3 * (S * G * (P + Q)) * X * M * L2 + 3 * (S * G * (P + Q)) * Mπ * W := by
    calc 3 * E ≤ 3 * (S * M * ((P * X) * (L2 * G)) + S * Mπ * (Q * (W * G))) := by
          rw [hEdef]; gcongr
      _ = 3 * S * G * P * X * M * L2 + 3 * S * G * Q * Mπ * W := by ring
      _ ≤ 3 * S * G * (P + Q) * X * M * L2 + 3 * S * G * (P + Q) * Mπ * W := by
          gcongr
          · exact le_self_add
          · exact le_add_self
      _ = _ := by ring
  calc S * cL * M * W = S * M * (cL * W) := by ring
    _ ≤ S * M * Y := by gcongr; exact hLB hf
    _ = _ + La := hLF.symm
    _ ≤ _ + (linearizedDirichletForm J f + E + E + E) := by
        gcongr
        refine hsplit.trans ?_
        gcongr
    _ = _ + linearizedDirichletForm J f + 3 * E := by ring
    _ ≤ _ := by
        refine (add_le_add le_rfl hE).trans_eq ?_
        ring

/-- **AMSY, Proposition 4.2** in the paper's form: once `C δ^γ ε^{-2γ} ≤ c/2` (the paper's
`δ^γ < (c/2C) ε^{2γ}`),

  `(c/2) ‖b₁‖ ‖⟨v⟩^{γ/2} h‖² ≤ ⟨µ^{-1/2} Q⁻_{Φ₁,b₁}(µ, µ^{1/2} h), h⟩ - ⟨L(µ)_{Φ₂,b₁} h, h⟩`
  `                         + C m_π ‖⟨v⟩^{γ/2} h‖²`,

with the backward repair term `C m_π ‖⟨v⟩^{γ/2} h‖²` (module docstring). -/
theorem exists_cutoff_dissipation_of_small {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    ∃ c₁ C₁ : ℝ≥0∞, c₁ ≠ 0 ∧ c₁ ≠ ⊤ ∧ C₁ ≠ ⊤ ∧ ∀ {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0},
      HasAngularTailBound K s C → (∀ r > 0, K.kin r = r ^ γ) →
      ∀ {χ : SpeedCutoff} {δ ε : ℝ}, 0 < δ → (∀ r, δ ≤ r → r ≤ δ⁻¹ → χ r = 1) → 0 < ε →
      ε ≤ Real.pi / 2 → C₁ * ENNReal.ofReal (δ ^ γ * ε ^ (-2 * γ)) ≤ 2⁻¹ * c₁ →
      ∀ {f : Vel 3 → ℝ}, Measurable f → weightedVelocityEnergy γ f ≠ ⊤ →
      2⁻¹ * c₁ * cutoffAngularMass K ε * weightedVelocityEnergy γ f ≤
        ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2)
            ∂(cutoffKernel K χ ε).collisionMeasure +
          linearizedDirichletForm (tailKernel K χ ε) f +
          C₁ * backwardAngularMass K * weightedVelocityEnergy γ f := by
  obtain ⟨c₁, C₁, hc₁, hc₁t, hC₁, hmain⟩ := exists_cutoff_dissipation hγ hγ'
  refine ⟨c₁, C₁, hc₁, hc₁t, hC₁, fun {K s C} h hk {χ δ ε} hδ hχ hε hεπ hsmall {f} hf hW => ?_⟩
  have hm := hmain h hk hδ hχ hε hεπ hf hW
  have hM : cutoffAngularMass K ε ≠ ⊤ := ne_top_of_le_ne_top (by finiteness)
    (cutoffAngularMass_le h ⟨hε, by linarith [Real.pi_pos]⟩)
  have hL2 : ∫⁻ v, ENNReal.ofReal (f v ^ 2) ≤ weightedVelocityEnergy γ f :=
    lintegral_mono fun v => ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow (one_le_bracket v) hγ))
  set R := ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2)
      ∂(cutoffKernel K χ ε).collisionMeasure +
    linearizedDirichletForm (tailKernel K χ ε) f +
    C₁ * backwardAngularMass K * weightedVelocityEnergy γ f
  set Y := c₁ * cutoffAngularMass K ε * weightedVelocityEnergy γ f
  have hY : Y ≠ ⊤ := by finiteness
  have hY2 : Y ≤ R + 2⁻¹ * Y := by
    refine hm.trans ?_
    have h1 : C₁ * ENNReal.ofReal (δ ^ γ * ε ^ (-2 * γ)) * cutoffAngularMass K ε *
        (∫⁻ v, ENNReal.ofReal (f v ^ 2)) ≤ 2⁻¹ * Y := by
      calc _ ≤ 2⁻¹ * c₁ * cutoffAngularMass K ε * weightedVelocityEnergy γ f := by gcongr
        _ = 2⁻¹ * Y := by ring
    calc _ ≤ _ + _ + 2⁻¹ * Y + _ := by gcongr
      _ = R + 2⁻¹ * Y := by ring
  have hne : 2⁻¹ * Y ≠ ⊤ := ENNReal.mul_ne_top (by simp) hY
  have h' : 2⁻¹ * Y + 2⁻¹ * Y ≤ R + 2⁻¹ * Y := calc
    2⁻¹ * Y + 2⁻¹ * Y = Y := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    _ ≤ R + 2⁻¹ * Y := hY2
  calc 2⁻¹ * c₁ * cutoffAngularMass K ε * weightedVelocityEnergy γ f = 2⁻¹ * Y := by ring
    _ ≤ R := (ENNReal.add_le_add_iff_right hne).1 h'

end KineticTheory.Boltzmann.AMSY
