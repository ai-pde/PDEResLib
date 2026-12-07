import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.SourceRepresentation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.FormUpperBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.Viscosity

/-!
# The transport source of AMSY Lemma 4.1 in divergence form

The repair of AMSY Lemma 4.1. The paper applies Bouchut's Proposition 1.1 to
`v·∇ₓ hₙ = -L(µ)_D hₙ - Λ hₙ` with the source `L(µ)_D hₙ` only; but `Λ hₙ` is not in `L²`. Bouchut's
Theorem 1.3 (`m = 1`) accepts sources `g₀ + ∑ⱼ ∂_{vⱼ} gⱼ` with `g₀, gⱼ ∈ L²`. This file writes
the cut-off transport source in that form, mode by mode.

On the `n`-th Fourier mode, `f ∈ D(Lₙ - K)` with `y = (Lₙ - K) f` satisfies, for test functions
`φ`, `⟪Aₙ φ, f⟫ = -⟪φ, y + K f⟫ - ⟪T φ, T f⟫` (`Aₙ = -2πi v·n`). Testing with `φ = χ_R ψ̄` for a
Schwartz `ψ` and the smooth cutoff `χ_R` (`Landau.cutoff R`):

  `2πi ∫ (v·n) χ_R f ψ = -∫ χ_R (y + K f) ψ - conj ⟪T f, T (χ_R ψ̄)⟫`.

The functional `ζ ↦ ⟪T f, T (χ_R ζ)⟫` is bounded by `‖T f‖ ‖ζ‖_{H¹}` up to a constant depending on
`R` (`exists_complexDirichletForm_le_of_support`: `χ_R ζ` vanishes outside a ball), so the Riesz
representation in the dual of `H¹` (`exists_eq_inner_add_sum_inner_lineDeriv`) gives
`u₀, uⱼ ∈ L²` with `⟪T f, T (χ_R ζ)⟫ = ⟪u₀, ζ⟫ + ∑ⱼ ⟪uⱼ, ∂ⱼζ⟫`. Hence `χ_R f` solves the stationary
transport equation at the wave vector `n` with source `g₀ + ∑ⱼ ∂ⱼ gⱼ`, `g₀ = -χ_R (y + K f) - u₀`,
`gⱼ = uⱼ` (`exists_isStationaryDivSourceTransportMode_cutoffL2`).

Why the cutoff: the form of `Λ` grows like `⟨v⟩^{γ+2s}`, so without it the representatives are
only in a weighted `L²`. The tails `(1 - χ_R) f` are controlled separately by the weighted spectral
gap (`SpatialRegularity`).

## Main definitions

* `sobolevData`: `φ ↦ (φ, ∂₁φ, …, ∂_dφ)` from Schwartz functions to `L²(ℝᵈ)^{1+d}`.

## Main results

* `exists_eq_inner_add_sum_inner_lineDeriv`: the Riesz representation in the dual of `H¹`.
* `exists_isStationaryDivSourceTransportMode_cutoffL2`: the cut-off mode equation in Bouchut's
  divergence form, with `‖g₀‖² + ∑ⱼ ‖gⱼ‖² ≤ B_R (‖f‖² + ‖T f‖² + ‖y‖²)`.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal InnerProductSpace SchwartzMap LineDeriv ComplexConjugate

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- `(1 : ℝ≥0∞)` is bounded above by `2`. -/
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩

/-! ### The Riesz representation in the dual of `H¹` -/

section Riesz

variable {d : ℕ}

/-- The `H¹` data `(φ, ∂₁φ, …, ∂_dφ)` of a Schwartz function, in `L²(ℝᵈ)^{1+d}`. The component
`none` is `φ`, the component `some j` is `∂ⱼφ`. -/
def sobolevData : 𝓢(Vel d, ℂ) →ₗ[ℂ] PiLp 2 (fun _ : Option (Fin d) => GaussianVelocitySpace d) :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ LinearMap.pi fun i => Option.elim i
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Vel d))).toLinearMap fun j =>
      (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Vel d))).toLinearMap ∘ₗ
        (LineDeriv.lineDerivOpCLM ℂ 𝓢(Vel d, ℂ) (EuclideanSpace.basisFun (Fin d) ℝ j)).toLinearMap

/-- `(sobolevData φ).ofLp none` equals `φ.toLp 2 volume`. -/
theorem sobolevData_none (φ : 𝓢(Vel d, ℂ)) :
    (sobolevData φ).ofLp none = φ.toLp 2 volume := rfl

/-- `(sobolevData φ).ofLp (some j)` equals `(∂_{EuclideanSpace.basisFun (Fin d) ℝ j} φ).toLp 2
volume`. -/
theorem sobolevData_some (φ : 𝓢(Vel d, ℂ)) (j : Fin d) :
    (sobolevData φ).ofLp (some j) = (∂_{EuclideanSpace.basisFun (Fin d) ℝ j} φ).toLp 2 volume :=
  rfl

/-- The squared norm of `sobolevData φ` equals `‖φ.toLp 2 volume‖ ^ 2 + ∑ j,
‖(∂_{EuclideanSpace.basisFun (Fin d) ℝ j} φ).toLp 2 volume‖ ^ 2`. -/
theorem norm_sobolevData_sq (φ : 𝓢(Vel d, ℂ)) :
    ‖sobolevData φ‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 +
      ∑ j, ‖(∂_{EuclideanSpace.basisFun (Fin d) ℝ j} φ).toLp 2 volume‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  rfl

/-- **The Riesz representation in the dual of `H¹`**: a linear functional on Schwartz functions
bounded by `M ‖φ‖_{H¹}`, `‖φ‖²_{H¹} = ‖φ‖² + ∑ⱼ ‖∂ⱼφ‖²`, is
`φ ↦ ⟪u₀, φ⟫ + ∑ⱼ ⟪uⱼ, ∂ⱼφ⟫` with `‖u₀‖² + ∑ⱼ ‖uⱼ‖² ≤ M²` (Hahn–Banach on the graph of the
gradient, then Riesz in `L²(ℝᵈ)^{1+d}`). -/
theorem exists_eq_inner_add_sum_inner_lineDeriv (ℓ : 𝓢(Vel d, ℂ) →ₗ[ℂ] ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ φ, ‖ℓ φ‖ ≤ M * ‖sobolevData φ‖) :
    ∃ (u₀ : GaussianVelocitySpace d) (u : Fin d → GaussianVelocitySpace d),
      ‖u₀‖ ^ 2 + ∑ j, ‖u j‖ ^ 2 ≤ M ^ 2 ∧ ∀ φ, ℓ φ = ⟪u₀, φ.toLp 2 volume⟫_ℂ +
        ∑ j, ⟪u j, (∂_{EuclideanSpace.basisFun (Fin d) ℝ j} φ).toLp 2 volume⟫_ℂ := by
  set E := PiLp 2 (fun _ : Option (Fin d) => GaussianVelocitySpace d)
  have hb : ∃ C, ∀ φ, ‖ℓ φ‖ ≤ C * ‖sobolevData φ‖ := ⟨M, hM⟩
  set f₀ := ℓ.compLeftInverse (sobolevData (d := d))
  have hf₀ (φ : 𝓢(Vel d, ℂ)) : f₀ ⟨sobolevData φ, φ, rfl⟩ = ℓ φ :=
    LinearMap.compLeftInverse_apply_of_bdd _ _ hb φ _ rfl
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq (LinearMap.range (sobolevData (d := d))) f₀
  have hf₀n : ‖f₀‖ ≤ M := ContinuousLinearMap.opNorm_le_bound _ hM0 fun x => by
    obtain ⟨y, φ, rfl⟩ := x
    rw [hf₀]
    exact hM φ
  set u := (InnerProductSpace.toDual ℂ E).symm g
  have hu : ‖u‖ ≤ M := by
    rw [LinearIsometryEquiv.norm_map, hgn]
    exact hf₀n
  refine ⟨u.ofLp none, fun j => u.ofLp (some j), ?_, fun φ => ?_⟩
  · have h := PiLp.norm_sq_eq_of_L2 _ u
    rw [Fintype.sum_option] at h
    rw [← h]
    exact pow_le_pow_left₀ (norm_nonneg _) hu 2
  · rw [← hf₀ φ, ← hg ⟨sobolevData φ, φ, rfl⟩, ← InnerProductSpace.toDual_symm_apply,
      PiLp.inner_apply, Fintype.sum_option]
    rfl

end Riesz

/-! ### The cutoffs on Schwartz functions -/

section Cutoff

/-- `χ_R = 0` beyond `|v| = 2 (R + 1)`. -/
theorem cutoff_eq_zero_of_lt {R : ℕ} {v : Vel 3} (hv : 2 * ((R : ℝ) + 1) < ‖v‖) :
    Landau.cutoff R v = 0 := by
  have hpos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  refine Function.notMem_support.1 fun hmem => ?_
  change ((R : ℝ) + 1)⁻¹ • v ∈ Function.support (Landau.cutoffBump 3) at hmem
  rw [(Landau.cutoffBump 3).support_eq, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hpos), inv_mul_lt_iff₀ hpos] at hmem
  change ‖v‖ < ((R : ℝ) + 1) * 2 at hmem
  linarith

/-- The cutoff `χ_R` on Schwartz functions. -/
def cutoffSchwartz (R : ℕ) : 𝓢(Vel 3, ℂ) →L[ℂ] 𝓢(Vel 3, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ fun v => (Landau.cutoff R v : ℂ)

/-- `cutoffSchwartz R ζ v` equals `(Landau.cutoff R v : ℂ) * ζ v`. -/
theorem cutoffSchwartz_apply (R : ℕ) (ζ : 𝓢(Vel 3, ℂ)) (v : Vel 3) :
    cutoffSchwartz R ζ v = (Landau.cutoff R v : ℂ) * ζ v := by
  rw [cutoffSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutoff R),
    smul_eq_mul]

/-- `cutoffL2 R (ζ.toLp 2 volume)` equals `(cutoffSchwartz R ζ).toLp 2 volume`. -/
theorem cutoffL2_toLp (R : ℕ) (ζ : 𝓢(Vel 3, ℂ)) :
    cutoffL2 R (ζ.toLp 2 volume) = (cutoffSchwartz R ζ).toLp 2 volume := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cutoffL2 R (ζ.toLp 2 volume), ζ.coeFn_toLp 2 volume,
    (cutoffSchwartz R ζ).coeFn_toLp 2 volume] with v h1 h2 h3
  rw [h1, h2, h3, cutoffSchwartz_apply]

/-- The derivative of a Schwartz function is controlled by its partial derivatives. -/
private theorem norm_fderiv_le_sum (ζ : 𝓢(Vel 3, ℂ)) (v : Vel 3) :
    ‖fderiv ℝ ζ v‖ ≤ ∑ j, ‖(∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} ζ) v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ => norm_nonneg _)
    fun x => ?_
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, norm_smul, SchwartzMap.lineDerivOp_apply_eq_fderiv, mul_comm]
  gcongr
  rw [EuclideanSpace.basisFun_repr]
  exact PiLp.norm_apply_le x j

/-- `∫⁻ v, ‖ζ v‖ₑ ^ 2` equals `‖ζ.toLp 2 (volume : Measure (Vel 3))‖ₑ ^ 2`. -/
private theorem lintegral_enorm_sq_toLp (ζ : 𝓢(Vel 3, ℂ)) :
    ∫⁻ v, ‖ζ v‖ₑ ^ 2 = ‖ζ.toLp 2 (volume : Measure (Vel 3))‖ₑ ^ 2 := by
  rw [← lintegral_enorm_sq_eq_enorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [ζ.coeFn_toLp 2 volume] with v hv
  rw [hv]

variable {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}

/-- **The `H¹` bound of the form on cut-off Schwartz functions**:
`‖T (χ_R ζ)‖² ≤ D_R ‖ζ‖²_{H¹}`. -/
theorem exists_complexDirichletForm_cutoffSchwartz_le (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 ≤ s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (hk : ∀ r > 0, K.kin r = r ^ γ) (R : ℕ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ζ : 𝓢(Vel 3, ℂ),
      complexDirichletForm K (cutoffSchwartz R ζ) ≤
        D * ENNReal.ofReal (‖sobolevData ζ‖ ^ 2) := by
  obtain ⟨D, hD, hbd⟩ := exists_complexDirichletForm_le_of_support h hs hs' hγ hk
    (ρ₀ := 2 * ((R : ℝ) + 1)) (by positivity)
  obtain ⟨B, hB0, hB⟩ := Landau.exists_norm_fderiv_cutoff_le (d := 3)
  refine ⟨D * ENNReal.ofReal (7 + 2 * B ^ 2), by finiteness, fun ζ => ?_⟩
  set e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hχc : ContDiff ℝ 1 fun v : Vel 3 => (Landau.cutoff R v : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((Landau.contDiff_cutoff R).of_le (by norm_cast))
  have hψ : ContDiff ℝ 1 (cutoffSchwartz R ζ) := (cutoffSchwartz R ζ).smooth 1
  have hsupp (v : Vel 3) (hv : 2 * ((R : ℝ) + 1) < ‖v‖) : cutoffSchwartz R ζ v = 0 := by
    rw [cutoffSchwartz_apply, cutoff_eq_zero_of_lt hv]; simp
  -- the product rule
  have hD (v : Vel 3) : ‖fderiv ℝ (cutoffSchwartz R ζ) v‖ ≤ B * ‖ζ v‖ + ‖fderiv ℝ ζ v‖ := by
    have hfun : (cutoffSchwartz R ζ : Vel 3 → ℂ) =
        (fun v : Vel 3 => (Landau.cutoff R v : ℂ)) * ζ := by
      funext v; rw [cutoffSchwartz_apply]; rfl
    have hc := (hχc.differentiable one_ne_zero v).hasFDerivAt
    have hz := (ζ.differentiableAt (x := v)).hasFDerivAt
    rw [hfun, (hc.mul hz).fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, add_comm]
    have h1 : ‖(Landau.cutoff R v : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_cutoff_le_one R v
    have h2 : ‖fderiv ℝ (fun v : Vel 3 => (Landau.cutoff R v : ℂ)) v‖ ≤ B := by
      have hd := ((Landau.contDiff_cutoff (d := 3) R).differentiable (by simp) v).hasFDerivAt
      have he : (fun v : Vel 3 => (Landau.cutoff R v : ℂ)) = Complex.ofRealCLM ∘ Landau.cutoff R :=
        rfl
      rw [he, (Complex.ofRealCLM.hasFDerivAt.comp v hd).fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [Complex.ofRealCLM_norm, one_mul]
      exact hB R v
    refine add_le_add ?_ (mul_le_of_le_one_left (norm_nonneg _) h1)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hD2 (v : Vel 3) : ‖fderiv ℝ (cutoffSchwartz R ζ) v‖ ^ 2 ≤
      2 * B ^ 2 * ‖ζ v‖ ^ 2 + 6 * ∑ j, ‖(∂_{e j} ζ) v‖ ^ 2 := by
    have h1 := hD v
    have h2 := norm_fderiv_le_sum ζ v
    have h3 : (∑ j, ‖(∂_{e j} ζ) v‖) ^ 2 ≤ 3 * ∑ j, ‖(∂_{e j} ζ) v‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖(∂_{e j} ζ) v‖)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    have h4 : 0 ≤ ∑ j, ‖(∂_{e j} ζ) v‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    nlinarith [norm_nonneg (fderiv ℝ (cutoffSchwartz R ζ) v), norm_nonneg (ζ v),
      sq_nonneg (B * ‖ζ v‖ - ∑ j, ‖(∂_{e j} ζ) v‖), norm_nonneg (fderiv ℝ ζ v)]
  have hL2 : ∫⁻ v, ‖cutoffSchwartz R ζ v‖ₑ ^ 2 ≤ ‖ζ.toLp 2 volume‖ₑ ^ 2 := by
    rw [← lintegral_enorm_sq_toLp]
    refine lintegral_mono fun v => ?_
    rw [cutoffSchwartz_apply, enorm_mul]
    refine pow_le_pow_left₀ bot_le (mul_le_of_le_one_left bot_le ?_) 2
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ENNReal.ofReal_le_one]
    exact abs_cutoff_le_one R v
  set c := ENNReal.ofReal (2 * B ^ 2)
  have hpt (v : Vel 3) : ENNReal.ofReal (‖fderiv ℝ (cutoffSchwartz R ζ) v‖ ^ 2) ≤
      c * ‖ζ v‖ₑ ^ 2 + 6 * ∑ j, ‖(∂_{e j} ζ) v‖ₑ ^ 2 := by
    refine (ENNReal.ofReal_le_ofReal (hD2 v)).trans_eq ?_
    have e1 : ENNReal.ofReal (2 * B ^ 2 * ‖ζ v‖ ^ 2) = c * ‖ζ v‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    have e2 : ENNReal.ofReal (6 * ∑ j, ‖(∂_{e j} ζ) v‖ ^ 2) =
        6 * ∑ j, ‖(∂_{e j} ζ) v‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
      simp only [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), e1, e2]
  have hm (φ : 𝓢(Vel 3, ℂ)) : Measurable fun v => ‖φ v‖ₑ ^ 2 :=
    φ.continuous.measurable.enorm.pow_const 2
  have hH1 : ∫⁻ v, ENNReal.ofReal (‖fderiv ℝ (cutoffSchwartz R ζ) v‖ ^ 2) ≤
      c * ‖ζ.toLp 2 volume‖ₑ ^ 2 + 6 * ∑ j, ‖(∂_{e j} ζ).toLp 2 volume‖ₑ ^ 2 := by
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_add_left ((hm ζ).const_mul _), lintegral_const_mul _ (hm ζ),
      lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hm _),
      lintegral_finsetSum _ fun j _ => hm _]
    simp only [lintegral_enorm_sq_toLp]
  have hS : ENNReal.ofReal (‖sobolevData ζ‖ ^ 2) =
      ‖ζ.toLp 2 volume‖ₑ ^ 2 + ∑ j, ‖(∂_{e j} ζ).toLp 2 volume‖ₑ ^ 2 := by
    rw [norm_sobolevData_sq, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    simp only [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  refine (hbd _ hψ hsupp).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ D
  rw [hS, ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_ofNat]
  set a := ‖ζ.toLp 2 volume‖ₑ ^ 2
  set b := ∑ j, ‖(∂_{e j} ζ).toLp 2 volume‖ₑ ^ 2
  calc (∫⁻ v, ‖cutoffSchwartz R ζ v‖ₑ ^ 2) +
        ∫⁻ v, ENNReal.ofReal (‖fderiv ℝ (cutoffSchwartz R ζ) v‖ ^ 2)
      ≤ a + (c * a + 6 * b) := add_le_add hL2 hH1
    _ ≤ 7 * a + (c * a + 7 * b) := add_le_add (le_mul_of_one_le_left bot_le (by norm_num))
        (add_le_add le_rfl (mul_le_mul_left (by norm_num) b))
    _ = 7 * a + 7 * b + c * a := by ring
    _ ≤ 7 * a + 7 * b + (c * a + c * b) := add_le_add le_rfl le_self_add
    _ = (7 + c) * (a + b) := by ring

end Cutoff

/-! ### The cut-off mode equation in divergence form -/

section ModeSource

section Criterion

variable {d : ℕ}

end Criterion

/-- `χ_R` is a real multiplier, hence symmetric. -/
private theorem inner_cutoffL2_left (R : ℕ) (a b : GaussianVelocitySpace 3) :
    ⟪cutoffL2 R a, b⟫_ℂ = ⟪a, cutoffL2 R b⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cutoffL2 R a, coeFn_cutoffL2 R b] with x ha hb
  rw [ha, hb, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The transport term: `2πi ⟪(v·n) ζ, χ_R f⟫ = ⟪(-2πi v·n) χ_R ζ, f⟫ = ⟪Aₙ (χ_R ζ), f⟫`. -/
private theorem transport_inner_eq (n : Fin 3 → ℤ) (R : ℕ) (ζ : 𝓢(Vel 3, ℂ))
    (f : GaussianVelocitySpace 3) :
    (2 * (Real.pi : ℂ) * Complex.I) *
        ⟪(SchwartzMap.smulLeftCLM ℂ (fun v : Vel 3 => (⟪v, waveVector n⟫_ℝ : ℂ)) ζ).toLp 2 volume,
          cutoffL2 R f⟫_ℂ =
      ⟪(transportSchwartz n (cutoffSchwartz R ζ)).toLp 2 volume, f⟫_ℂ := by
  have ht : Function.HasTemperateGrowth fun v : Vel 3 => (⟪v, waveVector n⟫_ℝ : ℂ) := by
    have : (fun v : Vel 3 => (⟪v, waveVector n⟫_ℝ : ℂ)) =
        (Complex.ofRealCLM.comp ((innerSL ℝ (waveVector n)))) := by
      funext v; simp [real_inner_comm]
    rw [this]; exact ContinuousLinearMap.hasTemperateGrowth _
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(SchwartzMap.smulLeftCLM ℂ (fun v : Vel 3 => (⟪v, waveVector n⟫_ℝ : ℂ))
    ζ).coeFn_toLp 2 volume, coeFn_cutoffL2 R f,
    (transportSchwartz n (cutoffSchwartz R ζ)).coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply ht, transportSchwartz_apply,
    cutoffSchwartz_apply, RCLike.inner_apply, RCLike.inner_apply, smul_eq_mul, transportSymbol,
    real_inner_comm]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The arithmetic of the source bound. -/
private theorem source_bound {G a k F U S T δ : ℝ} (hG0 : 0 ≤ G) (hδ : 0 ≤ δ) (hS : 0 ≤ S)
    (hG : G ≤ a + k * F + U) (hu : U ^ 2 + S ≤ T ^ 2 * δ) :
    G ^ 2 + S ≤ 3 * (1 + k ^ 2 + δ) * (F ^ 2 + T ^ 2 + a ^ 2) := by
  have hG2 : G ^ 2 ≤ 3 * (a ^ 2 + k ^ 2 * F ^ 2 + U ^ 2) := by
    have := pow_le_pow_left₀ hG0 hG 2
    nlinarith [sq_nonneg (a - k * F), sq_nonneg (a - U), sq_nonneg (k * F - U)]
  nlinarith [mul_nonneg hδ (sq_nonneg T), mul_nonneg (sq_nonneg k) (sq_nonneg T),
    mul_nonneg (sq_nonneg k) (sq_nonneg a), mul_nonneg hδ (sq_nonneg a),
    mul_nonneg hδ (sq_nonneg F)]

variable {K : CollisionKernel 3} {χ : SpeedCutoff} {ε : ℝ} {s γ : ℝ} {C : ℝ≥0}

/-- **The cut-off mode equation in Bouchut's divergence form** (the repair of AMSY Lemma 4.1).
For `f ∈ D(Lₙ - K)` with `y = (Lₙ - K) f`, the cut-off `χ_R f` solves the stationary transport
equation at the wave vector `n` with a source `g₀ + ∑ⱼ ∂ⱼ gⱼ`, `g₀, gⱼ ∈ L²`, and
`‖g₀‖² + ∑ⱼ ‖gⱼ‖² ≤ B_R (‖f‖² + ‖T f‖² + ‖y‖²)` with `B_R` independent of `n` and `f`. -/
theorem exists_isStationaryDivSourceTransportMode_cutoffL2
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 ≤ s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (hk : ∀ r > 0, K.kin r = r ^ γ) (R : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : Fin 3 → ℤ) (f : (dissipativeModeOperator K χ ε n).domain),
      ∃ (g₀ : GaussianVelocitySpace 3) (g : Fin 3 → GaussianVelocitySpace 3),
        AveragingLemma.IsStationaryDivSourceTransportMode (waveVector n)
          (cutoffL2 R (f : GaussianVelocitySpace 3)) g₀ g ∧
        ‖g₀‖ ^ 2 + ∑ j, ‖g j‖ ^ 2 ≤ B * (‖(f : GaussianVelocitySpace 3)‖ ^ 2 +
          ‖coreCollisionDifferenceOp K (modeOperatorFormElem (K := K) (n := n) f)‖ ^ 2 +
            ‖dissipativeModeOperator K χ ε n f‖ ^ 2) := by
  obtain ⟨D, hD, hDbd⟩ := exists_complexDirichletForm_cutoffSchwartz_le h hs hs' hγ hk R
  set Kb := gaussianBoundedPart K χ ε
  refine ⟨3 * (1 + ‖Kb‖ ^ 2 + D.toReal), by positivity, fun n f => ?_⟩
  set y := dissipativeModeOperator K χ ε n f
  set f' : (modeOperator K n).domain := ⟨f, f.2⟩
  set Tf := coreCollisionDifferenceOp K (modeOperatorFormElem f')
  have hLn : modeOperator K n f' = y + Kb f := by
    change _ = modeOperator K n f' + (-Kb) (f : GaussianVelocitySpace 3) + _
    simp
  have hmem (ζ : 𝓢(Vel 3, ℂ)) :
      (cutoffSchwartz R ζ).toLp 2 volume ∈ (coreCollisionDifferenceOp K).domain :=
    schwartzCore_le_coreCollisionDifferenceOp_domain h (by norm_num) hs' hγ hk
      (mem_schwartzCore.2 ⟨_, rfl⟩)
  -- the functional `ζ ↦ ⟪T f, T (χ_R ζ)⟫`
  set ι : 𝓢(Vel 3, ℂ) →ₗ[ℂ] (coreCollisionDifferenceOp K).domain :=
    LinearMap.codRestrict _ ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Vel 3))).toLinearMap ∘ₗ
      (cutoffSchwartz R).toLinearMap) hmem
  set ℓ : 𝓢(Vel 3, ℂ) →ₗ[ℂ] ℂ := (innerₛₗ ℂ Tf) ∘ₗ (coreCollisionDifferenceOp K).toFun ∘ₗ ι
  have hℓ (ζ : 𝓢(Vel 3, ℂ)) : ℓ ζ = ⟪Tf, coreCollisionDifferenceOp K (ι ζ)⟫_ℂ := rfl
  have hTι (ζ : 𝓢(Vel 3, ℂ)) :
      ‖coreCollisionDifferenceOp K (ι ζ)‖ ≤ √D.toReal * ‖sobolevData ζ‖ := by
    have h1 : ‖coreCollisionDifferenceOp K (ι ζ)‖ₑ ^ 2 ≤
        D * ENNReal.ofReal (‖sobolevData ζ‖ ^ 2) := by
      rw [enorm_coreCollisionDifferenceOp_sq]
      refine le_of_eq_of_le (complexDirichletForm_congr_ae K ?_) (hDbd ζ)
      exact (cutoffSchwartz R ζ).coeFn_toLp 2 volume
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_pow,
      toReal_enorm] at h2
    rw [← Real.sqrt_sq (norm_nonneg (coreCollisionDifferenceOp K (ι ζ))),
      ← Real.sqrt_sq (norm_nonneg (sobolevData ζ)), ← Real.sqrt_mul ENNReal.toReal_nonneg]
    exact Real.sqrt_le_sqrt h2
  have hbd (ζ : 𝓢(Vel 3, ℂ)) : ‖ℓ ζ‖ ≤ ‖Tf‖ * √D.toReal * ‖sobolevData ζ‖ := by
    rw [hℓ, mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hTι ζ) (norm_nonneg _))
  obtain ⟨u₀, u, hu, hrep⟩ := exists_eq_inner_add_sum_inner_lineDeriv ℓ (by positivity) hbd
  refine ⟨-cutoffL2 R (y + Kb f) - u₀, u, ?_, ?_⟩
  · refine isStationaryDivSourceTransportMode_of_forall_inner fun ζ => ?_
    -- the weak identity with the test function `χ_R ζ`
    have hφ : (cutoffSchwartz R ζ).toLp 2 volume ∈ modeTestSpace K n :=
      schwartzCore_le_modeTestSpace n h (by norm_num) hs' hγ hk (mem_schwartzCore.2 ⟨_, rfl⟩)
    have hw := inner_modeOperator h (by norm_num) hs' hγ hk f' ⟨_, hφ⟩
    have hA : transportOp n ⟨(cutoffSchwartz R ζ).toLp 2 volume, (Submodule.mem_inf.1 hφ).2⟩ =
        (transportSchwartz n (cutoffSchwartz R ζ)).toLp 2 volume :=
      transportOp_toLp n _
    have hT : coreCollisionDifferenceOp K ⟨(cutoffSchwartz R ζ).toLp 2 volume,
        (Submodule.mem_inf.1 hφ).1⟩ = coreCollisionDifferenceOp K (ι ζ) := rfl
    simp only [hA, hT] at hw
    have e1 : ⟪(cutoffSchwartz R ζ).toLp 2 volume, modeOperator K n f'⟫_ℂ =
        ⟪ζ.toLp 2 volume, cutoffL2 R (y + Kb f)⟫_ℂ := by
      have h1 := congrArg (fun z => ⟪(cutoffSchwartz R ζ).toLp 2 volume, z⟫_ℂ) hLn
      refine h1.trans ?_
      have h2 := inner_cutoffL2_left R (ζ.toLp 2 volume) (y + Kb f)
      rw [cutoffL2_toLp] at h2
      exact h2
    replace hw := e1.symm.trans hw
    have hTT := (inner_conj_symm (𝕜 := ℂ) (coreCollisionDifferenceOp K (ι ζ)) Tf).symm.trans
      (congrArg (starRingEnd ℂ) (hrep ζ))
    rw [hTT] at hw
    have htr := transport_inner_eq n R ζ (f : GaussianVelocitySpace 3)
    rw [htr]
    -- pure algebra in the pairings
    generalize cutoffL2 R (y + Kb f) = Y at hw ⊢
    have hff : ((f' : (modeOperator K n).domain) : GaussianVelocitySpace 3) = f := rfl
    rw [hff, map_add, map_sum, inner_conj_symm] at hw
    simp only [inner_conj_symm] at hw
    rw [inner_sub_right, inner_neg_right]
    linear_combination -hw
  · have hχ : ‖cutoffL2 R‖ ≤ 1 :=
      C0Semigroup.norm_mulL2_le _ _ (fun v => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_cutoff_le_one R v) zero_le_one
    have hc : ‖cutoffL2 R (y + Kb f)‖ ≤ ‖y‖ + ‖Kb‖ * ‖(f : GaussianVelocitySpace 3)‖ :=
      ((cutoffL2 R).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hχ).trans
        ((norm_add_le _ _).trans (add_le_add le_rfl (Kb.le_opNorm _))))
    have hg₀ : ‖-cutoffL2 R (y + Kb f) - u₀‖ ≤ ‖y‖ + ‖Kb‖ * ‖(f : GaussianVelocitySpace 3)‖ +
        ‖u₀‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg]
      exact add_le_add hc le_rfl
    have hTD : (‖Tf‖ * √D.toReal) ^ 2 = ‖Tf‖ ^ 2 * D.toReal := by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hTD] at hu
    exact source_bound (norm_nonneg _) ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun j _ => sq_nonneg _) hg₀ hu

end ModeSource

end KineticTheory.Boltzmann.AMSY
