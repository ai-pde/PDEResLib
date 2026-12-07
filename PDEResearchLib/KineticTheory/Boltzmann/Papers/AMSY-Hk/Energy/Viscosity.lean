import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Distribution.TemperedReal
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Space
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Multipliers.Laplacian
import PDEResearchLib.KineticTheory.Basic
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Green.WholeSpace
import PDEResearchLib.Toolkit.MeasureTheory.WeightedLpIntersection
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! # The weighted viscous term of the regularized equation -/

open MeasureTheory PDEResLib FourierTransform
open scoped RealInnerProductSpace InnerProductSpace Laplacian SchwartzMap LineDeriv

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- If `a` is differentiable at `v` and `b` is differentiable at `v`, then the gradient of `fun x
=> a x * b x` at `v` equals `a v • gradient b v + b v • gradient a v`. -/
private theorem gradient_mul_at {a b : V → ℝ} {v : V}
    (ha : DifferentiableAt ℝ a v) (hb : DifferentiableAt ℝ b v) :
    gradient (fun x => a x * b x) v = a v • gradient b v + b v • gradient a v := by
  simp only [gradient, fderiv_fun_mul ha hb, map_add, map_smul]

/-- The norm of `gradient (fun x : V => bracket x ^ r) v` is bounded above by `|r| * bracket v ^
r`. -/
private theorem norm_gradient_bracket_rpow_le (r : ℝ) (v : V) :
    ‖gradient (fun x : V => bracket x ^ r) v‖ ≤ |r| * bracket v ^ r := by
  have hgrad : gradient (fun x : V => bracket x ^ r) v =
      (r * bracket v ^ r / bracket v ^ 2) • v := by
    change (InnerProductSpace.toDual ℝ V).symm
      (fderiv ℝ (fun x : V => bracket x ^ r) v) = _
    rw [(hasFDerivAt_bracket_rpow r v).fderiv, map_smul]
    have he : (InnerProductSpace.toDual ℝ V) v = innerSL ℝ v := by
      ext w
      rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    rw [← he, LinearIsometryEquiv.symm_apply_apply]
  rw [hgrad, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg (bracket_rpow_nonneg v r), abs_of_nonneg (sq_nonneg (bracket v)),
    div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos (bracket_pos v) 2)).mpr
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (bracket_rpow_nonneg v r))
  exact (norm_le_bracket v).trans (by nlinarith [one_le_bracket v, sq_nonneg (bracket v - 1)])

/-- The pointwise weighted viscous energy is bounded by a zeroth-order term and the pairing of the
two weighted gradients. -/
private theorem weighted_viscosity_integrand_le {f : V → ℝ} {v : V}
    (hfD : DifferentiableAt ℝ f v) {r lambda : ℝ} (hLambda : 1 + r ^ 2 ≤ lambda) :
    let q (v : V) := bracket v ^ r
    let u (v : V) := q v * f v
    let g (v : V) := q v ^ 2 * f v
    u v ^ 2 + ‖gradient u v‖ ^ 2 ≤ lambda * u v ^ 2 + ⟪gradient g v, gradient f v⟫ := by
  intro q u g
  have hq : ContDiff ℝ 1 q := (contDiff_bracket_rpow r).of_le (by norm_num)
  have hqD := hq.differentiable one_ne_zero v
  have hgu : gradient u v = q v • gradient f v + f v • gradient q v :=
    gradient_mul_at hqD hfD
  have hgq : gradient (fun x => q x ^ 2) v = (2 * q v) • gradient q v := by
    simp only [pow_two]
    rw [gradient_mul_at hqD hqD, ← add_smul]
    congr 1
    ring
  have hgg : gradient g v =
      q v ^ 2 • gradient f v + (2 * q v * f v) • gradient q v := by
    have hq₂ : DifferentiableAt ℝ (fun x => q x ^ 2) v := hqD.pow 2
    unfold g
    rw [gradient_mul_at hq₂ hfD, hgq, smul_smul]
    congr 2
    ring
  have hprod : ‖gradient u v‖ ^ 2 =
      ⟪gradient g v, gradient f v⟫ + f v ^ 2 * ‖gradient q v‖ ^ 2 := by
    rw [hgu, hgg, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_add_left]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (gradient f v) (gradient q v)]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hbound : f v ^ 2 * ‖gradient q v‖ ^ 2 ≤ r ^ 2 * u v ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_bracket_rpow_le r v) 2
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
    rw [mul_pow, sq_abs]
    simp only [q, u]
    ring
  rw [hprod]
  nlinarith only [hbound, mul_le_mul_of_nonneg_right hLambda (sq_nonneg (u v))]

/-- The velocity-slice bound underlying (7.5) on compactly supported tests.
For a component with energy weight exponent `k`, take `r = k + 3 * m₀`.
The arbitrary positive viscosity factor can be multiplied through the inequality. -/
theorem integral_weighted_viscosity_ge {f : V → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) {r lambda : ℝ} (hLambda : 1 + r ^ 2 ≤ lambda) :
    (∫ v, (bracket v ^ r * f v) ^ 2 +
          ‖gradient (fun w : V => bracket w ^ r * f w) v‖ ^ 2) ≤
        ∫ v, (bracket v ^ r) ^ 2 * f v * (lambda * f v - Δ f v) := by
  let q (v : V) := bracket v ^ r
  let u (v : V) := q v * f v
  let g (v : V) := q v ^ 2 * f v
  change (∫ v, u v ^ 2 + ‖gradient u v‖ ^ 2) ≤
    ∫ v, g v * (lambda * f v - Δ f v)
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hq : ContDiff ℝ 1 q := (contDiff_bracket_rpow r).of_le (by norm_num)
  have hu : ContDiff ℝ 1 u := hq.mul hf₁
  have hg : ContDiff ℝ 1 g := (hq.pow 2).mul hf₁
  have huc : HasCompactSupport u := hfc.mul_left
  have hgc : HasCompactSupport g := hfc.mul_left
  have hgradC {a : V → ℝ} (ha : ContDiff ℝ 1 a) : Continuous (gradient a) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (ha.continuous_fderiv one_ne_zero)
  have hgradS {a : V → ℝ} (ha : HasCompactSupport a) : HasCompactSupport (gradient a) :=
    (ha.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ V).symm) (map_zero _)
  have hU : Integrable (fun v => u v ^ 2) :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport
      (huc.mono fun v hv hz => hv (by simp [hz]))
  have hgradU : Integrable (fun v => ‖gradient u v‖ ^ 2) :=
    ((hgradC hu).norm.pow 2).integrable_of_hasCompactSupport
      ((hgradS huc).mono fun v hv hz => hv (by simp [hz]))
  have hG : Integrable (fun v => ⟪gradient g v, gradient f v⟫) :=
    ((hgradC hg).inner (𝕜 := ℝ) (hgradC hf₁)).integrable_of_hasCompactSupport
      ((hgradS hfc).mono fun v hv hz => hv (by simp [hz]))
  have hΔ : Integrable (fun v => g v * Δ f v) :=
    (hg.continuous.mul hf.continuous_laplacian).integrable_of_hasCompactSupport hgc.mul_right
  have he : (∫ v, g v * (lambda * f v - Δ f v)) =
      ∫ v, lambda * u v ^ 2 + ⟪gradient g v, gradient f v⟫ := by
    have hgf : (fun v => g v * (lambda * f v - Δ f v)) =
        fun v => lambda * u v ^ 2 - g v * Δ f v := by
      funext v
      unfold g u
      ring
    rw [hgf, integral_sub (hU.const_mul _) hΔ,
      Laplace.integral_mul_laplacian_eq_neg_integral_inner_gradient hg hf hfc, sub_neg_eq_add,
      integral_add (hU.const_mul _) hG]
  rw [he]
  refine integral_mono (hU.add hgradU) ((hU.const_mul _).add hG) fun v => ?_
  exact weighted_viscosity_integrand_le (hf₁.differentiable one_ne_zero v) hLambda

/-- `(∫ v, f v * Δ (g : V → ℝ) v)` equals `-∫ v, ⟪gradient f v, gradient g v⟫`. -/
private theorem integral_schwartz_mul_laplacian (f g : 𝓢(V, ℝ)) :
    (∫ v, f v * Δ (g : V → ℝ) v) = -∫ v, ⟪gradient f v, gradient g v⟫ := by
  let b := stdOrthonormalBasis ℝ V
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hdir (v : V) (f : 𝓢(V, ℝ)) (x : V) :
      (∂_{v} f) x = fderiv ℝ f x v := SchwartzMap.lineDerivOp_apply_eq_fderiv v f x
  calc
    _ = ∑ i, ∫ v, f v * (∂_{b i} (∂_{b i} g)) v := by
      simp_rw [← SchwartzMap.laplacian_apply, SchwartzMap.laplacian_eq_sum b,
        sum_apply, Finset.mul_sum]
      exact integral_finsetSum _ fun i _ =>
        (SchwartzMap.pairing L f (∂_{b i} (∂_{b i} g))).integrable
    _ = -∫ v, ∑ i, (∂_{b i} f) v * (∂_{b i} g) v := by
      have hi (i : Fin (Module.finrank ℝ V)) :
          Integrable (fun x => (∂_{b i} f) x * (∂_{b i} g) x) :=
        (SchwartzMap.pairing L (∂_{b i} f) (∂_{b i} g)).integrable
      rw [integral_finsetSum _ (fun i _ => hi i), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ =>
        SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left f (∂_{b i} g) (b i)
    _ = _ := by
      congr 1
      apply integral_congr_ae (ae_of_all _ fun v => ?_)
      simp_rw [hdir]
      exact Laplace.sum_fderiv_mul_eq_inner_gradient b f g v

/-- The viscosity coercivity (7.5) on Schwartz velocity slices, by
integration by parts in the Schwartz class. -/
theorem integral_weighted_viscosity_ge_schwartz (f : 𝓢(V, ℝ)) {r lambda : ℝ}
    (hLambda : 1 + r ^ 2 ≤ lambda) :
    (∫ v, (bracket v ^ r * f v) ^ 2 +
          ‖gradient (fun w : V => bracket w ^ r * f w) v‖ ^ 2) ≤
        ∫ v, (bracket v ^ r) ^ 2 * f v * (lambda * f v - Δ (f : V → ℝ) v) := by
  let u := weightedSchwartzCLM r f
  let g := weightedSchwartzCLM r u
  let Gr (z : 𝓢(V, ℝ)) := (SchwartzMap.fderivCLM ℝ V ℝ z).postcompCLM
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearMap
  have hu (v : V) : u v = bracket v ^ r * f v := weightedSchwartzCLM_apply _ _ _
  have hg (v : V) : g v = (bracket v ^ r) ^ 2 * f v := by
    rw [weightedSchwartzCLM_apply, hu, pow_two, mul_assoc]
  have hGr (z : 𝓢(V, ℝ)) (v : V) : Gr z v = gradient z v := rfl
  have hsq (z : 𝓢(V, ℝ)) : Integrable (fun v => z v ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (z.memLp 2 volume).integrable_norm_pow two_ne_zero
  have hU : Integrable (fun v => ‖gradient u v‖ ^ 2) := by
    simpa only [hGr] using ((Gr u).memLp 2 volume).integrable_norm_pow two_ne_zero
  have hG : Integrable (fun v => ⟪gradient g v, gradient f v⟫) := by
    change Integrable (fun v => ⟪Gr g v, Gr f v⟫)
    exact (SchwartzMap.pairing (innerSL ℝ) (Gr g) (Gr f)).integrable
  have hΔ : Integrable (fun v => g v * Δ (f : V → ℝ) v) := by
    simp_rw [← SchwartzMap.laplacian_apply]
    exact (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) g (Δ f)).integrable
  have he : (∫ v, g v * (lambda * f v - Δ (f : V → ℝ) v)) =
      ∫ v, lambda * u v ^ 2 + ⟪gradient g v, gradient f v⟫ := by
    have hgf : (fun v => g v * (lambda * f v - Δ (f : V → ℝ) v)) =
        fun v => lambda * u v ^ 2 - g v * Δ (f : V → ℝ) v := by
      funext v
      rw [hu, hg]
      ring
    rw [hgf, integral_sub ((hsq u).const_mul _) hΔ, integral_schwartz_mul_laplacian,
      sub_neg_eq_add, integral_add ((hsq u).const_mul _) hG]
  simp_rw [← hu, ← hg]
  rw [he]
  refine integral_mono ((hsq u).add hU) (((hsq u).const_mul _).add hG) fun v => ?_
  simpa only [← funext hu, ← funext hg, ← hu v] using
    weighted_viscosity_integrand_le (f.differentiable v) hLambda

/-- `fun x => ⟪u x, v x⟫_ℂ` is integrable. -/
private theorem integrable_inner_schwartz (u v : 𝓢(V, ℂ)) :
    Integrable (fun x => ⟪u x, v x⟫_ℂ) :=
  (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) v (SchwartzMap.conjCLM u)).integrable.congr
    (ae_of_all _ fun _ => rfl)

/-- `𝓕 (u - ((2 * Real.pi) ^ 2)⁻¹ • Δ u) v` equals `bracketWeight 2 v • 𝓕 u v`. -/
private theorem fourier_schwartz_sub_scaled_laplacian (u : 𝓢(V, ℂ)) (v : V) :
    𝓕 (u - ((2 * Real.pi) ^ 2)⁻¹ • Δ u) v = bracketWeight 2 v • 𝓕 u v := by
  have hc : ((2 * Real.pi) ^ 2)⁻¹ * (-(2 * Real.pi) ^ 2) = (-1 : ℝ) := by
    rw [mul_neg, inv_mul_cancel₀ (by positivity)]
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, smul_smul, hc, neg_smul, one_smul,
    sub_neg_eq_add, FourierAdd.fourier_add, SchwartzMap.fourierMultiplierCLM_apply,
    fourier_fourierInv_eq, add_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  rw [bracketWeight, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  simp only [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
  rfl

/-- The Bessel norm of order one on a smooth slice, in the Fourier
normalization used for the viscous energy space. -/
theorem norm_sq_bessel_one_eq_re_integral_laplacian (u : 𝓢(V, ℂ)) :
    ‖(BesselPotentialSpace.ofSchwartz u : BesselPotentialSpace V ℂ 1 2)‖ ^ 2 =
      ((∫ x, ⟪u x, u x⟫_ℂ) -
        ((((2 * Real.pi) ^ 2)⁻¹ : ℝ) : ℂ) * (∫ x, ⟪u x, (Δ u) x⟫_ℂ)).re := by
  let q := ((2 * Real.pi) ^ 2)⁻¹
  let j := SchwartzMap.fourierMultiplierCLM ℂ (bracketWeight 1) u
  let z := u - q • Δ u
  rw [BesselPotentialSpace.norm_def, BesselPotentialSpace.besselLp_ofSchwartz,
    norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (⟪j.toLp 2 volume, j.toLp 2 volume⟫_ℂ).re = _
  rw [← SchwartzMap.inner_fourier_toL2_eq, SchwartzMap.inner_toL2_toL2_eq (μ := volume)]
  have hE : (∫ x, ⟪𝓕 j x, 𝓕 j x⟫_ℂ) = ∫ x, ⟪𝓕 u x, 𝓕 z x⟫_ℂ := by
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only [j, z]
    rw [fourier_fourierMultiplierCLM_bracketWeight, fourier_schwartz_sub_scaled_laplacian,
      inner_smul_left, inner_smul_right, inner_smul_right, bracketWeight_eq,
      Complex.conj_ofReal, ← mul_assoc]
    have h := congrFun (bracketWeight_mul_bracketWeight (E := V) 1 1) v
    norm_num only [Pi.mul_apply, one_add_one_eq_two] at h
    rw [← bracketWeight_eq, h]
  rw [hE, SchwartzMap.integral_inner_fourier_fourier]
  dsimp only [z]
  simp only [sub_apply, smul_apply, inner_sub_right, ← Complex.coe_smul, inner_smul_right]
  rw [integral_sub (integrable_inner_schwartz u u) ((integrable_inner_schwartz u _).const_mul _),
    integral_const_mul]

/-- `∂_{v} (f.postcompCLM L)` equals `(∂_{v} f).postcompCLM L`. -/
private theorem lineDerivOp_postcomp_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : ℂ →L[ℝ] E) (f : 𝓢(V, ℂ)) (v : V) :
    ∂_{v} (f.postcompCLM L) = (∂_{v} f).postcompCLM L := by
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply]
  exact congrArg (fun A => A v) (L.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv

/-- `Δ (f.postcompCLM L)` equals `(Δ f).postcompCLM L`. -/
theorem laplacian_postcomp_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : ℂ →L[ℝ] E) (f : 𝓢(V, ℂ)) :
    Δ (f.postcompCLM L) = (Δ f).postcompCLM L := by
  let b := stdOrthonormalBasis ℝ V
  rw [SchwartzMap.laplacian_eq_sum b, SchwartzMap.laplacian_eq_sum b]
  ext x
  simp only [sum_apply, lineDerivOp_postcomp_real, SchwartzMap.postcompCLM_apply, map_sum]

/-- `(∫ x, ⟪u x, v x⟫_ℂ).re` equals `(∫ x, (u x).re * (v x).re) + ∫ x, (u x).im * (v x).im`. -/
private theorem integral_re_inner_schwartz (u v : 𝓢(V, ℂ)) :
    (∫ x, ⟪u x, v x⟫_ℂ).re =
      (∫ x, (u x).re * (v x).re) + ∫ x, (u x).im * (v x).im := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hr : Integrable (fun x => (u x).re * (v x).re) :=
    (SchwartzMap.pairing L (u.postcompCLM Complex.reCLM) (v.postcompCLM Complex.reCLM)).integrable
  have hi : Integrable (fun x => (u x).im * (v x).im) :=
    (SchwartzMap.pairing L (u.postcompCLM Complex.imCLM) (v.postcompCLM Complex.imCLM)).integrable
  have h : Integrable (fun x => ⟪u x, v x⟫_ℂ) :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) v (SchwartzMap.conjCLM u)).integrable.congr
      (ae_of_all _ fun _ => rfl)
  have hI := integral_re h
  change (∫ x, (⟪u x, v x⟫_ℂ).re) = (∫ x, ⟪u x, v x⟫_ℂ).re at hI
  rw [← hI, ← integral_add hr hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [RCLike.inner_apply, Complex.mul_re, mul_comm]

/-- `(∫ v, f v ^ 2 + ‖gradient f v‖ ^ 2)` equals `(∫ v, f v * f v) - ∫ v, f v * (Δ f) v`. -/
private theorem integral_add_sq_gradient (f : 𝓢(V, ℝ)) :
    (∫ v, f v ^ 2 + ‖gradient f v‖ ^ 2) =
      (∫ v, f v * f v) - ∫ v, f v * (Δ f) v := by
  let Gr := (SchwartzMap.fderivCLM ℝ V ℝ f).postcompCLM
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearMap
  have h₁ : Integrable (fun v => f v ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (f.memLp 2 volume).integrable_norm_pow two_ne_zero
  have h₂ : Integrable (fun v => ‖gradient f v‖ ^ 2) :=
    (Gr.memLp 2 volume).integrable_norm_pow two_ne_zero
  simp_rw [SchwartzMap.laplacian_apply]
  rw [integral_add h₁ h₂, integral_schwartz_mul_laplacian]
  simp only [pow_two, real_inner_self_eq_norm_mul_norm, sub_neg_eq_add]

/-- The squared complex $H^1$ norm is bounded by the integrated first-order energies of the real
and imaginary parts. -/
private theorem norm_sq_bessel_one_le_re_im_energy (u : 𝓢(V, ℂ)) :
    let f := u.postcompCLM Complex.reCLM
    let g := u.postcompCLM Complex.imCLM
    ‖(BesselPotentialSpace.ofSchwartz u : BesselPotentialSpace V ℂ 1 2)‖ ^ 2 ≤
      (∫ v, f v ^ 2 + ‖gradient f v‖ ^ 2) + ∫ v, g v ^ 2 + ‖gradient g v‖ ^ 2 := by
  intro f g
  have hc : ((2 * Real.pi) ^ 2)⁻¹ ≤ (1 : ℝ) := by
    apply inv_le_one_of_one_le₀
    nlinarith [Real.two_le_pi]
  have hneg (w : 𝓢(V, ℝ)) : (∫ x, w x * (Δ w) x) ≤ 0 := by
    simp_rw [SchwartzMap.laplacian_apply]
    rw [integral_schwartz_mul_laplacian]
    exact neg_nonpos.mpr (integral_nonneg fun x => real_inner_self_nonneg (x := gradient w x))
  rw [norm_sq_bessel_one_eq_re_integral_laplacian, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    integral_re_inner_schwartz u u, integral_re_inner_schwartz u (Δ u),
    integral_add_sq_gradient, integral_add_sq_gradient]
  change (∫ x, f x * f x) + (∫ x, g x * g x) -
    ((2 * Real.pi) ^ 2)⁻¹ *
      ((∫ x, f x * ((Δ u).postcompCLM Complex.reCLM) x) +
        ∫ x, g x * ((Δ u).postcompCLM Complex.imCLM) x) ≤ _
  rw [← laplacian_postcomp_real, ← laplacian_postcomp_real]
  change _ ≤ (∫ x, f x * f x) - (∫ x, f x * (Δ f) x) +
    ((∫ x, g x * g x) - ∫ x, g x * (Δ g) x)
  have h := mul_le_mul_of_nonpos_right hc (add_nonpos (hneg f) (hneg g))
  linarith

/-- `(SchwartzMap.smulLeftCLM ℂ (bracketWeight r) f).postcompCLM L` equals `weightedSchwartzCLM r
(f.postcompCLM L)`. -/
private theorem postcomp_weightedSchwartz (r : ℝ) (L : ℂ →L[ℝ] ℝ) (f : 𝓢(V, ℂ)) :
    (SchwartzMap.smulLeftCLM ℂ (bracketWeight r) f).postcompCLM L =
      weightedSchwartzCLM r (f.postcompCLM L) := by
  ext v
  rw [SchwartzMap.postcompCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight r),
    bracketWeight_eq]
  change L ((bracket v ^ r : ℝ) • f v) = _
  rw [map_smul, weightedSchwartzCLM_apply]
  rfl

/-- The viscous term controls the weighted Bessel (H^1) norm of a
Schwartz Fourier coefficient. The real-slice coercivity (7.5) applies to
its real and imaginary parts. -/
theorem norm_sq_weighted_bessel_one_le_viscosity (f : 𝓢(V, ℂ)) {r lambda : ℝ}
    (hLambda : 1 + r ^ 2 ≤ lambda) :
    ‖(WeightedBesselPotentialSpace.ofSchwartz f :
      WeightedBesselPotentialSpace V ℂ 1 r 2)‖ ^ 2 ≤
      ∫ v, (bracket v ^ r) ^ 2 * ((starRingEnd ℂ) (f v) *
        ((lambda : ℂ) * f v - (Δ f) v)).re := by
  let a := f.postcompCLM Complex.reCLM
  let b := f.postcompCLM Complex.imCLM
  let u := SchwartzMap.smulLeftCLM ℂ (bracketWeight r) f
  rw [WeightedBesselPotentialSpace.norm_def, WeightedBesselPotentialSpace.toBessel_ofSchwartz]
  have h := norm_sq_bessel_one_le_re_im_energy u
  change ‖(BesselPotentialSpace.ofSchwartz u : BesselPotentialSpace V ℂ 1 2)‖ ^ 2 ≤ _
  dsimp only at h
  rw [postcomp_weightedSchwartz, postcomp_weightedSchwartz] at h
  have he (g : 𝓢(V, ℝ)) : (weightedSchwartzCLM r g : V → ℝ) =
      fun v => bracket v ^ r * g v := funext (weightedSchwartzCLM_apply r g)
  rw [he a, he b] at h
  refine h.trans ((add_le_add (integral_weighted_viscosity_ge_schwartz a hLambda)
    (integral_weighted_viscosity_ge_schwartz b hLambda)).trans_eq ?_)
  have hi (g : 𝓢(V, ℝ)) :
      Integrable (fun v => (bracket v ^ r) ^ 2 * g v * (lambda * g v - Δ (g : V → ℝ) v)) := by
    have h := (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
      (weightedSchwartzCLM r (weightedSchwartzCLM r g)) (lambda • g - Δ g)).integrable
        (μ := (volume : Measure V))
    refine h.congr (ae_of_all _ fun v => ?_)
    change weightedSchwartzCLM r (weightedSchwartzCLM r g) v * (lambda • g - Δ g) v = _
    simp only [weightedSchwartzCLM_apply, sub_apply, smul_apply, smul_eq_mul,
      SchwartzMap.laplacian_apply, pow_two]
    ring
  rw [← integral_add (hi a) (hi b)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [← SchwartzMap.laplacian_apply]
  simp only [a, b, laplacian_postcomp_real, SchwartzMap.postcompCLM_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero]
  ring

end KineticTheory.Boltzmann.AMSY
