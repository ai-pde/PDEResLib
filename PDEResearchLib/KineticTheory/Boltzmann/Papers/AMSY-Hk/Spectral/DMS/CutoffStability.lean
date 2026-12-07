import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.LinearizedGap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.CutoffCommutator
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.Constructions.Multiplication
import PDEResearchLib.KineticTheory.Landau.CoercivityDensity

/-!
# Stability of the form domain of `L(µ)` under velocity cutoffs

The form domain `D(T)` of `-L(µ) = T†T` is the closure of the Schwartz functions in the graph
norm of the collision difference `T` (`coreCollisionDifferenceOp`). This file shows that it is
stable under the smooth velocity cutoffs `χₙ(v) = χ(v / (n + 1))` (`Landau.cutoff`), with a bound
uniform in `n`:

  `‖T (χₙ f)‖² ≤ M (‖T f‖² + ‖f‖²)`,

and that `χₙ f → f` in `L²`. It is the step that removes the moment restriction `γ + 2s ≥ 1`
from the dissipativity of the Fourier modes of `L(µ) - v · ∇ₓ` (`ModeGeneration`): `χₙ f` has
bounded velocity support, so it is a test function of the weak mode operator for every
form-domain element `f`, whatever its moments.

The bound combines three estimates:

* the Dirichlet form under a cutoff (`exists_linearizedDirichletForm_mul_le`, real and imaginary
  parts): `D(χ g) ≤ A D(g) + B ∫ ⟨v⟩^{γ+2s} |g|²`;
* the weighted spectral gap on `D(T)` (`exists_weighted_spectralGap`) and the Gaussian decay of
  the macroscopic part: `∫ ⟨v⟩^{γ+2s} |g|² ≤ C (‖T g‖² + ‖g‖²)`
  (`exists_lintegral_bracket_rpow_le`);
* closedness of `T`: Schwartz approximants `φₖ → f` give `χₙ φₖ` Schwartz, and
  `Δ(χₙ φₖ) → Δ(χₙ f)` by the bound applied to `f - φₖ`.

## Main definitions

* `cutoffL2 n`: multiplication by `χₙ` on the Gaussian velocity space.

## Main results

* `exists_lintegral_bracket_rpow_le`: `∫ ⟨v⟩^{γ+2s} |g|² ≤ C (‖T g‖² + ‖g‖²)` on `D(T)`;
* `exists_complexDirichletForm_mul_le`: the cutoff estimate for complex inputs;
* `exists_abs_cutoff_sub_le`: the cutoffs are Lipschitz uniformly in `n`;
* `exists_seq_schwartz_tendsto`: graph-norm Schwartz approximation in `D(T)`;
* `exists_cutoffL2_mem_domain`: `χₙ f ∈ D(T)` with the uniform bound;
* `tendsto_cutoffL2`: `χₙ f → f` in `L²`.
-/

open MeasureTheory Filter Set PDEResLib LinearPMap Complex
open scoped ENNReal NNReal SchwartzMap InnerProductSpace Topology ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-! ### The macroscopic part in weighted `L²` -/

/-- The norm of `macroBasisL2 i` equals one. -/
theorem norm_macroBasisL2 (i : HydroIdx 3) : ‖macroBasisL2 i‖ = 1 := by
  have h := inner_macroBasisL2 (d := 3) (by norm_num) i i
  rw [if_pos rfl] at h
  have h' : ‖macroBasisL2 i‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]; simp
  nlinarith [norm_nonneg (macroBasisL2 i)]

/-- For almost every `v` with respect to `(volume : Measure (Vel 3))`, the norm of `(macroProjL2 g
: Vel 3 → ℂ) v` is bounded above by `‖g‖ * ∑ i, |macroBasis 0 1 i v|`. -/
private theorem ae_norm_macroProjL2_le (g : GaussianVelocitySpace 3) :
    ∀ᵐ v ∂(volume : Measure (Vel 3)), ‖(macroProjL2 g : Vel 3 → ℂ) v‖ ≤
      ‖g‖ * ∑ i, |macroBasis 0 1 i v| := by
  rw [macroProjL2_apply]
  have hsum := Lp.coeFn_finsetSum Finset.univ
    (fun i : HydroIdx 3 => ⟪macroBasisL2 i, g⟫_ℂ • macroBasisL2 i)
  have hsm : ∀ᵐ v ∂volume, ∀ i : HydroIdx 3,
      (⟪macroBasisL2 i, g⟫_ℂ • macroBasisL2 i : GaussianVelocitySpace 3) v =
        ⟪macroBasisL2 i, g⟫_ℂ * (macroBasis 0 1 i v : ℂ) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_smul ⟪macroBasisL2 i, g⟫_ℂ (macroBasisL2 i),
      coeFn_macroBasisL2 i] with v h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [hsum, hsm] with v h1 h2
  rw [h1, Finset.sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc ‖⟪macroBasisL2 i, g⟫_ℂ‖ ≤ ‖macroBasisL2 i‖ * ‖g‖ := norm_inner_le_norm _ _
    _ = ‖g‖ := by rw [norm_macroBasisL2, one_mul]

/-- `fun v : Vel 3 => (1 + ‖v‖) ^ N * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2` is continuous and grows at
most polynomially in velocity. -/
private theorem polyGrowth_macro_weight (N : ℕ) :
    PolyGrowth fun v : Vel 3 => (1 + ‖v‖) ^ N * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2 :=
  (((PolyGrowth.const 1).add PolyGrowth.id.norm).pow N).mul
    ((PolyGrowth.sum Finset.univ fun i _ => (polyGrowth_hydroPoly i).norm).pow 2)

/-- `∫⁻ v : Vel 3, ENNReal.ofReal (maxwellian 1 0 1 v * ((1 + ‖v‖) ^ N * (∑ i, ‖hydroPoly 0 1 i
v‖) ^ 2))` is finite. -/
private theorem lintegral_macro_weight_ne_top (N : ℕ) :
    ∫⁻ v : Vel 3, ENNReal.ofReal (maxwellian 1 0 1 v *
      ((1 + ‖v‖) ^ N * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2)) ≠ ⊤ :=
  ((polyGrowth_macro_weight N).integrable_maxwellian_mul one_pos).lintegral_lt_top.ne

/-- `(∑ i, |macroBasis 0 1 i v|) ^ 2` equals `maxwellian 1 0 1 v * (∑ i, ‖hydroPoly 0 1 i v‖) ^
2`. -/
private theorem sum_abs_macroBasis_sq (v : Vel 3) :
    (∑ i, |macroBasis 0 1 i v|) ^ 2 = maxwellian 1 0 1 v * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2 := by
  have hM := maxwellian_nonneg (u := (0 : Vel 3)) zero_le_one zero_le_one v
  have : ∑ i, |macroBasis 0 1 i v| = (∑ i, ‖hydroPoly 0 1 i v‖) * √(maxwellian 1 0 1 v) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [macroBasis, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  rw [this, mul_pow, Real.sq_sqrt hM, mul_comm]

/-- **The form domain lies in `L²(⟨v⟩^{γ+2s})`**: `∫ ⟨v⟩^{γ+2s} |g|² ≤ C (‖T g‖² + ‖g‖²)`. The
microscopic part is weighted by the spectral gap (`exists_weighted_spectralGap`), the
macroscopic part is Gaussian. -/
theorem exists_lintegral_bracket_rpow_le {K : CollisionKernel 3} {γ s a c : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : (coreCollisionDifferenceOp K).domain,
      ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2 * s)) *
          ‖((g : GaussianVelocitySpace 3) : Vel 3 → ℂ) v‖ₑ ^ 2 ≤
        C * (‖coreCollisionDifferenceOp K g‖ₑ ^ 2 + ‖(g : GaussianVelocitySpace 3)‖ₑ ^ 2) := by
  obtain ⟨D, hD, hW⟩ := exists_weighted_spectralGap hs hs' hγ ha haπ hc hk hlow
  set p := γ + 2 * s
  set N := ⌈p⌉₊
  set CM := ∫⁻ v : Vel 3, ENNReal.ofReal (maxwellian 1 0 1 v *
      ((1 + ‖v‖) ^ N * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2))
  refine ⟨2 * D + 2 * CM, ?_, fun g => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hD,
      ENNReal.mul_ne_top (by norm_num) (lintegral_macro_weight_ne_top N)⟩
  set g₀ : GaussianVelocitySpace 3 := ↑g
  set u : GaussianVelocitySpace 3 := g₀ - macroProjL2 g₀
  have hpt : ∀ᵐ v ∂(volume : Measure (Vel 3)),
      ENNReal.ofReal (bracket v ^ p) * ‖(g₀ : Vel 3 → ℂ) v‖ₑ ^ 2 ≤
        2 * (ENNReal.ofReal (bracket v ^ p) * ‖(u : Vel 3 → ℂ) v‖ₑ ^ 2) +
          2 * (‖g₀‖ₑ ^ 2 * ENNReal.ofReal (maxwellian 1 0 1 v *
            ((1 + ‖v‖) ^ N * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2))) := by
    filter_upwards [Lp.coeFn_sub g₀ (macroProjL2 g₀), ae_norm_macroProjL2_le g₀] with v hu hP
    have hb1 : 1 ≤ bracket v := one_le_bracket v
    have hb0 : 0 ≤ bracket v ^ p := Real.rpow_nonneg (by linarith) _
    have hb2 : bracket v ^ p ≤ (1 + ‖v‖) ^ N := by
      calc bracket v ^ p ≤ bracket v ^ (N : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hb1 (Nat.le_ceil p)
        _ = bracket v ^ N := Real.rpow_natCast _ _
        _ ≤ (1 + ‖v‖) ^ N := pow_le_pow_left₀ (by linarith) (bracket_le_one_add v) N
    have hsplit : (g₀ : Vel 3 → ℂ) v = (u : Vel 3 → ℂ) v + (macroProjL2 g₀ : Vel 3 → ℂ) v := by
      rw [hu, Pi.sub_apply, sub_add_cancel]
    set x := ‖(u : Vel 3 → ℂ) v‖ with hx
    set y := ‖(macroProjL2 g₀ : Vel 3 → ℂ) v‖
    have hgx : ‖(g₀ : Vel 3 → ℂ) v‖ ≤ x + y := by rw [hsplit]; exact norm_add_le _ _
    have hM := sum_abs_macroBasis_sq v
    have hy2 : y ^ 2 ≤ ‖g₀‖ ^ 2 * (maxwellian 1 0 1 v * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2) := by
      rw [← hM, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hP 2
    have hM0 : 0 ≤ maxwellian 1 0 1 v * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2 :=
      mul_nonneg (maxwellian_nonneg zero_le_one zero_le_one v) (sq_nonneg _)
    have hreal : bracket v ^ p * ‖(g₀ : Vel 3 → ℂ) v‖ ^ 2 ≤
        2 * (bracket v ^ p * x ^ 2) + 2 * (‖g₀‖ ^ 2 *
          (maxwellian 1 0 1 v * ((1 + ‖v‖) ^ N * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2))) := by
      have hsq : ‖(g₀ : Vel 3 → ℂ) v‖ ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
        nlinarith [norm_nonneg ((g₀ : Vel 3 → ℂ) v), sq_nonneg (x - y), norm_nonneg
          ((u : Vel 3 → ℂ) v), norm_nonneg ((macroProjL2 g₀ : Vel 3 → ℂ) v)]
      have e1 : bracket v ^ p * ‖(g₀ : Vel 3 → ℂ) v‖ ^ 2 ≤
          bracket v ^ p * (2 * x ^ 2 + 2 * y ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hb0
      have e3 : bracket v ^ p * y ^ 2 ≤ (1 + ‖v‖) ^ N * (‖g₀‖ ^ 2 *
          (maxwellian 1 0 1 v * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2)) :=
        mul_le_mul hb2 hy2 (sq_nonneg _) (by positivity)
      have e4 : (1 + ‖v‖) ^ N * (‖g₀‖ ^ 2 *
          (maxwellian 1 0 1 v * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2)) =
          ‖g₀‖ ^ 2 * (maxwellian 1 0 1 v * ((1 + ‖v‖) ^ N * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2)) := by
        ring
      nlinarith
    have hM0' : 0 ≤ maxwellian 1 0 1 v * ((1 + ‖v‖) ^ N * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2) := by
      have := maxwellian_nonneg (u := (0 : Vel 3)) zero_le_one zero_le_one v
      positivity
    calc ENNReal.ofReal (bracket v ^ p) * ‖(g₀ : Vel 3 → ℂ) v‖ₑ ^ 2
        = ENNReal.ofReal (bracket v ^ p * ‖(g₀ : Vel 3 → ℂ) v‖ ^ 2) := by
          rw [ENNReal.ofReal_mul hb0, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ ENNReal.ofReal (2 * (bracket v ^ p * x ^ 2) + 2 * (‖g₀‖ ^ 2 *
          (maxwellian 1 0 1 v * ((1 + ‖v‖) ^ N * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2)))) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = 2 * ENNReal.ofReal (bracket v ^ p * x ^ 2) + 2 * ENNReal.ofReal (‖g₀‖ ^ 2 *
          (maxwellian 1 0 1 v * ((1 + ‖v‖) ^ N * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2))) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_mul (p := 2) (by norm_num),
            ENNReal.ofReal_ofNat]
      _ = _ := by
          rw [ENNReal.ofReal_mul hb0, ENNReal.ofReal_mul (sq_nonneg _),
            hx, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
            ofReal_norm, ofReal_norm]
  have hmeas : AEMeasurable (fun v : Vel 3 => ENNReal.ofReal (maxwellian 1 0 1 v *
      ((1 + ‖v‖) ^ N * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2))) volume :=
    ((polyGrowth_macro_weight N).integrable_maxwellian_mul one_pos).1.aemeasurable.ennreal_ofReal
  calc ∫⁻ v, ENNReal.ofReal (bracket v ^ p) * ‖(g₀ : Vel 3 → ℂ) v‖ₑ ^ 2
      ≤ ∫⁻ v, (2 * (ENNReal.ofReal (bracket v ^ p) * ‖(u : Vel 3 → ℂ) v‖ₑ ^ 2) +
          2 * (‖g₀‖ₑ ^ 2 * ENNReal.ofReal (maxwellian 1 0 1 v *
            ((1 + ‖v‖) ^ N * (∑ i, ‖hydroPoly 0 1 i v‖) ^ 2)))) := lintegral_mono_ae hpt
    _ ≤ 2 * (D * ‖coreCollisionDifferenceOp K g‖ₑ ^ 2) + 2 * (‖g₀‖ₑ ^ 2 * CM) := by
        rw [lintegral_add_right' _ ((hmeas.const_mul _).const_mul _),
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
        gcongr
        rw [enorm_coreCollisionDifferenceOp_sq]
        exact hW g
    _ ≤ (2 * D + 2 * CM) * (‖coreCollisionDifferenceOp K g‖ₑ ^ 2 + ‖g₀‖ₑ ^ 2) := by
        rw [add_mul, mul_add, mul_add]
        have e1 : 2 * (D * ‖coreCollisionDifferenceOp K g‖ₑ ^ 2) =
            2 * D * ‖coreCollisionDifferenceOp K g‖ₑ ^ 2 := by ring
        have e2 : 2 * (‖g₀‖ₑ ^ 2 * CM) = 2 * CM * ‖g₀‖ₑ ^ 2 := by ring
        rw [e1, e2]
        exact add_le_add (le_add_right le_rfl) (le_add_left le_rfl)

/-! ### The cutoff estimate for complex inputs -/

/-- **The Dirichlet form under a velocity cutoff**, complex inputs:
`D(χ g) ≤ A D(g) + B ∫ ⟨v⟩^{γ+2s} |g|²`, through the real and imaginary parts. -/
theorem exists_complexDirichletForm_mul_le {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : -3 < γ)
    (hk : ∀ r > 0, K.kin r = r ^ γ) {L : ℝ} (hL : 0 < L) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ {χ : Vel 3 → ℝ} {g : Vel 3 → ℂ}, Measurable χ →
      Measurable g → (∀ v, |χ v| ≤ 1) → (∀ v w, |χ v - χ w| ≤ L * ‖v - w‖) →
      complexDirichletForm K (fun v => (χ v : ℂ) * g v) ≤
        A * complexDirichletForm K g +
          B * ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2 * s)) * ‖g v‖ₑ ^ 2 := by
  obtain ⟨A, B, hA, hB, hbd⟩ := exists_linearizedDirichletForm_mul_le h hs hs' hγ hk hL
  refine ⟨A, B, hA, hB, fun {χ g} hχ hg hχ1 hχL => ?_⟩
  have hre := hbd hχ (Complex.measurable_re.comp hg) hχ1 hχL
  have him := hbd hχ (Complex.measurable_im.comp hg) hχ1 hχL
  have hχg : Measurable fun v => (χ v : ℂ) * g v :=
    (Complex.measurable_ofReal.comp hχ).mul hg
  have hrw : (fun v => ((χ v : ℂ) * g v).re) = fun v => χ v * (g v).re := by
    funext v; rw [Complex.re_ofReal_mul]
  have hiw : (fun v => ((χ v : ℂ) * g v).im) = fun v => χ v * (g v).im := by
    funext v; rw [Complex.im_ofReal_mul]
  have hW : ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2 * s)) * ‖g v‖ₑ ^ 2 =
      weightedVelocityEnergy (γ + 2 * s) (fun v => (g v).re) +
        weightedVelocityEnergy (γ + 2 * s) (fun v => (g v).im) := by
    unfold weightedVelocityEnergy
    have hm1 : Measurable fun v : Vel 3 =>
        ENNReal.ofReal (bracket v ^ (γ + 2 * s) * (fun v => (g v).re) v ^ 2) :=
      ((continuous_bracket_rpow _).measurable.mul
        ((Complex.measurable_re.comp hg).pow_const 2)).ennreal_ofReal
    rw [← lintegral_add_left hm1]
    refine lintegral_congr fun v => ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _))
      (mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _)), ← mul_add, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
      Complex.sq_norm, Complex.normSq_apply]
    ring_nf
  rw [complexDirichletForm_eq K hχg, complexDirichletForm_eq K hg, hrw, hiw, hW]
  calc linearizedDirichletForm K (fun v => χ v * (g v).re) +
        linearizedDirichletForm K (fun v => χ v * (g v).im)
      ≤ (A * linearizedDirichletForm K (fun v => (g v).re) +
          B * weightedVelocityEnergy (γ + 2 * s) (fun v => (g v).re)) +
        (A * linearizedDirichletForm K (fun v => (g v).im) +
          B * weightedVelocityEnergy (γ + 2 * s) (fun v => (g v).im)) := add_le_add hre him
    _ = _ := by ring

/-! ### The velocity cutoffs

The cutoffs `χₙ(v) = χ(v / (n + 1))` of `Landau.cutoff` (`KineticTheory/Landau/CoercivityDensity`):
smooth, compactly supported, `0 ≤ χₙ ≤ 1`, with uniformly bounded gradients. -/

/-- The absolute value of `Landau.cutoff n v` is bounded above by `1`. -/
theorem abs_cutoff_le_one (n : ℕ) (v : Vel 3) : |Landau.cutoff n v| ≤ 1 := by
  rw [abs_of_nonneg (Landau.cutoff_nonneg n v)]
  exact Landau.cutoff_le_one n v

/-- The cutoffs are Lipschitz, uniformly in `n`. -/
theorem exists_abs_cutoff_sub_le :
    ∃ L : ℝ, 0 < L ∧ ∀ (n : ℕ) (v w : Vel 3),
      |Landau.cutoff n v - Landau.cutoff n w| ≤ L * ‖v - w‖ := by
  obtain ⟨B, hB, hbd⟩ := Landau.exists_norm_fderiv_cutoff_le (d := 3)
  refine ⟨B + 1, by positivity, fun n v w => ?_⟩
  have hlip : LipschitzWith ⟨B + 1, by positivity⟩ (Landau.cutoff (d := 3) n) :=
    lipschitzWith_of_nnnorm_fderiv_le ((Landau.contDiff_cutoff n).differentiable (by simp))
      fun x => by
        change ‖fderiv ℝ (Landau.cutoff n) x‖ ≤ B + 1
        linarith [hbd n x]
  have := hlip.dist_le_mul v w
  rwa [Real.dist_eq, dist_eq_norm] at this

/-- For large `n`, `χₙ(v) = 1`. -/
theorem eventually_cutoff_eq_one (v : Vel 3) : ∀ᶠ n : ℕ in atTop, Landau.cutoff n v = 1 :=
  (Landau.cutoff_eventually_one v).mono fun _ hn => hn.self_of_nhds

/-- The complexified cutoff is smooth with compact support, so it multiplies Schwartz
functions. -/
theorem hasTemperateGrowth_cutoff (n : ℕ) :
    Function.HasTemperateGrowth fun v : Vel 3 => (Landau.cutoff n v : ℂ) :=
  HasCompactSupport.hasTemperateGrowth
    ((Landau.hasCompactSupport_cutoff n).comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (Landau.contDiff_cutoff n))

/-- Multiplication by the cutoff `χₙ` on the Gaussian velocity space. -/
def cutoffL2 (n : ℕ) : GaussianVelocitySpace 3 →L[ℂ] GaussianVelocitySpace 3 :=
  C0Semigroup.mulL2 (fun v => (Landau.cutoff n v : ℂ))
    (Complex.continuous_ofReal.comp (Landau.contDiff_cutoff n).continuous).aestronglyMeasurable
    1 fun v => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_cutoff_le_one n v

/-- `(cutoffL2 n f : Vel 3 → ℂ)` agrees with the map `fun v => (Landau.cutoff n v : ℂ) * f v`
almost everywhere with respect to `volume`. -/
theorem coeFn_cutoffL2 (n : ℕ) (f : GaussianVelocitySpace 3) :
    (cutoffL2 n f : Vel 3 → ℂ) =ᵐ[volume] fun v => (Landau.cutoff n v : ℂ) * f v :=
  C0Semigroup.coeFn_mulL2 _ _ _ _ f

/-- If `f ∈ schwartzCore 3`, then `cutoffL2 n f` belongs to `schwartzCore 3`. -/
theorem cutoffL2_mem_schwartzCore (n : ℕ) {f : GaussianVelocitySpace 3}
    (hf : f ∈ schwartzCore 3) : cutoffL2 n f ∈ schwartzCore 3 := by
  obtain ⟨φ, rfl⟩ := mem_schwartzCore.1 hf
  refine mem_schwartzCore.2 ⟨SchwartzMap.smulLeftCLM ℂ (fun v => (Landau.cutoff n v : ℂ)) φ,
    Lp.ext ?_⟩
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM ℂ
    (fun v => (Landau.cutoff n v : ℂ)) φ) 2 volume, coeFn_cutoffL2 n (φ.toLp 2 volume),
    φ.coeFn_toLp 2 volume] with v h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutoff n),
    smul_eq_mul]

/-- **`χₙ f → f`** in `L²` (dominated convergence). -/
theorem tendsto_cutoffL2 (f : GaussianVelocitySpace 3) :
    Tendsto (fun n : ℕ => cutoffL2 n f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hF (n : ℕ) : ∀ᵐ v ∂(volume : Measure (Vel 3)),
      ‖((cutoffL2 n f - f : GaussianVelocitySpace 3) : Vel 3 → ℂ) v‖ₑ ^ 2 =
        ‖((Landau.cutoff n v : ℂ) - 1) * f v‖ₑ ^ 2 := by
    filter_upwards [Lp.coeFn_sub (cutoffL2 n f) f, coeFn_cutoffL2 n f] with v h1 h2
    rw [h1, Pi.sub_apply, h2, sub_mul, one_mul]
  have hlim : Tendsto (fun n : ℕ => ∫⁻ v, ‖((Landau.cutoff n v : ℂ) - 1) * f v‖ₑ ^ 2) atTop
      (𝓝 (∫⁻ _ : Vel 3, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun v => ‖f v‖ₑ ^ 2)
      (fun n => ((((Complex.continuous_ofReal.comp (Landau.contDiff_cutoff n).continuous).sub
        continuous_const).measurable.mul (Lp.stronglyMeasurable f).measurable).enorm.pow_const
          2)) (fun n => Eventually.of_forall fun v => ?_)
      (lintegral_enorm_sq_lt_top_of_memLp (Lp.memLp f)).ne (Eventually.of_forall fun v => ?_)
    · dsimp only
      rw [enorm_mul]
      refine pow_le_pow_left₀ bot_le ?_ 2
      refine mul_le_of_le_one_left bot_le ?_
      rw [← ofReal_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, ENNReal.ofReal_le_one, abs_le]
      constructor <;> linarith [Landau.cutoff_nonneg n v, Landau.cutoff_le_one n v]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_cutoff_eq_one v] with n hn
      rw [hn, Complex.ofReal_one, sub_self, zero_mul, enorm_zero, zero_pow two_ne_zero]
  rw [lintegral_zero] at hlim
  have hsq : Tendsto (fun n : ℕ => ‖cutoffL2 n f - f‖ₑ ^ 2) atTop (𝓝 0) := by
    refine hlim.congr fun n => ?_
    rw [← lintegral_enorm_sq_eq_enorm_sq]
    exact (lintegral_congr_ae (hF n)).symm
  have hen : Tendsto (fun n : ℕ => ‖cutoffL2 n f - f‖ₑ) atTop (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hsq
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hen
  simpa only [Function.comp_def, toReal_enorm, ENNReal.toReal_zero] using this

/-! ### Approximation by Schwartz functions -/

/-- Every element of the form domain is a graph-norm limit of Schwartz functions. -/
theorem exists_seq_schwartz_tendsto {d : ℕ} (K : CollisionKernel d)
    (f : (coreCollisionDifferenceOp K).domain) :
    ∃ φ : ℕ → (coreCollisionDifferenceOp K).domain,
      (∀ k, ((φ k : GaussianVelocitySpace d)) ∈ schwartzCore d) ∧
      Tendsto (fun k => ((φ k : GaussianVelocitySpace d))) atTop
        (𝓝 (f : GaussianVelocitySpace d)) ∧
      Tendsto (fun k => coreCollisionDifferenceOp K (φ k)) atTop
        (𝓝 (coreCollisionDifferenceOp K f)) := by
  set R := (collisionDifferenceOp K).domRestrict (schwartzCore d)
  have hR := isClosable_domRestrict_schwartzCore K
  have hmem : ((f : GaussianVelocitySpace d), coreCollisionDifferenceOp K f) ∈
      R.graph.topologicalClosure := by
    rw [hR.graph_closure_eq_closure_graph]
    exact (coreCollisionDifferenceOp K).mem_graph f
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hmem
  obtain ⟨x, hx, hlim⟩ := hmem
  choose y hy using fun k => (R.mem_graph_iff).1 (hx k)
  have hle : R ≤ coreCollisionDifferenceOp K := le_closure R
  refine ⟨fun k => ⟨y k, hle.1 (y k).2⟩, fun k => (Submodule.mem_inf.1 (y k).2).1, ?_, ?_⟩
  · have := (continuous_fst.tendsto _).comp hlim
    refine this.congr fun k => ?_
    exact (hy k).1.symm
  · have := (continuous_snd.tendsto _).comp hlim
    refine this.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [← (hy k).2]
    exact hle.2 rfl

/-! ### Stability of the form domain -/

/-- `MemLp` of the collision difference from finite energy. -/
private theorem mem_collisionDifferenceDomain_of_ne_top {K : CollisionKernel 3}
    {g : GaussianVelocitySpace 3} (hg : complexDirichletForm K (g : Vel 3 → ℂ) ≠ ⊤) :
    g ∈ collisionDifferenceDomain K := by
  have hsm := Lp.aestronglyMeasurable g
  have hm : Measurable (collisionDifference (hsm.mk _)) :=
    measurable_pairDifference measurable_sqrt_stdMaxwellian hsm.stronglyMeasurable_mk.measurable
  have hae : collisionDifference (g : Vel 3 → ℂ) =ᵐ[K.collisionMeasure]
      collisionDifference (hsm.mk _) :=
    ae_pairDifference_congr K _ hsm.ae_eq_mk
  have h4 : ∫⁻ x, ‖collisionDifference (g : Vel 3 → ℂ) x‖ₑ ^ 2 ∂K.collisionMeasure < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => hg ?_
    rw [complexDirichletForm, htop, ENNReal.mul_top (by norm_num)]
  refine ⟨hm.aestronglyMeasurable.congr hae.symm, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h4

set_option maxHeartbeats 800000 in
/-- The closure step: an energy bound for `χ_R g` on the whole form domain puts `χ_R f` in the
form domain, with the same bound. -/
private theorem exists_cutoffL2_mem_domain_of_le {K : CollisionKernel 3} (R : ℕ)
    {α β : ℝ≥0∞} (hα : α ≠ ⊤) (hβ : β ≠ ⊤)
    (hkey : ∀ g : (coreCollisionDifferenceOp K).domain,
      complexDirichletForm K (cutoffL2 R (g : GaussianVelocitySpace 3) : Vel 3 → ℂ) ≤
        α * ‖coreCollisionDifferenceOp K g‖ₑ ^ 2 + β * ‖(g : GaussianVelocitySpace 3)‖ₑ ^ 2)
    (f : (coreCollisionDifferenceOp K).domain) :
    ∃ hf : cutoffL2 R (f : GaussianVelocitySpace 3) ∈ (coreCollisionDifferenceOp K).domain,
      ‖coreCollisionDifferenceOp K ⟨_, hf⟩‖ₑ ^ 2 ≤
        α * ‖coreCollisionDifferenceOp K f‖ₑ ^ 2 + β * ‖(f : GaussianVelocitySpace 3)‖ₑ ^ 2 := by
  have htop (g : (coreCollisionDifferenceOp K).domain) :
      α * ‖coreCollisionDifferenceOp K g‖ₑ ^ 2 + β * ‖(g : GaussianVelocitySpace 3)‖ₑ ^ 2 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hα (ENNReal.pow_ne_top enorm_ne_top),
      ENNReal.mul_ne_top hβ (ENNReal.pow_ne_top enorm_ne_top)⟩
  have hmax (g : (coreCollisionDifferenceOp K).domain) :
      cutoffL2 R (g : GaussianVelocitySpace 3) ∈ collisionDifferenceDomain K :=
    mem_collisionDifferenceDomain_of_ne_top (ne_top_of_le_ne_top (htop g) (hkey g))
  obtain ⟨φ, hφS, hφ1, hφ2⟩ := exists_seq_schwartz_tendsto K f
  have hcore (k : ℕ) : cutoffL2 R (φ k : GaussianVelocitySpace 3) ∈
      (coreCollisionDifferenceOp K).domain :=
    (le_closure _).1 ⟨cutoffL2_mem_schwartzCore R (hφS k), hmax (φ k)⟩
  have hTk (k : ℕ) : coreCollisionDifferenceOp K ⟨_, hcore k⟩ =
      collisionDifferenceOp K ⟨_, hmax (φ k)⟩ :=
    (coreCollisionDifferenceOp_le K).2 rfl
  have hdiff (k : ℕ) : ‖collisionDifferenceOp K ⟨_, hmax f⟩ -
      coreCollisionDifferenceOp K ⟨_, hcore k⟩‖ₑ ^ 2 ≤
        α * ‖coreCollisionDifferenceOp K (f - φ k)‖ₑ ^ 2 +
          β * ‖((f - φ k : (coreCollisionDifferenceOp K).domain) :
            GaussianVelocitySpace 3)‖ₑ ^ 2 := by
    rw [hTk, ← LinearPMap.map_sub]
    have hsub : (⟨cutoffL2 R f, hmax f⟩ : (collisionDifferenceOp K).domain) -
        ⟨_, hmax (φ k)⟩ = ⟨_, hmax (f - φ k)⟩ := by
      ext1
      simp only [Submodule.coe_sub]
      exact (_root_.map_sub (cutoffL2 R) _ _).symm
    rw [hsub, enorm_collisionDifferenceOp_sq]
    exact hkey (f - φ k)
  have hlim : Tendsto (fun k => α * ‖coreCollisionDifferenceOp K (f - φ k)‖ₑ ^ 2 +
      β * ‖((f - φ k : (coreCollisionDifferenceOp K).domain) : GaussianVelocitySpace 3)‖ₑ ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ‖coreCollisionDifferenceOp K (f - φ k)‖ₑ) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hφ2)
      simp only [ENNReal.ofReal_zero, ofReal_norm] at this
      refine this.congr fun k => ?_
      rw [LinearPMap.map_sub, enorm_sub_rev]
    have h2 : Tendsto (fun k => ‖((f - φ k : (coreCollisionDifferenceOp K).domain) :
        GaussianVelocitySpace 3)‖ₑ) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hφ1)
      simp only [ENNReal.ofReal_zero, ofReal_norm] at this
      refine this.congr fun k => ?_
      rw [Submodule.coe_sub, enorm_sub_rev]
    have := (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow h1 (n := 2)) (Or.inr hα)).add
      (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow h2 (n := 2)) (Or.inr hβ))
    have h0 : α * (0 : ℝ≥0∞) ^ 2 + β * 0 ^ 2 = 0 := by
      rw [zero_pow two_ne_zero, mul_zero, mul_zero, add_zero]
    rwa [h0] at this
  have hTy : Tendsto (fun k => coreCollisionDifferenceOp K ⟨_, hcore k⟩) atTop
      (𝓝 (collisionDifferenceOp K ⟨_, hmax f⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k => ‖collisionDifferenceOp K ⟨_, hmax f⟩ -
        coreCollisionDifferenceOp K ⟨_, hcore k⟩‖ₑ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hdiff
    have hen := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hsq
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hen
    have hen' : Tendsto (fun k => ‖collisionDifferenceOp K ⟨_, hmax f⟩ -
        coreCollisionDifferenceOp K ⟨_, hcore k⟩‖ₑ) atTop (𝓝 0) := by
      refine hen.congr fun k => ?_
      simp only [Function.comp_apply]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hen'
    rw [ENNReal.toReal_zero] at this
    refine this.congr fun k => ?_
    rw [Function.comp_apply, toReal_enorm]
    exact norm_sub_rev _ _
  have hxk : Tendsto (fun k => cutoffL2 R (φ k : GaussianVelocitySpace 3)) atTop
      (𝓝 (cutoffL2 R f)) := ((cutoffL2 R).continuous.tendsto _).comp hφ1
  have hgraph : (cutoffL2 R (f : GaussianVelocitySpace 3), collisionDifferenceOp K ⟨_, hmax f⟩) ∈
      (coreCollisionDifferenceOp K).graph :=
    (isClosed_coreCollisionDifferenceOp K).mem_of_tendsto (hxk.prodMk_nhds hTy)
      (Eventually.of_forall fun k => (coreCollisionDifferenceOp K).mem_graph ⟨_, hcore k⟩)
  obtain ⟨z, hz1, hz2⟩ := ((coreCollisionDifferenceOp K).mem_graph_iff).1 hgraph
  have hz1' : (z : GaussianVelocitySpace 3) = cutoffL2 R f := hz1
  have hz2' : coreCollisionDifferenceOp K z = collisionDifferenceOp K ⟨_, hmax f⟩ := hz2
  have hfmem : cutoffL2 R (f : GaussianVelocitySpace 3) ∈ (coreCollisionDifferenceOp K).domain :=
    hz1' ▸ z.2
  refine ⟨hfmem, ?_⟩
  have hzz : z = ⟨_, hfmem⟩ := Subtype.ext hz1'
  rw [← hzz, hz2', enorm_collisionDifferenceOp_sq]
  exact hkey f

/-- **Stability of the form domain under velocity cutoffs**: for `R ≥ 1` and `f ∈ D(T)`,
`χ_R f ∈ D(T)` and `‖T (χ_R f)‖² ≤ M (‖T f‖² + ‖f‖²)`, with `M` independent of `R` and `f`. -/
theorem exists_cutoffL2_mem_domain {K : CollisionKernel 3} {γ s a c : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 ≤ γ + 2 * s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ M : ℝ, ∀ (R : ℕ) (f : (coreCollisionDifferenceOp K).domain),
      ∃ hf : cutoffL2 R (f : GaussianVelocitySpace 3) ∈ (coreCollisionDifferenceOp K).domain,
        ‖coreCollisionDifferenceOp K ⟨_, hf⟩‖ ^ 2 ≤
          M * (‖coreCollisionDifferenceOp K f‖ ^ 2 + ‖(f : GaussianVelocitySpace 3)‖ ^ 2) := by
  obtain ⟨L, hL, hLip⟩ := exists_abs_cutoff_sub_le
  obtain ⟨A, B, hA, hB, hbd⟩ := exists_complexDirichletForm_mul_le h hs hs' (by linarith) hk hL
  obtain ⟨CW, hCW, hW⟩ := exists_lintegral_bracket_rpow_le hs hs' hγ ha haπ hc hk hlow
  have hαt : A + B * CW ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hA, ENNReal.mul_ne_top hB hCW⟩
  have hβt : B * CW ≠ ⊤ := ENNReal.mul_ne_top hB hCW
  refine ⟨(A + B * CW).toReal + (B * CW).toReal, fun R f => ?_⟩
  have hkey (g : (coreCollisionDifferenceOp K).domain) :
      complexDirichletForm K (cutoffL2 R (g : GaussianVelocitySpace 3) : Vel 3 → ℂ) ≤
        (A + B * CW) * ‖coreCollisionDifferenceOp K g‖ₑ ^ 2 +
          B * CW * ‖(g : GaussianVelocitySpace 3)‖ₑ ^ 2 := by
    have hm := Lp.aestronglyMeasurable (g : GaussianVelocitySpace 3)
    have hg' : ((g : GaussianVelocitySpace 3) : Vel 3 → ℂ) =ᵐ[volume] hm.mk _ := hm.ae_eq_mk
    have he : (cutoffL2 R (g : GaussianVelocitySpace 3) : Vel 3 → ℂ) =ᵐ[volume]
        fun v => (Landau.cutoff R v : ℂ) * hm.mk _ v := by
      filter_upwards [coeFn_cutoffL2 R (g : GaussianVelocitySpace 3), hg'] with v h1 h2
      rw [h1, h2]
    rw [complexDirichletForm_congr_ae K he]
    refine (hbd (Landau.contDiff_cutoff R).continuous.measurable
      hm.stronglyMeasurable_mk.measurable (abs_cutoff_le_one R) (hLip R)).trans ?_
    rw [← complexDirichletForm_congr_ae K hg', ← enorm_coreCollisionDifferenceOp_sq]
    have hWg : ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2 * s)) * ‖hm.mk _ v‖ₑ ^ 2 ≤
        CW * (‖coreCollisionDifferenceOp K g‖ₑ ^ 2 + ‖(g : GaussianVelocitySpace 3)‖ₑ ^ 2) := by
      refine le_of_eq_of_le (lintegral_congr_ae ?_) (hW g)
      filter_upwards [hg'] with v hv
      rw [hv]
    refine (add_le_add le_rfl (mul_le_mul_right hWg B)).trans_eq ?_
    ring
  obtain ⟨hf, hbound⟩ := exists_cutoffL2_mem_domain_of_le R hαt hβt hkey f
  refine ⟨hf, ?_⟩
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hαt (ENNReal.pow_ne_top enorm_ne_top),
      ENNReal.mul_ne_top hβt (ENNReal.pow_ne_top enorm_ne_top)⟩) hbound
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hαt (ENNReal.pow_ne_top enorm_ne_top))
      (ENNReal.mul_ne_top hβt (ENNReal.pow_ne_top enorm_ne_top)), ENNReal.toReal_mul,
    ENNReal.toReal_mul (a := B * CW), ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_pow, toReal_enorm, toReal_enorm, toReal_enorm] at hreal
  refine hreal.trans ?_
  have h1 : 0 ≤ (A + B * CW).toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ (B * CW).toReal := ENNReal.toReal_nonneg
  nlinarith [sq_nonneg ‖coreCollisionDifferenceOp K f‖, sq_nonneg ‖(f : GaussianVelocitySpace 3)‖]

end KineticTheory.Boltzmann.AMSY
