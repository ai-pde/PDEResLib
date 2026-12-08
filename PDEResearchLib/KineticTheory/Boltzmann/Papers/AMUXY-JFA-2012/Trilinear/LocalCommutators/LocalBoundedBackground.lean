import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestDifference
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestComparison
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestAbsolute
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestCutoff
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestCancellation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestRadial
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalSegmentMoment
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Kernel

/-! # Local increments with a bounded collision background

The second local alternative of Corollary 3.15 in [AMUXY12],
`‖μ^{1/40} f‖_{L^∞} ‖μ^{1/40} g‖_{H^s}`,
rests on an estimate of the local collision increment of `g` in `H^s`: after bounding the first
input in `L^∞`, one needs

  `∫∫∫_{|v - u| ≤ 1} |v - u|^γ b(cos θ) |g(v') - g(v)|² du dv dσ ≲ ‖g‖²_{H^s}`.

Changing from the partner `u` to the relative velocity `z = v - u` separates the angular kernel from
a translation in `v`; Plancherel turns `‖g(· + h) - g‖²_{L²}` into the symbol `|e^{2πi h·ξ} - 1|²`,
and the angular integral of this symbol is bounded by `|z|^{2s} |ξ|^{2s}` through the angular tail
bound of the kernel. The factor `|z|^{γ+2s}` is integrable on the unit ball since `γ > -3`.

## Main results

* `lintegral_localDensity_eq_relative`: the change of variables to relative velocity.
* `exists_lintegral_local_difference_sq_le_sobolev`: the local increment bound by `‖g‖²_{H^s}`.
* `exists_lintegral_localOutgoing_displacement_sq_le_unweighted`:
  `∫∫∫ |v - u|^γ b |v' - v|² |g(v')|² ≲ ‖g‖²_{L²}` on the local region.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal FourierTransform NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "Ω" => sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "Y" => V × (V × Ω)
local notation "μ" => Measure.prod (volume : Measure V) (volume.prod (sphereMeasure 3))
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
local notation "Hnorm(" s ", " h ")" =>
  ‖(BesselPotentialSpace.ofSchwartz (cS h) : BesselPotentialSpace V ℂ s 2)‖ₑ

/-- The angular average of the squared translation symbol at the collision displacement is at most
`A C c_s |z|^{2s} |ξ|^{2s}`, where `C` is the angular tail constant. -/
private theorem lintegral_sphere_translationDiffSymbol_sq_le
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound K s C)
    (hs : s < 1) (z ξ : V) :
    let A := 4 + (2 * Real.pi) ^ 2
    (∫⁻ σ : Ω, ENNReal.ofReal (K.ang (⟪z, (σ : V)⟫ / ‖z‖)) *
      ‖translationDiffSymbol (-postVelStar z 0 σ) ξ‖ₑ ^ 2 ∂sphereMeasure 3) ≤
        ENNReal.ofReal A * C * ENNReal.ofReal (angularMomentConst 3 s) *
          ENNReal.ofReal (‖z‖ ^ (2 * s)) * ENNReal.ofReal (‖ξ‖ ^ (2 * s)) := by
  intro A
  by_cases hξ : ξ = 0
  · simp only [hξ, translationDiffSymbol_zero_right, enorm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, lintegral_zero]
    exact bot_le
  have htξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let q := ‖ξ‖⁻¹
  have hq : 0 < q := inv_pos.mpr htξ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpt (σ : Ω) : ‖translationDiffSymbol (-postVelStar z 0 σ) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (A * ‖ξ‖ ^ 2 * min (‖postVelStar z 0 σ‖ ^ 2) (q ^ 2)) := by
    have hm := enorm_translationDiffSymbol_sq_le (-postVelStar z 0 σ) ξ
    rw [mul_min_of_nonneg _ _ (mul_nonneg hA (sq_nonneg _)),
      ENNReal.ofReal_min]
    refine le_min (hm.trans ((min_le_right _ _).trans ?_)) (hm.trans ((min_le_left _ _).trans ?_))
    · rw [← ofReal_norm ξ, ← ofReal_norm (-postVelStar z 0 σ), norm_neg,
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * Real.pi),
        ← ENNReal.ofReal_pow (norm_nonneg (postVelStar z 0 σ)),
        ← ENNReal.ofReal_pow (norm_nonneg ξ),
        ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [show (2 * Real.pi) ^ 2 * (‖postVelStar z 0 σ‖ ^ 2 * ‖ξ‖ ^ 2) =
        (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖postVelStar z 0 σ‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by norm_num)) (sq_nonneg _)) (sq_nonneg _)
    · have h : A * ‖ξ‖ ^ 2 * q ^ 2 = A := by
        unfold q
        rw [inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ htξ.ne')]
      rw [h, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  have hm : (∫⁻ σ : Ω, ENNReal.ofReal (K.ang (⟪z, (σ : V)⟫ / ‖z‖) *
      min (‖postVelStar z 0 σ‖ ^ 2) (q ^ 2)) ∂sphereMeasure 3) ≤
      C * ENNReal.ofReal (angularMomentConst 3 s * q ^ (2 - 2 * s) * ‖z‖ ^ (2 * s)) :=
    ht.lintegral_sphere_min_postVelStar_le (by decide) hs z hq
  refine (lintegral_mono (g := fun σ : Ω => ENNReal.ofReal (A * ‖ξ‖ ^ 2) *
    ENNReal.ofReal (K.ang (⟪z, (σ : V)⟫ / ‖z‖) *
      min (‖postVelStar z 0 σ‖ ^ 2) (q ^ 2))) fun σ => ?_).trans ?_
  · refine (mul_le_mul_right (hpt σ) _).trans_eq ?_
    dsimp only
    rw [ENNReal.ofReal_mul (mul_nonneg hA (sq_nonneg _)),
      ENNReal.ofReal_mul (K.ang_nonneg _)]
    ac_rfl
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hm _).trans_eq ?_
    have he : ‖ξ‖ ^ 2 * q ^ (2 - 2 * s) = ‖ξ‖ ^ (2 * s) := by
      rw [show q = ‖ξ‖⁻¹ from rfl, Real.inv_rpow htξ.le,
        ← Real.rpow_neg htξ.le, ← Real.rpow_natCast,
        ← Real.rpow_add htξ]
      congr 1
      push_cast
      ring
    have hE := congrArg ENNReal.ofReal he
    rw [ENNReal.ofReal_mul (sq_nonneg ‖ξ‖)] at hE
    rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul
      (mul_nonneg (angularMomentConst_nonneg hs) (Real.rpow_nonneg hq.le _)),
      ENNReal.ofReal_mul (angularMomentConst_nonneg hs)]
    calc
      _ = (ENNReal.ofReal ‖ξ‖ ^ 2 * ENNReal.ofReal (q ^ (2 - 2 * s))) *
          (ENNReal.ofReal A * C * ENNReal.ofReal (angularMomentConst 3 s) *
            ENNReal.ofReal (‖z‖ ^ (2 * s))) := by
        rw [ENNReal.ofReal_pow (norm_nonneg ξ)]
        ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_pow (norm_nonneg ξ), hE]
        ac_rfl

/-- Plancherel for a translation increment:
`∫ |g(v + z) - g(v)|² dv = ∫ |e^{2πi z·ξ} - 1|² |ĝ(ξ)|² dξ`. -/
private theorem lintegral_schwartz_translation_sq (g : S) (z : V) :
    (∫⁻ v, ‖g (v + z) - g v‖ₑ ^ (2 : ℕ)) =
      ∫⁻ ξ, ‖translationDiffSymbol z ξ‖ₑ ^ (2 : ℕ) *
        ‖(𝓕 (cS g) : 𝓢(V, ℂ)) ξ‖ₑ ^ (2 : ℕ) := by
  let G := cS g
  have hp : MemLp (G : V → ℂ) 2 volume := G.memLp 2 volume
  let U : Lp ℂ 2 (volume : Measure V) := G.toLp 2
  have he : (∫⁻ v, ‖G (v + z) - G v‖ₑ ^ (2 : ℕ)) =
      ∫⁻ ξ, ‖translationDiffSymbol z ξ‖ₑ ^ (2 : ℕ) * ‖(𝓕 U : Lp ℂ 2 volume) ξ‖ₑ ^ 2 :=
    lintegral_enorm_sub_comp_add_right_sq hp z
  have hFourier : (𝓕 U : Lp ℂ 2 volume) = (𝓕 G : 𝓢(V, ℂ)).toLp 2 :=
    SchwartzMap.toLp_fourier_eq G
  calc
    _ = ∫⁻ v, ‖G (v + z) - G v‖ₑ ^ (2 : ℕ) := by
      refine lintegral_congr fun v => ?_
      simp only [G, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
        ← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real]
    _ = _ := by
      rw [he, hFourier]
      exact lintegral_congr_ae (((𝓕 G : 𝓢(V, ℂ)).coeFn_toLp 2 volume).mono fun ξ h => by
        dsimp only
        rw [h])

/-- The angular average of translation increments, written on the Fourier side. -/
private theorem lintegral_sphere_schwartz_translation_sq_eq
    {b : Ω → ℝ≥0∞} {h : Ω → V} (hb : Measurable b) (hh : Measurable h) (g : S) :
    (∫⁻ σ : Ω, b σ * (∫⁻ v : V, ‖g (v + h σ) - g v‖ₑ ^ 2 ∂volume) ∂sphereMeasure 3) =
      ∫⁻ ξ : V, (∫⁻ σ : Ω, b σ * ‖translationDiffSymbol (h σ) ξ‖ₑ ^ 2 ∂sphereMeasure 3) *
        ‖(𝓕 (cS g) : 𝓢(V, ℂ)) ξ‖ₑ ^ 2 := by
  let G : 𝓢(V, ℂ) := 𝓕 (cS g)
  let T (σ : Ω) (ξ : V) := ‖translationDiffSymbol (h σ) ξ‖ₑ ^ (2 : ℕ)
  have hSymb : Measurable (fun p : V × V => translationDiffSymbol p.1 p.2) :=
    measurable_translationDiffSymbol
  have hMap : Measurable (fun p : Ω × V => (h p.1, p.2)) :=
    (hh.comp measurable_fst).prodMk measurable_snd
  have hT : Measurable (Function.uncurry T) := (hSymb.comp hMap).enorm.pow_const (2 : ℕ)
  have hG := G.continuous.measurable.enorm.pow_const (2 : ℕ)
  have h1 (σ : Ω) : Measurable (fun ξ : V => T σ ξ * ‖G ξ‖ₑ ^ 2) := by
    have hPair : Measurable (fun ξ : V => (h σ, ξ)) := measurable_const.prodMk measurable_id
    have hg₁ := hSymb.comp hPair
    change Measurable (fun ξ : V => translationDiffSymbol (h σ) ξ) at hg₁
    exact (hg₁.enorm.pow_const (2 : ℕ)).mul hG
  have h2 (ξ : V) : Measurable (fun σ : Ω => b σ * T σ ξ) := by
    have hPair : Measurable (fun σ : Ω => (h σ, ξ)) := hh.prodMk measurable_const
    have hg₂ := hSymb.comp hPair
    change Measurable (fun σ : Ω => translationDiffSymbol (h σ) ξ) at hg₂
    exact hb.mul (hg₂.enorm.pow_const (2 : ℕ))
  have hm : Measurable (fun p : Ω × V => b p.1 * T p.1 p.2 * ‖G p.2‖ₑ ^ 2) :=
    ((hb.comp measurable_fst).mul hT).mul (hG.comp measurable_snd)
  have htr (σ : Ω) : (∫⁻ v : V, ‖g (v + h σ) - g v‖ₑ ^ 2) =
      ∫⁻ ξ : V, T σ ξ * ‖G ξ‖ₑ ^ 2 := lintegral_schwartz_translation_sq g (h σ)
  calc
    _ = ∫⁻ σ : Ω, ∫⁻ ξ : V, b σ * T σ ξ * ‖G ξ‖ₑ ^ 2 ∂volume ∂sphereMeasure 3 := by
      refine lintegral_congr fun σ => ?_
      exact (congrArg (b σ * ·) (htr σ)).trans
        ((lintegral_const_mul (b σ) (h1 σ)).symm.trans
          (lintegral_congr fun ξ => (mul_assoc _ _ _).symm))
    _ = ∫⁻ ξ : V, ∫⁻ σ : Ω, b σ * T σ ξ * ‖G ξ‖ₑ ^ 2 ∂sphereMeasure 3 ∂volume :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := lintegral_congr fun ξ => lintegral_mul_const (‖G ξ‖ₑ ^ 2) (h2 ξ)

/-- The angular average of the squared collision increment at relative velocity `z` is at most
`A |z|^{2s} ‖g‖²_{H^s}`. -/
private theorem lintegral_sphere_schwartz_translation_sq_le
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound K s C)
    (hs₀ : 0 ≤ s) (hs : s < 1) (z : V) (g : S) :
    let A := ENNReal.ofReal (4 + (2 * Real.pi) ^ 2) * C *
      ENNReal.ofReal (angularMomentConst 3 s)
    (∫⁻ σ : Ω, ENNReal.ofReal (K.ang (⟪z, (σ : V)⟫ / ‖z‖)) *
        ∫⁻ v : V, ‖g (v + -postVelStar z 0 σ) - g v‖ₑ ^ 2 ∂volume ∂sphereMeasure 3) ≤
      A * ENNReal.ofReal (‖z‖ ^ (2 * s)) * Hnorm(s, g) ^ 2 := by
  intro A
  let G : 𝓢(V, ℂ) := 𝓕 (cS g)
  have hG := G.continuous.measurable.enorm.pow_const (2 : ℕ)
  have hb : Measurable (fun σ : Ω => ENNReal.ofReal
      (K.ang (⟪z, (σ : V)⟫ / ‖z‖))) := (ht.measurable_ang.comp (by fun_prop)).ennreal_ofReal
  have hh : Measurable (fun σ : Ω => -postVelStar z 0 σ) := by unfold postVelStar; fun_prop
  rw [lintegral_sphere_schwartz_translation_sq_eq hb hh g,
    BesselPotentialSpace.enorm_sq_ofSchwartz]
  refine (lintegral_mono (g := fun ξ =>
    A * ENNReal.ofReal (‖z‖ ^ (2 * s)) * (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖G ξ‖ₑ ^ 2))
    fun ξ => ?_).trans_eq ?_
  · have hξ : ENNReal.ofReal (‖ξ‖ ^ (2 * s)) ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_mul (norm_nonneg ξ), Real.rpow_two]
      exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) hs₀
    exact ((mul_le_mul_left (lintegral_sphere_translationDiffSymbol_sq_le ht hs z ξ) _).trans
      (mul_le_mul_left (mul_le_mul_right hξ _) _)).trans_eq (by dsimp only [A]; ac_rfl)
  · exact lintegral_const_mul _ ((by fun_prop : Measurable
      (fun ξ : V => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s))).mul hG)

/-- In the near-velocity terms, changing from the partner (u) to
the relative velocity (z=v-u) separates the angular kernel from
the translation in the remaining velocity variable. -/
theorem lintegral_localDensity_eq_relative (K : CollisionKernel 3) (hb : Measurable K.ang)
    (γ : ℝ) {F : V × (V × Ω) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : Y, localDensity K γ x * F (x.2.1, x.2.1 - x.1, x.2.2) ∂μ) =
      ∫⁻ z : V, ∫⁻ σ : Ω, localDensity K γ (0, z, σ) * (∫⁻ v : V, F (v, z, σ) ∂volume)
        ∂sphereMeasure 3 := by
  let B (p : Y) := localDensity K γ (0, p.2) * F p
  let A (x : Y) := localDensity K γ x * F (x.2.1, x.2.1 - x.1, x.2.2)
  have hA : Measurable A := (measurable_localDensity hb γ).mul (hF.comp (by fun_prop))
  have hB : Measurable B := ((measurable_localDensity hb γ).comp (by fun_prop)).mul hF
  have h1 (u : V) : Measurable (fun y : V × Ω => A (u, y)) :=
    hA.comp (measurable_const.prodMk measurable_id)
  rw [show (∫⁻ x, A x ∂μ) = ∫⁻ u : V, ∫⁻ v : V, ∫⁻ σ : Ω, A (u, v, σ) ∂sphereMeasure 3 by
    rw [lintegral_prod _ hA.aemeasurable]
    exact lintegral_congr fun u => lintegral_prod _ (h1 u).aemeasurable]
  have hInner : Measurable (fun x : V × V => ∫⁻ σ : Ω, A (x.1, x.2, σ) ∂sphereMeasure 3) :=
    (hA.comp (by fun_prop : Measurable (fun p : (V × V) × Ω =>
      (p.1.1, p.1.2, p.2)))).lintegral_prod_right'
  rw [lintegral_lintegral_swap hInner.aemeasurable]
  have he (v : V) : (∫⁻ u : V, ∫⁻ σ : Ω, A (u, v, σ) ∂sphereMeasure 3) =
      ∫⁻ z : V, ∫⁻ σ : Ω, B (v, z, σ) ∂sphereMeasure 3 := by
    let J (z : V) := ∫⁻ σ : Ω, B (v, z, σ) ∂sphereMeasure 3
    have hj : Measurable J :=
      (hB.comp (measurable_const.prodMk measurable_id)).lintegral_prod_right'
    refine (lintegral_congr (fun u => ?_)).trans
      ((volume.measurePreserving_sub_left v).lintegral_comp hj)
    exact lintegral_congr fun σ => by simp only [A, B, localDensity, sub_zero]
  simp_rw [he]
  rw [← show (∫⁻ x, B x ∂μ) = ∫⁻ v, ∫⁻ z : V, ∫⁻ σ : Ω, B (v, z, σ) ∂sphereMeasure 3 by
    rw [lintegral_prod _ hB.aemeasurable]
    exact lintegral_congr fun v =>
      lintegral_prod _ (hB.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  rw [lintegral_prod_symm _ hB.aemeasurable]
  refine (lintegral_congr (g := fun p : V × Ω =>
    localDensity K γ (0, p) * ∫⁻ v : V, F (v, p) ∂volume) fun p => ?_).trans ?_
  · dsimp only [B]
    exact lintegral_const_mul _ (hF.comp (measurable_id.prodMk measurable_const))
  · have hR : Measurable (fun p : V × Ω =>
        localDensity K γ (0, p) * ∫⁻ v : V, F (v, p) ∂volume) :=
      ((measurable_localDensity hb γ).comp (measurable_const.prodMk measurable_id)).mul
        hF.lintegral_prod_left'
    exact lintegral_prod _ hR.aemeasurable

/-- `∫_{|z| ≤ 1} |z|^p dz < ∞` for `p > -3`. -/
private theorem lintegral_supportedRelativePower_zero_ne_top {p : ℝ} (hp : -3 < p) :
    (∫⁻ z : V, supportedRelativePower p (z, 0)) ≠ ⊤ := by
  let N := {z : V | ‖z‖ ∈ Ioc (0 : ℝ) 1}
  have hN : MeasurableSet N := measurable_norm measurableSet_Ioc
  have he : (fun z : V => supportedRelativePower p (z, 0)) =
      N.indicator (fun z : V => ‖z‖ₑ ^ p) := by
    funext z
    simp only [supportedRelativePower, sub_zero, Set.indicator_apply, N, Set.mem_setOf_eq]
  rw [he, lintegral_indicator hN]
  refine ((lintegral_mono_set (show N ⊆ ball (0 : V) 2 from fun z hz =>
    mem_ball_zero_iff.mpr (hz.2.trans_lt (by norm_num)))).trans_lt ?_).ne
  exact lintegral_ball_norm_rpow_lt_top (volume : Measure V) (by
    simpa [finrank_euclideanSpace] using hp)

/-- After bounding the first input in (L^infty), the local collision
increment is controlled by the ordinary (H^s) norm. This uses the
angular moment and Plancherel for the translation difference. -/
theorem exists_lintegral_local_difference_sq_le_sobolev
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound K s C)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -3 < γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : S,
      (∫⁻ x : Y, localDensity K γ x * ‖g (postVel x.2.1 x.1 x.2.2) - g x.2.1‖ₑ ^ 2 ∂μ) ≤
        D * Hnorm(s, g) ^ 2 := by
  let A := ENNReal.ofReal (4 + (2 * Real.pi) ^ 2) * C *
    ENNReal.ofReal (angularMomentConst 3 s)
  let R := ∫⁻ z : V, supportedRelativePower (γ + 2 * s) (z, 0)
  have hR : R ≠ ⊤ := lintegral_supportedRelativePower_zero_ne_top (by linarith)
  refine ⟨A * R, by unfold A; finiteness, fun g => ?_⟩
  let F (p : Y) := ‖g (p.1 + -postVelStar p.2.1 0 p.2.2) - g p.1‖ₑ ^ 2
  have hF : Measurable F := by
    have hg := g.continuous.measurable
    unfold F postVelStar
    fun_prop
  have he (x : Y) : ‖g (postVel x.2.1 x.1 x.2.2) - g x.2.1‖ₑ ^ 2 =
      F (x.2.1, x.2.1 - x.1, x.2.2) := by
    have hv := postVel_sub_self_eq_neg x.2.1 x.1 x.2.2
    simp only [F, ← hv, add_sub_cancel]
  simp_rw [he]
  rw [lintegral_localDensity_eq_relative K ht.measurable_ang γ hF]
  let T := Hnorm(s, g) ^ (2 : ℕ)
  refine (lintegral_mono (g := fun z => (A * T) * supportedRelativePower (γ + 2 * s) (z, 0))
    fun z => ?_).trans_eq ?_
  · by_cases hz : ‖z‖ ∈ Ioc 0 1
    · have hf : (∫⁻ σ : Ω, localDensity K γ (0, z, σ) *
          (∫⁻ v : V, F (v, z, σ)) ∂sphereMeasure 3) =
          ENNReal.ofReal (‖z‖ ^ γ) *
            ∫⁻ σ : Ω, ENNReal.ofReal (K.ang (⟪z, (σ : V)⟫ / ‖z‖)) *
              (∫⁻ v : V, F (v, z, σ)) ∂sphereMeasure 3 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun σ => by
          simp only [localDensity, sub_zero, if_pos hz]
          rw [ENNReal.ofReal_mul (K.ang_nonneg _)]
          ac_rfl
      rw [hf]
      refine (mul_le_mul_right (lintegral_sphere_schwartz_translation_sq_le ht hs₀ hs z g) _)
        |>.trans_eq ?_
      have hp : supportedRelativePower (γ + 2 * s) (z, 0) =
          ENNReal.ofReal (‖z‖ ^ γ) * ENNReal.ofReal (‖z‖ ^ (2 * s)) := by
        simp only [supportedRelativePower, sub_zero, if_pos hz]
        rw [← ofReal_norm z, ENNReal.ofReal_rpow_of_pos hz.1, Real.rpow_add hz.1,
          ENNReal.ofReal_mul (Real.rpow_nonneg hz.1.le _)]
      dsimp only
      rw [hp]
      dsimp only [A, T]
      ac_rfl
    · simp only [localDensity, sub_zero, if_neg hz, zero_mul, lintegral_zero]
      exact bot_le
  · have hm : Measurable (fun z : V => supportedRelativePower (γ + 2 * s) (z, 0)) :=
      (measurable_supportedRelativePower _).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hm]
    unfold R T
    ac_rfl

/-- A local squared displacement with an outgoing (L^2) test: the factor `|v' - v|²` makes the
angular integral finite, and the change of variables `v ↦ v'` is controlled on the local region. -/
theorem exists_lintegral_localOutgoing_displacement_sq_le_unweighted
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound K s C)
    (hs : s < 1) (hγ : -3 < γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : S,
      (∫⁻ x : Y, localDensity K γ x * ‖postVel x.2.1 x.1 x.2.2 - x.2.1‖ₑ ^ 2 *
        ‖g (postVel x.2.1 x.1 x.2.2)‖ₑ ^ 2 ∂μ) ≤ D * (eLpNorm g 2 volume) ^ 2 := by
  let A := (C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)
  let R := ∫⁻ z : V, supportedRelativePower (γ + 2) (z, 0)
  have hR : R ≠ ⊤ := lintegral_supportedRelativePower_zero_ne_top (by linarith)
  refine ⟨A * R, by unfold A; finiteness, fun g => ?_⟩
  let F (p : Y) := ‖postVelStar p.2.1 0 p.2.2‖ₑ ^ 2 *
    ‖g (p.1 + -postVelStar p.2.1 0 p.2.2)‖ₑ ^ 2
  have hF : Measurable F := by
    have hg := g.continuous.measurable
    unfold F postVelStar
    fun_prop
  have he (x : Y) : ‖postVel x.2.1 x.1 x.2.2 - x.2.1‖ₑ ^ 2 *
        ‖g (postVel x.2.1 x.1 x.2.2)‖ₑ ^ 2 = F (x.2.1, x.2.1 - x.1, x.2.2) := by
    have hv := postVel_sub_self_eq_neg x.2.1 x.1 x.2.2
    simp only [F, hv, enorm_neg]
    rw [← hv, add_sub_cancel]
  simp_rw [mul_assoc, he]
  rw [lintegral_localDensity_eq_relative K ht.measurable_ang γ hF]
  have hv (z : V) (σ : Ω) : (∫⁻ v : V, F (v, z, σ)) =
      ‖postVelStar z 0 σ‖ₑ ^ 2 * (eLpNorm g 2 volume) ^ 2 := by
    unfold F
    dsimp only
    rw [lintegral_const_mul' _ _ (by finiteness), eLpNorm_two_sq]
    congr 1
    exact lintegral_add_right_eq_self (fun v => ‖g v‖ₑ ^ 2) (-postVelStar z 0 σ)
  simp_rw [hv, ← mul_assoc]
  refine (lintegral_mono (g := fun z => (A * (eLpNorm g 2 volume) ^ (2 : ℕ)) *
    supportedRelativePower (γ + 2) (z, 0)) fun z => ?_).trans_eq ?_
  · have hm : Measurable (fun σ : Ω =>
        localDensity K γ (0, z, σ) * ‖postVelStar z 0 σ‖ₑ ^ 2) :=
      ((measurable_localDensity ht.measurable_ang γ).comp (by fun_prop)).mul
        ((show Measurable (fun σ : Ω => postVelStar z 0 σ) by
          unfold postVelStar; fun_prop).enorm.pow_const 2)
    rw [lintegral_mul_const _ hm]
    have hh := lintegral_localDensity_displacement_sq_le ht hs γ z 0
    simp only [postVel_sub_self_eq_neg, sub_zero, enorm_neg] at hh
    exact (mul_le_mul_left hh _).trans_eq (by unfold A; ac_rfl)
  · have hm : Measurable (fun z : V => supportedRelativePower (γ + 2) (z, 0)) :=
      (measurable_supportedRelativePower _).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hm]
    unfold R
    ac_rfl

end KineticTheory.Boltzmann.AMUXY.JFA
