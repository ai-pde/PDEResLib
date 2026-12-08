import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SliceEnergy

/-! # Cutoff convergence in the soft-potential slice dissipation

The truncation step of the density argument for the spaces of [AMUXY12] multiplies a field `f` by
functions `q(x, v)` that are bounded and uniformly Lipschitz in `v`. This file bounds the phase
dissipation of `q f`: the collision increment of `q f` splits into `q` times the increment of `f`
and the increment of `q` times `f`, and the latter is controlled by
`∫ μ_* min(|v' - v|², 1) f² dμ ≲ ‖f‖²_{L²_{(γ+2s)/2}}`, which in the soft range is at most
`‖f‖²_{L²}`.
Multipliers tending pointwise to zero then give dissipation tending to zero.

## Main results

* `IsPowerLawNonCutoff.exists_sliceDissipation_mul_le_weighted`: for `q² ≤ A` and
  `(q(x, w) - q(x, v))² ≤ B min(|w - v|², 1)`,
  `D(q f) ≤ 2 (A D(f) + B C ∫ ⟨v⟩^{γ+2s} f²)`, with `D = ∫ |||·(x, ·)|||² dx`.
* `IsPowerLawNonCutoff.exists_sliceDissipation_mul_le`: the same with `‖f‖²_{L²}` in the soft range.
* `AMUXY.JFA.tendsto_sliceDissipation_mul_of_tendsto_zero_weighted`,
  `AMUXY.JFA.tendsto_sliceDissipation_mul_of_tendsto_zero`: `D(q_n f) → 0` when `q_n → 0`
  pointwise with uniform bounds.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3

/-- The displacement error from multiplication by a velocity cutoff:
`μ(v_*) min(|v' - v|², 1) f(x, v)²` at the phase collision point `(x, (v, v_*), σ)`. -/
private def AMUXY.JFA.velocityCutoffError (f : Phase → ℝ) (y : PhaseCollision) : ℝ≥0∞ :=
  let v := y.2.1.1
  let vStar := y.2.1.2
  let vPost := postVel v vStar y.2.2
  ENNReal.ofReal (M vStar * min (‖vPost - v‖ ^ 2) 1 * f (y.1, v) ^ 2)

/-- The displacement error is measurable. -/
private theorem AMUXY.JFA.measurable_velocityCutoffError {f : Phase → ℝ} (hf : Measurable f) :
    Measurable (velocityCutoffError f) := by
  unfold velocityCutoffError
  simp only [stdMaxwellian_def]
  fun_prop

/-- The integrated displacement error is bounded by `C ∫ ⟨v⟩^{γ+2s} f²`: at fixed `v`, the
integral of `μ_* min(|v' - v|², 1)` against the collision kernel is at most `C ⟨v⟩^{γ+2s}`, by the
angular tail bound of the kernel. -/
private theorem AMUXY.JFA.exists_velocityCutoffError_le_weighted {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Phase → ℝ, Measurable f →
      (∫⁻ y, velocityCutoffError f y ∂phaseCollisionMeasure K) ≤ C *
        ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ (γ + 2 * s) * f z ^ 2) := by
  obtain ⟨J, hJ, hJm, hJpow, hEq⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨A, hA⟩ := hJ.exists_angular_tail_bound
  have hγs : -(3 : ℝ) < γ + 2 * s := by linarith [hK.neg_three_lt_gamma, hK.s_pos]
  obtain ⟨B, hB, hBound⟩ := hA.exists_lintegral_min_postVel_mul_stdMaxwellian_le
    (by decide : 2 ≤ 3) hK.s_lt_one hγs hJpow
  refine ⟨B, hB, fun f hf => ?_⟩
  have hSlice (x : V) : (∫⁻ y : Z, velocityCutoffError f (x, y) ∂J.collisionMeasure) ≤
      B * ∫⁻ v : V, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * f (x, v) ^ 2) := by
    let G (p : (V × V) × (V × V)) := ENNReal.ofReal
      (M p.1.2 * min (‖p.2.1 - p.1.1‖ ^ 2) 1 * f (x, p.1.1) ^ 2)
    have hG : Measurable G := by
      unfold G
      simp only [stdMaxwellian_def]
      fun_prop
    change (∫⁻ y : Z, G (collisionPair y) ∂J.collisionMeasure) ≤ _
    rw [lintegral_collisionPair_swap_labels J hJm hJ.measurable_angular hG]
    have hfx : Measurable (fun v => f (x, v)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    refine (le_of_eq ?_).trans (hBound _ hfx)
    · apply lintegral_congr
      intro y
      simp only [G, collisionPair, Prod.swap, postVelStar_sub_self, norm_neg]
  letI : SigmaFinite J.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    set_option synthInstance.maxSize 512 in infer_instance
  rw [phaseCollisionMeasure, hEq, lintegral_prod _ (measurable_velocityCutoffError hf).aemeasurable]
  refine (lintegral_mono hSlice).trans_eq ?_
  have hm : Measurable (fun z : Phase =>
      ENNReal.ofReal (bracket z.2 ^ (γ + 2 * s) * f z ^ 2)) :=
    (((continuous_bracket_rpow _).measurable.comp measurable_snd).mul
      (hf.pow_const _)).ennreal_ofReal
  rw [lintegral_const_mul _ hm.lintegral_prod_right', ← lintegral_prod _ hm.aemeasurable]
  rfl

/-- In the soft range the displacement error is bounded by `C ‖f‖²_{L²}`. -/
private theorem AMUXY.JFA.exists_velocityCutoffError_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : Phase → ℝ, Measurable f →
      (∫⁻ y, velocityCutoffError f y ∂phaseCollisionMeasure K) ≤ C * eLpNorm f 2 volume ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_velocityCutoffError_le_weighted hK
  refine ⟨C, hC, fun f hf => (h f hf).trans (mul_le_mul_right ?_ _)⟩
  rw [eLpNorm_two_sq]
  refine lintegral_mono fun z => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := z.2) hsoft

/-- A pointwise energy bound for a multiplier that is bounded and has
uniformly controlled differences in velocity. -/
private theorem AMUXY.JFA.enorm_cutoff_collision_sq_le {q f : Phase → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : ∀ z, q z ^ 2 ≤ A)
    (hdiff : ∀ x v w, (q (x, w) - q (x, v)) ^ 2 ≤ B * min (‖w - v‖ ^ 2) 1)
    (y : PhaseCollision) :
    ‖phaseCollisionVector (q * f) y‖ₑ ^ 2 ≤
      2 * (ENNReal.ofReal A * ‖phaseCollisionVector f y‖ₑ ^ 2 +
        ENNReal.ofReal B * velocityCutoffError f y) := by
  let v := y.2.1.1
  let vStar := y.2.1.2
  let w := postVel v vStar y.2.2
  let x := y.1
  let μ := M vStar
  let r := min (‖w - v‖ ^ 2) 1
  let a := q (x, w) * (f (x, w) - f (x, v))
  let b := (q (x, w) - q (x, v)) * f (x, v)
  let c := f (x, vStar) * (Real.sqrt (M w) - Real.sqrt (M v))
  have hμ : 0 ≤ μ := (stdMaxwellian_pos _).le
  have ha : a ^ 2 ≤ A * (f (x, w) - f (x, v)) ^ 2 := by
    dsimp only [a]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hq _) (sq_nonneg _)
  have hb : b ^ 2 ≤ B * r * f (x, v) ^ 2 := by
    dsimp only [b]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hdiff _ _ _) (sq_nonneg _)
  have hc : (q (x, vStar) * c) ^ 2 ≤ A * c ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hq _) (sq_nonneg _)
  have hab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have he : q (x, w) * f (x, w) - q (x, v) * f (x, v) = a + b := by dsimp [a, b]; ring
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp only [phaseCollisionVector, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs,
    Pi.mul_apply]
  change ENNReal.ofReal ((Real.sqrt μ * _) ^ 2 + _) ≤ _
  have hc₂ : q (x, vStar) * f (x, vStar) * (Real.sqrt (M w) - Real.sqrt (M v)) =
      q (x, vStar) * c := by dsimp only [c]; ring
  rw [he, hc₂, mul_pow (Real.sqrt μ), Real.sq_sqrt hμ,
    mul_pow (Real.sqrt μ), Real.sq_sqrt hμ]
  change ENNReal.ofReal (μ * (a + b) ^ 2 + (q (x, vStar) * c) ^ 2) ≤
    2 * (ENNReal.ofReal A * ENNReal.ofReal (μ * (f (x, w) - f (x, v)) ^ 2 + c ^ 2) +
      ENNReal.ofReal B * ENNReal.ofReal (μ * r * f (x, v) ^ 2))
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := mul_le_mul_of_nonneg_left hab hμ
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add ha hb) (show 0 ≤ 2 * μ by positivity)
  nlinarith only [h₁, h₂, hc, mul_nonneg hA (sq_nonneg c)]

/-- Bounded uniformly Lipschitz velocity multipliers act on the soft
non-isotropic phase energy with the weighted `L²_{s+γ/2}` remainder. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_sliceDissipation_mul_le_weighted
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {q f : Phase → ℝ} {A B : ℝ},
      Measurable q → Measurable f → 0 ≤ A → 0 ≤ B → (∀ z, q z ^ 2 ≤ A) →
      (∀ x v w, (q (x, w) - q (x, v)) ^ 2 ≤ B * min (‖w - v‖ ^ 2) 1) →
      sliceDissipation K (q * f) ≤
        2 * (ENNReal.ofReal A * sliceDissipation K f +
          ENNReal.ofReal B * (C * ∫⁻ z, ENNReal.ofReal (bracket z.2 ^ (γ + 2 * s) * f z ^ 2))) := by
  obtain ⟨C, hC, hC₁⟩ := exists_velocityCutoffError_le_weighted hK
  refine ⟨C, hC, ?_⟩
  intro q f A B hq hf hA hB hbound hdiff
  let U (y : PhaseCollision) := ‖phaseCollisionVector f y‖ₑ ^ 2
  let V₀ := velocityCutoffError f
  have hU : Measurable U := (measurable_phaseCollisionVector hf).enorm.pow_const _
  have hV : Measurable V₀ := measurable_velocityCutoffError hf
  rw [sliceDissipation_eq_eLpNorm_sq K (hq.mul hf), eLpNorm_two_sq]
  refine (lintegral_mono (enorm_cutoff_collision_sq_le hA hB hbound hdiff)).trans ?_
  have hAU : Measurable (fun y => ENNReal.ofReal A * U y) := hU.const_mul _
  have hBV : Measurable (fun y => ENNReal.ofReal B * V₀ y) := hV.const_mul _
  have hsum : Measurable (fun y => ENNReal.ofReal A * U y + ENNReal.ofReal B * V₀ y) :=
    hAU.add hBV
  rw [lintegral_const_mul _ hsum, lintegral_add_left hAU,
    lintegral_const_mul _ hU, lintegral_const_mul _ hV,
    sliceDissipation_eq_eLpNorm_sq K hf, eLpNorm_two_sq]
  gcongr
  exact hC₁ f hf

/-- Bounded uniformly Lipschitz velocity multipliers act on the soft
non-isotropic phase energy with an ordinary `L²` remainder. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_sliceDissipation_mul_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {q f : Phase → ℝ} {A B : ℝ},
      Measurable q → Measurable f → 0 ≤ A → 0 ≤ B → (∀ z, q z ^ 2 ≤ A) →
      (∀ x v w, (q (x, w) - q (x, v)) ^ 2 ≤ B * min (‖w - v‖ ^ 2) 1) →
      sliceDissipation K (q * f) ≤
        2 * (ENNReal.ofReal A * sliceDissipation K f +
          ENNReal.ofReal B * (C * eLpNorm f 2 volume ^ 2)) := by
  obtain ⟨C, hC, hC₁⟩ := exists_velocityCutoffError_le hK hsoft
  refine ⟨C, hC, ?_⟩
  intro q f A B hq hf hA hB hbound hdiff
  let U (y : PhaseCollision) := ‖phaseCollisionVector f y‖ₑ ^ 2
  let V₀ := velocityCutoffError f
  have hU : Measurable U := (measurable_phaseCollisionVector hf).enorm.pow_const _
  have hV : Measurable V₀ := measurable_velocityCutoffError hf
  rw [sliceDissipation_eq_eLpNorm_sq K (hq.mul hf), eLpNorm_two_sq]
  refine (lintegral_mono (enorm_cutoff_collision_sq_le hA hB hbound hdiff)).trans ?_
  have hAU : Measurable (fun y => ENNReal.ofReal A * U y) := hU.const_mul _
  have hBV : Measurable (fun y => ENNReal.ofReal B * V₀ y) := hV.const_mul _
  have hsum : Measurable (fun y => ENNReal.ofReal A * U y + ENNReal.ofReal B * V₀ y) :=
    hAU.add hBV
  rw [lintegral_const_mul _ hsum, lintegral_add_left hAU,
    lintegral_const_mul _ hU, lintegral_const_mul _ hV,
    sliceDissipation_eq_eLpNorm_sq K hf, eLpNorm_two_sq]
  gcongr
  exact hC₁ f hf

/-- Uniformly Lipschitz multipliers that converge pointwise to zero
vanish in collision energy under the velocity norm of Proposition 2.2. -/
theorem AMUXY.JFA.tendsto_sliceDissipation_mul_of_tendsto_zero_weighted
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {f : Phase → ℝ} (hf : Measurable f)
    (hW : (∫⁻ z : Phase, ENNReal.ofReal (bracket z.2 ^ (γ + 2 * s) * f z ^ 2)) ≠ ⊤)
    (hD : sliceDissipation K f ≠ ⊤) {q : ℕ → Phase → ℝ} (hm : ∀ n, Measurable (q n))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : ∀ n z, q n z ^ 2 ≤ A)
    (hdiff : ∀ n x v w, (q n (x, w) - q n (x, v)) ^ 2 ≤ B * min (‖w - v‖ ^ 2) 1)
    (ht : ∀ z, Tendsto (fun n => q n z) atTop (𝓝 0)) :
    Tendsto (fun n => sliceDissipation K (q n * f)) atTop (𝓝 0) := by
  let U (y : PhaseCollision) := ‖phaseCollisionVector f y‖ₑ ^ 2
  let V₀ := velocityCutoffError f
  have hU : Measurable U := (measurable_phaseCollisionVector hf).enorm.pow_const _
  have hV : Measurable V₀ := measurable_velocityCutoffError hf
  have hUfin : (∫⁻ y, U y ∂phaseCollisionMeasure K) ≠ ⊤ := by
    rwa [sliceDissipation_eq_eLpNorm_sq K hf, eLpNorm_two_sq] at hD
  obtain ⟨C, hC, hVle⟩ := exists_velocityCutoffError_le_weighted hK
  have hVfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hW) (hVle f hf)
  have hqm n : Measurable (q n * f) := (hm n).mul hf
  simp_rw [sliceDissipation_eq_eLpNorm_sq K (hqm _), eLpNorm_two_sq]
  rw [← lintegral_zero]
  refine tendsto_lintegral_of_dominated_convergence
    (fun y => 2 * (ENNReal.ofReal A * U y + ENNReal.ofReal B * V₀ y))
    (fun n => (measurable_phaseCollisionVector (hqm n)).enorm.pow_const _)
    (fun n => ae_of_all _ (enorm_cutoff_collision_sq_le hA hB (hq n) (hdiff n)))
    ?_ (ae_of_all _ fun y => ?_)
  · have hAU : Measurable (fun y => ENNReal.ofReal A * U y) := hU.const_mul _
    have hBV : Measurable (fun y => ENNReal.ofReal B * V₀ y) := hV.const_mul _
    have hsum : Measurable (fun y => ENNReal.ofReal A * U y + ENNReal.ofReal B * V₀ y) :=
      hAU.add hBV
    rw [lintegral_const_mul _ hsum, lintegral_add_left hAU,
      lintegral_const_mul _ hU, lintegral_const_mul _ hV]
    finiteness
  · let x := y.1
    let v := y.2.1.1
    let vStar := y.2.1.2
    let w := postVel v vStar y.2.2
    let r (v : V) := Real.sqrt (M v)
    have h₁ := (((ht (x, w)).mul_const (f (x, w))).sub
      ((ht (x, v)).mul_const (f (x, v)))).const_mul (r vStar)
    have h₂ := ((ht (x, vStar)).mul_const (f (x, vStar))).mul_const (r w - r v)
    have h₃ := ((WithLp.prod_continuous_toLp 2 ℝ ℝ).tendsto _).comp (h₁.prodMk_nhds h₂)
    have h₄ : Tendsto (fun n => phaseCollisionVector (q n * f) y) atTop (𝓝 0) := by
      have hz : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = 0 := rfl
      simpa [phaseCollisionVector, Pi.mul_apply, r, x, v, vStar, w, Function.comp_def, hz] using h₃
    simpa [Function.comp_def] using (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
      (continuous_enorm.continuousAt.tendsto.comp h₄)

/-- Multipliers tending pointwise to zero, with uniform velocity difference
bounds, vanish in the non-isotropic phase dissipation of a fixed soft field, i.e. of a field in
`L²` with finite dissipation. -/
theorem AMUXY.JFA.tendsto_sliceDissipation_mul_of_tendsto_zero {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {f : Phase → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 volume)
    (hD : sliceDissipation K f ≠ ⊤) {q : ℕ → Phase → ℝ} (hm : ∀ n, Measurable (q n))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : ∀ n z, q n z ^ 2 ≤ A)
    (hdiff : ∀ n x v w, (q n (x, w) - q n (x, v)) ^ 2 ≤ B * min (‖w - v‖ ^ 2) 1)
    (ht : ∀ z, Tendsto (fun n => q n z) atTop (𝓝 0)) :
    Tendsto (fun n => sliceDissipation K (q n * f)) atTop (𝓝 0) := by
  have hW : (∫⁻ z : Phase, ENNReal.ofReal (bracket z.2 ^ (γ + 2 * s) * f z ^ 2)) ≤
      eLpNorm f 2 volume ^ 2 := by
    rw [eLpNorm_two_sq]
    refine lintegral_mono fun z => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_of_le_one_left (sq_nonneg _)
    simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := z.2) hsoft
  exact tendsto_sliceDissipation_mul_of_tendsto_zero_weighted hK hf
    (ne_top_of_le_ne_top (ENNReal.pow_ne_top hf₂.eLpNorm_ne_top) hW) hD
    hm hA hB hq hdiff ht

end KineticTheory.Boltzmann
