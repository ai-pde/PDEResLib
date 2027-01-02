import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Semicontinuous
import PDEResLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity

/-!
# Continuity of `I v` for translation invariant nonlocal operators
 For a translation invariant elliptic operator `I` and a function `v` which is `C²` near `x₀` and
integrable against `(1 + |y|)^{−d−σ}`, the function `I v` is continuous at `x₀`. No continuity of
`v` away from `x₀` is needed. This is the passage to the limit in viscosity arguments: it replaces
the stability of the class of test functions used for local equations.

## Main definitions

* `PreservesContinuity σ I Ω`: `I v` is continuous at every point of `Ω` near which `v` is `C²`.

## Main results

* `IntegrableWeighted.tendsto_setIntegral_compl_ball`: translations are continuous in `L¹` with
  respect to `|z|^{−d−σ}` away from the origin.
* `tendsto_integral_abs_secondDiff_sub`: `∫ |δ(v, x, z) − δ(v, x₀, z)| |z|^{−d−σ} dz → 0`.
* `IsNonlocalElliptic.preservesContinuity`: translation invariant elliptic operators preserve
  continuity.
* `IsNonlocalElliptic.preservesContinuity_of_modulus`: the same for operators which almost commute
  with translations.
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {I : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The operator `I` maps functions which are `C²` near a point of `Ω`, and integrable against
`(1 + |y|)^{−d−σ}`, to functions continuous at that point. -/
def PreservesContinuity (σ : ℝ) (I : (E → ℝ) → E → ℝ) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, ∀ v : E → ℝ, IsNonlocalAdmissible σ v x → ContinuousAt (I v) x

/-- Translations are continuous in `L¹(ℝᵈ)`. -/
theorem tendsto_integral_abs_comp_add_sub {g : E → ℝ} (hg : Integrable g) (x₀ : E) :
    Tendsto (fun x ↦ ∫ z, |g (x + z) - g (x₀ + z)|) (𝓝 x₀) (𝓝 0) := by
  have h1 := PDEResLib.tendsto_eLpNorm_comp_sub_sub (μ := (volume : Measure E)) le_rfl
    ENNReal.one_ne_top (memLp_one_iff_integrable.2 hg)
  have h2 : Tendsto (fun x : E ↦ x₀ - x) (𝓝 x₀) (𝓝 0) := by
    have : ContinuousAt (fun x : E ↦ x₀ - x) x₀ := by fun_prop
    simpa [ContinuousAt] using this
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h1.comp h2)
  rw [ENNReal.toReal_zero] at h3
  refine h3.congr fun x ↦ ?_
  have hi : Integrable fun y ↦ g (y - (x₀ - x)) - g y := (hg.comp_sub_right _).sub hg
  simp only [Function.comp_apply]
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable, ← integral_add_left_eq_self _ x₀]
  exact integral_congr_ae (.of_forall fun z ↦ by
    simp only [Real.norm_eq_abs, show x₀ + z - (x₀ - x) = x + z by abel])

/-- **Continuity of the translated weight in `L¹(|u| dz)`**: for `u` integrable against the weight
`ω(z) = (1 + |z|)^{−d−σ}`, `∫ |u(x₀ + z)| |ω(x₀ + z) − ω(x + z)| dz → 0` as `x → x₀`. -/
theorem IntegrableWeighted.tendsto_integral_mul_abs_weight_sub (hσ : 0 ≤ σ) {u : E → ℝ}
    (hu : IntegrableWeighted σ u) (x₀ : E) :
    (∀ x ∈ ball x₀ 1, Integrable fun z ↦ |u (x₀ + z)| *
      |(1 + ‖x₀ + z‖) ^ (-((d : ℝ) + σ)) - (1 + ‖x + z‖) ^ (-((d : ℝ) + σ))|) ∧
    Tendsto (fun x ↦ ∫ z, |u (x₀ + z)| *
      |(1 + ‖x₀ + z‖) ^ (-((d : ℝ) + σ)) - (1 + ‖x + z‖) ^ (-((d : ℝ) + σ))|) (𝓝 x₀) (𝓝 0) := by
  have hg₀ := (hu.integrable.comp_add_left x₀).abs.const_mul (1 + 2 ^ ((d : ℝ) + σ))
  have hcont (z : E) : Continuous fun x : E ↦ (1 + ‖x + z‖) ^ (-((d : ℝ) + σ)) :=
    (continuous_weight _).comp (by fun_prop)
  have hm (x : E) : AEStronglyMeasurable (fun z ↦ |u (x₀ + z)| *
      |(1 + ‖x₀ + z‖) ^ (-((d : ℝ) + σ)) - (1 + ‖x + z‖) ^ (-((d : ℝ) + σ))|) volume :=
    (hu.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_left volume x₀)).norm.mul
      (((continuous_weight _).comp (by fun_prop)).sub
        ((continuous_weight _).comp (by fun_prop))).norm.aestronglyMeasurable
  have hb (x : E) (hx : x ∈ ball x₀ 1) (z : E) : ‖|u (x₀ + z)| *
      |(1 + ‖x₀ + z‖) ^ (-((d : ℝ) + σ)) - (1 + ‖x + z‖) ^ (-((d : ℝ) + σ))|‖ ≤
        (1 + 2 ^ ((d : ℝ) + σ)) * |u (x₀ + z) * (1 + ‖x₀ + z‖) ^ (-((d : ℝ) + σ))| := by
    have h1 : (1 + ‖x + z‖) ^ (-((d : ℝ) + σ)) ≤
        2 ^ ((d : ℝ) + σ) * (1 + ‖x₀ + z‖) ^ (-((d : ℝ) + σ)) := by
      refine rpow_neg_le_of_le_mul (by positivity) (by positivity) two_pos (by positivity) ?_
      have := norm_sub_le (x + z) (x - x₀)
      rw [show x + z - (x - x₀) = x₀ + z by abel] at this
      linarith [mem_ball_iff_norm.1 hx, norm_nonneg (x + z)]
    rw [Real.norm_of_nonneg (by positivity), abs_mul, abs_of_pos (weight_pos σ (x₀ + z)),
      mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    rw [abs_of_pos (weight_pos σ (x₀ + z)), abs_of_pos (weight_pos σ (x + z))]
    linarith
  refine ⟨fun x hx ↦ hg₀.mono' (hm x) (.of_forall (hb x hx)), ?_⟩
  have := continuousAt_of_dominated (x₀ := x₀) (.of_forall hm)
    (eventually_of_mem (ball_mem_nhds x₀ one_pos) fun x hx ↦ .of_forall (hb x hx)) hg₀
    (.of_forall fun z ↦
      (continuous_const.mul (continuous_const.sub (hcont z)).abs).continuousAt)
  simpa [ContinuousAt] using this

/-- **Translations are continuous in `L¹` with respect to the kernel away from the origin**. -/
theorem IntegrableWeighted.tendsto_setIntegral_compl_ball (hσ : 0 ≤ σ) {u : E → ℝ}
    (hu : IntegrableWeighted σ u) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun x ↦ ∫ z in (ball (0 : E) ρ)ᶜ, |u (x + z) - u (x₀ + z)| * nlKernel d σ z)
      (𝓝 x₀) (𝓝 0) := by
  set ω : E → ℝ := fun y ↦ (1 + ‖y‖) ^ (-((d : ℝ) + σ))
  have hω (y : E) : 0 < ω y := weight_pos σ y
  have hg : Integrable fun y ↦ u y * ω y := hu.integrable
  obtain ⟨hFi, hF⟩ := hu.tendsto_integral_mul_abs_weight_sub hσ x₀
  set C : ℝ := ((1 + (‖x₀‖ + 1) + ρ) / ρ) ^ ((d : ℝ) + σ)
  have h3 := ((tendsto_integral_abs_comp_add_sub hg x₀).add hF).const_mul C
  rw [add_zero, mul_zero] at h3
  refine squeeze_zero' (.of_forall fun x ↦ integral_nonneg fun z ↦
    mul_nonneg (abs_nonneg _) (nlKernel_nonneg σ z)) (eventually_of_mem
      (ball_mem_nhds x₀ one_pos) fun x hx ↦ ?_) h3
  have i1 : Integrable fun z ↦ |u (x + z) * ω (x + z) - u (x₀ + z) * ω (x₀ + z)| :=
    ((hg.comp_add_left x).sub (hg.comp_add_left x₀)).abs
  have hle (z : E) (hz : z ∈ (ball (0 : E) ρ)ᶜ) : |u (x + z) - u (x₀ + z)| * nlKernel d σ z ≤
      C * (|u (x + z) * ω (x + z) - u (x₀ + z) * ω (x₀ + z)| +
        |u (x₀ + z)| * |ω (x₀ + z) - ω (x + z)|) := by
    have hk : nlKernel d σ z ≤ C * ω (x + z) := by
      refine (nlKernel_le_weight hσ hρ x (by simpa using hz) (norm_add_le x z)).trans
        (mul_le_mul_of_nonneg_right ?_ (hω _).le)
      have := norm_le_norm_add_norm_sub' x x₀
      have := mem_ball_iff_norm.1 hx
      exact Real.rpow_le_rpow (by positivity) (by gcongr; linarith) (by positivity)
    calc _ ≤ |u (x + z) - u (x₀ + z)| * (C * ω (x + z)) := by gcongr
      _ = C * |(u (x + z) * ω (x + z) - u (x₀ + z) * ω (x₀ + z)) +
          u (x₀ + z) * (ω (x₀ + z) - ω (x + z))| := by
        rw [mul_left_comm, ← abs_of_pos (hω (x + z)), ← abs_mul, abs_of_pos (hω (x + z))]
        ring_nf
      _ ≤ _ := by rw [← abs_mul]; gcongr; exact abs_add_le _ _
  rw [← integral_add i1 (hFi x hx), ← integral_const_mul]
  have hi := (i1.add (hFi x hx)).const_mul C
  exact (integral_mono_of_nonneg (.of_forall fun z ↦ mul_nonneg (abs_nonneg _)
    (nlKernel_nonneg σ z)) hi.integrableOn (ae_restrict_of_forall_mem measurableSet_ball.compl
      hle)).trans (setIntegral_le_integral hi (.of_forall fun z ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))))

/-- The integral against the kernel outside a ball is invariant under reflection. -/
theorem setIntegral_compl_ball_comp_neg (g : E → ℝ) (ρ : ℝ) :
    ∫ z in (ball (0 : E) ρ)ᶜ, g (-z) * nlKernel d σ z =
      ∫ z in (ball (0 : E) ρ)ᶜ, g z * nlKernel d σ z := by
  rw [← integral_indicator measurableSet_ball.compl, ← integral_indicator measurableSet_ball.compl,
    ← integral_neg_eq_self]
  congr! 2 with z
  simp [indicator, nlKernel_neg]

/-- Far from the origin, `|u(x + s z) − u(x₀ + s z)| |z|^{−d−σ}` is integrable for `s = ±1`. -/
theorem IntegrableWeighted.integrableOn_abs_sub (hσ : 0 ≤ σ) {u : E → ℝ}
    (hu : IntegrableWeighted σ u) (x x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : |s| = 1) :
    IntegrableOn (fun z ↦ |u (x + s • z) - u (x₀ + s • z)| * nlKernel d σ z) (ball 0 ρ)ᶜ := by
  refine ((hu.integrableOn_compl_ball hσ x hρ s hs).sub
    (hu.integrableOn_compl_ball hσ x₀ hρ s hs)).abs.congr (.of_forall fun z ↦ ?_)
  simp only [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (nlKernel_nonneg σ z)]

/-- The increments of the second differences near the origin, where `v` is `C²`: the part of
`tendsto_integral_abs_secondDiff_sub` on a small ball. -/
private theorem exists_tendsto_setIntegral_ball_abs_secondDiff_sub (hd : 0 < d) (hσ : σ < 2)
    {v : E → ℝ} {x₀ : E} (hv : IsNonlocalAdmissible σ v x₀) : ∃ η > 0,
      (∀ x ∈ ball x₀ η, IntegrableOn
        (fun z ↦ |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z) (ball 0 η)) ∧
      Tendsto (fun x ↦ ∫ z in ball (0 : E) η,
        |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z) (𝓝 x₀) (𝓝 0) := by
  obtain ⟨N, hN, hxN, hvN⟩ := hv.contDiff
  obtain ⟨C, η, hC, hη, hηN, hle⟩ := exists_abs_secondDiff_le_of_mem_ball hN hxN hvN
  have hcont (y : E) (hy : ‖y - x₀‖ < 2 * η) : ContinuousAt v y :=
    hvN.continuousOn.continuousAt (hN.mem_nhds (hηN (mem_ball_iff_norm.2 hy)))
  have hsm (x : E) : AEStronglyMeasurable (fun z ↦ |secondDiff v x z - secondDiff v x₀ z| *
      nlKernel d σ z) (volume.restrict (ball (0 : E) η)) :=
    (((aestronglyMeasurable_secondDiff hv.weighted.aestronglyMeasurable x).sub
      (aestronglyMeasurable_secondDiff hv.weighted.aestronglyMeasurable x₀)).norm.mul
        (measurable_nlKernel σ).aestronglyMeasurable).restrict
  have hb (x : E) (hx : x ∈ ball x₀ η) : ∀ᵐ z ∂volume.restrict (ball (0 : E) η),
      ‖|secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z‖ ≤
        2 * C * (‖z‖ ^ 2 * nlKernel d σ z) :=
    ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ by
      have hz' := mem_ball_zero_iff.1 hz
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (nlKernel_nonneg σ z)), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (nlKernel_nonneg σ z)
      linarith [hle x hx z hz', hle x₀ (mem_ball_self hη) z hz']
  have hi := (integrableOn_ball_kernel_sq (d := d) hd hσ hη).const_mul (2 * C)
  refine ⟨η, hη, fun x hx ↦ hi.mono' (hsm x) (hb x hx), ?_⟩
  have := continuousAt_of_dominated (x₀ := x₀) (.of_forall hsm)
    (eventually_of_mem (ball_mem_nhds x₀ hη) hb) hi
    (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_)
  · simpa [ContinuousAt] using this
  have hz' := mem_ball_zero_iff.1 hz
  have c1 : ContinuousAt (fun x ↦ v (x + z)) x₀ :=
    ContinuousAt.comp (f := fun x ↦ x + z) (hcont _ (by simpa using by linarith)) (by fun_prop)
  have c2 : ContinuousAt (fun x ↦ v (x - z)) x₀ :=
    ContinuousAt.comp (f := fun x ↦ x - z) (hcont _ (by simpa using by linarith)) (by fun_prop)
  exact (((c1.add c2).sub ((hcont x₀ (by simpa using hη)).const_mul 2)).sub
    continuousAt_const).abs.mul continuousAt_const

/-- The increments of the second differences away from the origin: the part of
`tendsto_integral_abs_secondDiff_sub` outside a ball. -/
private theorem tendsto_setIntegral_compl_ball_abs_secondDiff_sub (hd : 0 < d) (hσ0 : 0 < σ)
    {v : E → ℝ} {x₀ : E} (hv : IntegrableWeighted σ v) (hc : ContinuousAt v x₀) {η : ℝ}
    (hη : 0 < η) : (∀ x, IntegrableOn
        (fun z ↦ |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z) (ball 0 η)ᶜ) ∧
      Tendsto (fun x ↦ ∫ z in (ball (0 : E) η)ᶜ,
        |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z) (𝓝 x₀) (𝓝 0) := by
  have hs1 := hv.tendsto_setIntegral_compl_ball hσ0.le x₀ hη
  have hs2 : Tendsto (fun x ↦ ∫ z in (ball (0 : E) η)ᶜ, |v (x - z) - v (x₀ - z)| * nlKernel d σ z)
      (𝓝 x₀) (𝓝 0) := by
    refine hs1.congr fun x ↦ ?_
    rw [← setIntegral_compl_ball_comp_neg (fun z ↦ |v (x + z) - v (x₀ + z)|)]
    simp only [← sub_eq_add_neg]
  have hs3 : Tendsto (fun x ↦ 2 * |v x - v x₀| * ∫ z in (ball (0 : E) η)ᶜ, nlKernel d σ z)
      (𝓝 x₀) (𝓝 0) := by
    simpa using (((hc.tendsto.sub_const (v x₀)).abs).const_mul 2).mul_const
      (∫ z in (ball (0 : E) η)ᶜ, nlKernel d σ z)
  have j1 (x : E) : IntegrableOn (fun z ↦ |v (x + z) - v (x₀ + z)| * nlKernel d σ z)
      (ball 0 η)ᶜ := by simpa using hv.integrableOn_abs_sub hσ0.le x x₀ hη (s := 1) (by simp)
  have j2 (x : E) : IntegrableOn (fun z ↦ |v (x - z) - v (x₀ - z)| * nlKernel d σ z)
      (ball 0 η)ᶜ := by
    simpa [← sub_eq_add_neg] using hv.integrableOn_abs_sub hσ0.le x x₀ hη (s := -1) (by simp)
  have j3 (x : E) : IntegrableOn (fun z ↦ 2 * |v x - v x₀| * nlKernel d σ z) (ball 0 η)ᶜ :=
    (integrableOn_compl_ball_kernel hd hσ0 hη).const_mul _
  have hnn (x z : E) : 0 ≤ |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z :=
    mul_nonneg (abs_nonneg _) (nlKernel_nonneg σ z)
  have hle (x z : E) : |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z ≤
      |v (x + z) - v (x₀ + z)| * nlKernel d σ z + |v (x - z) - v (x₀ - z)| * nlKernel d σ z +
        2 * |v x - v x₀| * nlKernel d σ z := by
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ z)
    have h := abs_secondDiff_le (fun t ↦ v (x + t) - v (x₀ + t)) 0 z
    simp only [secondDiff, zero_add, zero_sub, add_zero, ← sub_eq_add_neg] at h ⊢
    convert h using 2
    ring
  refine ⟨fun x ↦ (((j1 x).add (j2 x)).add (j3 x)).mono'
    (((aestronglyMeasurable_secondDiff hv.aestronglyMeasurable x).sub
      (aestronglyMeasurable_secondDiff hv.aestronglyMeasurable x₀)).norm.mul
        (measurable_nlKernel σ).aestronglyMeasurable).restrict
    (.of_forall fun z ↦ (Real.norm_of_nonneg (hnn x z)).trans_le (hle x z)), ?_⟩
  have h3 := (hs1.add hs2).add hs3
  simp only [add_zero] at h3
  refine squeeze_zero (fun x ↦ integral_nonneg (hnn x)) (fun x ↦ ?_) h3
  have j12 : IntegrableOn (fun z ↦ |v (x + z) - v (x₀ + z)| * nlKernel d σ z +
      |v (x - z) - v (x₀ - z)| * nlKernel d σ z) (ball 0 η)ᶜ := (j1 x).add (j2 x)
  rw [← integral_const_mul, ← integral_add (j1 x) (j2 x), ← integral_add j12 (j3 x)]
  exact integral_mono_of_nonneg (.of_forall (hnn x)) (((j1 x).add (j2 x)).add (j3 x))
    (.of_forall (hle x))

/-- **Continuity of second differences in `L¹` with respect to the kernel**: if `v` is admissible at
`x₀`, then `∫ |δ(v, x, z) − δ(v, x₀, z)| |z|^{−d−σ} dz → 0` as `x → x₀`. -/
theorem tendsto_integral_abs_secondDiff_sub (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) {v : E → ℝ}
    {x₀ : E} (hv : IsNonlocalAdmissible σ v x₀) :
    Tendsto (fun x ↦ ∫ z, |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z)
      (𝓝 x₀) (𝓝 0) := by
  obtain ⟨η, hη, i1, hnear⟩ := exists_tendsto_setIntegral_ball_abs_secondDiff_sub hd hσ hv
  obtain ⟨N, hN, hxN, hvN⟩ := hv.contDiff
  obtain ⟨i2, hfar⟩ := tendsto_setIntegral_compl_ball_abs_secondDiff_sub hd hσ0 hv.weighted
    (hvN.continuousOn.continuousAt (hN.mem_nhds hxN)) hη
  have h := hnear.add hfar
  rw [add_zero] at h
  refine h.congr' (eventually_of_mem (ball_mem_nhds x₀ hη) fun x hx ↦ ?_)
  refine integral_add_compl measurableSet_ball ?_
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) η)]
  exact (i1 x hx).union (i2 x)

/-- **Elliptic operators which almost commute with translations preserve continuity**: `I v` is
continuous at every point of the open set `Ω` near which `v` is `C²`. -/
theorem IsNonlocalElliptic.preservesContinuity_of_modulus (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (h : IsNonlocalElliptic σ lam Lam Ω I) (hΩ : IsOpen Ω)
    {ω : ℝ → ℝ} (hI : HasTranslationModulus σ I Ω ω) : PreservesContinuity σ I Ω := by
  intro x₀ hx₀ v hv
  have hω : Tendsto (fun x ↦ ω ‖x - x₀‖) (𝓝 x₀) (𝓝 0) :=
    hI.1.comp (tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id)
  have hlim := ((tendsto_integral_abs_secondDiff_sub hd hσ0 hσ hv).const_mul
    ((2 - σ) * Lam)).add hω
  rw [mul_zero, add_zero] at hlim
  obtain ⟨N, hN, hxN, hvN⟩ := hv.contDiff
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun x ↦ dist_nonneg)
    (eventually_of_mem ((hN.inter hΩ).mem_nhds ⟨hxN, hx₀⟩) fun x ⟨hx, hxΩ⟩ ↦ ?_) hlim)
  have hvx : IsNonlocalAdmissible σ v x := ⟨hv.weighted, N, hN, hx, hvN⟩
  have e1 : x₀ + (x - x₀) = x := add_sub_cancel _ _
  have hw : IsNonlocalAdmissible σ (fun y ↦ v (y + (x - x₀))) x₀ :=
    IsNonlocalAdmissible.comp_add hσ0.le (by rwa [e1])
  have h3 := hI.2 x₀ hx₀ (x - x₀) (by rwa [e1]) v (by rwa [e1])
  have hint : Integrable fun z ↦ |secondDiff v x z - secondDiff v x₀ z| * nlKernel d σ z := by
    refine ((hvx.integrable hd hσ0 hσ).sub (hv.integrable hd hσ0 hσ)).abs.congr
      (.of_forall fun z ↦ ?_)
    simp only [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (nlKernel_nonneg σ z)]
  have h1 := h.sub_le_integral hd hσ0 hσ hl hlL hx₀ hw hv hint (fun _ ↦ abs_nonneg _) fun z ↦ by
    rw [secondDiff_comp_add, e1]
    exact le_abs_self _
  have h2 := h.sub_le_integral hd hσ0 hσ hl hlL hx₀ hv hw hint (fun _ ↦ abs_nonneg _) fun z ↦ by
    rw [secondDiff_comp_add, e1, abs_sub_comm]
    exact le_abs_self _
  rw [e1] at h3
  rw [Real.dist_eq]
  exact abs_sub_le_iff.2 ⟨by linarith [abs_le.1 h3], by linarith [abs_le.1 h3]⟩

/-- Translation invariant operators which are elliptic at one point are elliptic everywhere. -/
theorem IsNonlocalElliptic.of_isTranslationInvariant (hσ : 0 ≤ σ)
    (h : IsNonlocalElliptic σ lam Lam Ω I) (hI : IsTranslationInvariant I) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (Ω' : Set E) : IsNonlocalElliptic σ lam Lam Ω' I := by
  intro x _ v w hv hw
  have e1 : x₀ + (x - x₀) = x := add_sub_cancel _ _
  have h1 := h x₀ hx₀ (fun y ↦ v (y + (x - x₀))) (fun y ↦ w (y + (x - x₀)))
    (IsNonlocalAdmissible.comp_add hσ (by rwa [e1]))
    (IsNonlocalAdmissible.comp_add hσ (by rwa [e1]))
  rwa [hI v, hI w, isTranslationInvariant_nonlocalPucciPlus σ lam Lam (fun y ↦ v y - w y), e1] at h1

/-- **Translation invariant elliptic operators preserve continuity**: `I v` is continuous at every
point of `Ω` near which `v` is `C²`. -/
theorem IsNonlocalElliptic.preservesContinuity (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (h : IsNonlocalElliptic σ lam Lam Ω I)
    (hI : IsTranslationInvariant I) : PreservesContinuity σ I Ω := fun x hx ↦
  (h.of_isTranslationInvariant hσ0.le hI hx univ).preservesContinuity_of_modulus hd hσ0 hσ hl hlL
    isOpen_univ (hI.hasTranslationModulus σ univ) x (mem_univ x)

/-- Adding a function of `x` which is continuous on the open set `Ω` keeps the preservation of
continuity. -/
theorem PreservesContinuity.add_fun (h : PreservesContinuity σ I Ω) (hΩ : IsOpen Ω) {g : E → ℝ}
    (hg : ContinuousOn g Ω) : PreservesContinuity σ (fun v x ↦ I v x + g x) Ω :=
  fun x hx v hv ↦ (h x hx v hv).add (hg.continuousAt (hΩ.mem_nhds hx))

/-- The reflected operator `v ↦ −I(−v)` preserves continuity if `I` does. -/
theorem PreservesContinuity.neg (h : PreservesContinuity σ I Ω) :
    PreservesContinuity σ (fun v x ↦ -I (fun y ↦ -v y) x) Ω :=
  fun x hx _ hv ↦ (h x hx _ hv.neg).neg

end EllipticRegularity
