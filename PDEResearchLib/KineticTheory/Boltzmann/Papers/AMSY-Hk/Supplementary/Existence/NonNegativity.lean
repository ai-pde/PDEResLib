import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.NonNegativity.NegativePartTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator

/-! # The negative-part test for the frozen linear equation -/

open MeasureTheory Metric PDEResLib Filter WeakConv
open scoped Topology ENNReal InnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

section L2Energy

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Chain rule for the negative-part energy along a smooth L² path. -/
theorem hasDerivAt_negativePartEnergy {u : ℝ → Lp ℝ 2 ν} {u' : Lp ℝ 2 ν} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun r => negativePartEnergy (u r)) ⟪signedNegativePartL2 (u t), u'⟫_ℝ t := by
  exact (hasFDerivAt_negativePartEnergy (u t)).comp_hasDerivAt t hu

/-- The time chain rule in the negative-part test on a smooth
approximation of the solution in the real pivot. -/
theorem integral_negativePartEnergy_derivative {u u' : ℝ → Lp ℝ 2 ν} {a b : ℝ}
    (hu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t) (hu' : ContinuousOn u' (Set.uIcc a b)) :
    (∫ t in a..b, ⟪signedNegativePartL2 (u t), u' t⟫_ℝ) =
      negativePartEnergy (u b) - negativePartEnergy (u a) := by
  have hcont : ContinuousOn u (Set.uIcc a b) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hsigned := lipschitzWith_signedNegativePartL2.continuous.comp_continuousOn hcont
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_negativePartEnergy (hu t ht))
    ((hsigned.inner hu').intervalIntegrable)

section Fibers

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

end Fibers

end L2Energy

/-- If `0 ≤ B`, then `a * (B * min b 0 - A * min a 0)` is bounded above by `min a 0 * (B * min b 0
- A * min a 0)`. -/
private theorem mul_sub_weighted_min_le (a b A B : ℝ) (hB : 0 ≤ B) :
    a * (B * min b 0 - A * min a 0) ≤ min a 0 * (B * min b 0 - A * min a 0) := by
  by_cases ha : a ≤ 0
  · rw [min_eq_left ha]
  · rw [min_eq_right (le_of_lt (lt_of_not_ge ha)), mul_zero, sub_zero, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (lt_of_not_ge ha))
      (mul_nonpos_of_nonneg_of_nonpos hB (min_le_right _ _))

/-- The nonnegative part of the evolving density contributes a nonpositive
term when the frozen collision operator is tested against the signed negative part
times a nonnegative velocity weight. This is the cutoff comparison used after
(7.15), stated on the integrable domain of the two pairings. -/
theorem integral_collision_negPart_le {K : CollisionKernel d}
    {G F W : Vel d → ℝ} (hG : ∀ v, 0 ≤ G v) (hW : ∀ v, 0 ≤ W v) :
    let n (v : Vel d) := min (F v) 0
    let test (v : Vel d) := W v * n v
    let I (f : Vel d → ℝ) (x : Z) :=
      G x.1.2 * f x.1.1 *
        (test (postVel x.1.1 x.1.2 x.2) - test x.1.1)
    Integrable (I F) K.collisionMeasure → Integrable (I n) K.collisionMeasure →
      (∫ x, I F x ∂K.collisionMeasure) ≤ ∫ x, I n x ∂K.collisionMeasure := by
  intro n test I hF hn
  apply integral_mono hF hn
  intro x
  let v := x.1.1
  let p := postVel v x.1.2 x.2
  have h := mul_sub_weighted_min_le (F v) (F p) (W v) (W p) (hW p)
  have he (f : Vel d → ℝ) : I f x = G x.1.2 * (f v * (test p - test v)) := by
    simp only [I, v, p, mul_assoc]
  rw [he F, he n]
  exact mul_le_mul_of_nonneg_left h (hG x.1.2)

/-- Positivity of the approximating full densities survives the weak L² limit
in the vanishing-viscosity construction of Lemma 7.1. -/
theorem ae_nonnegative_of_weakTendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → Lp ℝ 2 μ} {f : Lp ℝ 2 μ} (h : WeakConv.WeakTendsto u f)
    (hu : ∀ n, ∀ᵐ x ∂μ, 0 ≤ u n x) : ∀ᵐ x ∂μ, 0 ≤ f x := by
  let P : Set (Lp ℝ 2 μ) := {f | ∀ᵐ x ∂μ, 0 ≤ f x}
  have hClosed : IsClosed P := by
    rw [← isSeqClosed_iff_isClosed]
    intro w wlim hw hlim
    have hs : Tendsto (fun n => eLpNorm (⇑(w n) - ⇑wlim) 2 μ) atTop (𝓝 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' w wlim).mp hlim
    have hm : TendstoInMeasure μ (fun n => ⇑(w n)) atTop ⇑wlim :=
      tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => Lp.aestronglyMeasurable (w n))
        (Lp.aestronglyMeasurable wlim) hs
    obtain ⟨ns, -, hae⟩ := hm.exists_seq_tendsto_ae
    have hall : ∀ᵐ x ∂μ, ∀ i, 0 ≤ w (ns i) x := ae_all_iff.mpr fun i => hw (ns i)
    show ∀ᵐ x ∂μ, 0 ≤ wlim x
    filter_upwards [hae, hall] with x hx hnonneg
    exact ge_of_tendsto' hx hnonneg
  have hConvex : Convex ℝ P := by
    intro f₁ h₁ f₂ h₂ a b ha hb _
    change ∀ᵐ x ∂μ, 0 ≤ (a • f₁ + b • f₂ : Lp ℝ 2 μ) x
    filter_upwards [Lp.coeFn_add (a • f₁) (b • f₂), Lp.coeFn_smul a f₁, Lp.coeFn_smul b f₂,
      h₁, h₂] with x hadd hsa hsb hf₁ hf₂
    rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hf₁) (mul_nonneg hb hf₂)
  exact WeakConv.mem_of_weakTendsto_of_isClosed_convex hClosed hConvex hu h

/-- Taking the negative part in (7.15) preserves the weighted velocity
Lebesgue and fractional Sobolev bounds. -/
theorem weighted_negativePart_profiles_le {w s : ℝ} {F : Vel d → ℝ}
    (hF : MemLp (fun v => bracket v ^ w * F v) 2 volume) :
    let g (v : Vel d) := bracket v ^ w * F v
    let gNeg (v : Vel d) := bracket v ^ w * min (F v) 0
    MemLp gNeg 2 volume ∧ fracDiffENorm volume Set.univ 2 s gNeg ≤
      fracDiffENorm volume Set.univ 2 s g := by
  intro g gNeg
  have he (v : Vel d) : gNeg v = min (g v) 0 := by
    change bracket v ^ w * min (F v) 0 = min (bracket v ^ w * F v) 0
    rw [mul_min_of_nonneg _ _ (bracket_rpow_nonneg _ _), mul_zero]
  have hm : AEStronglyMeasurable gNeg volume := by
    rw [funext he]
    exact ((continuous_id.min continuous_const).comp_aestronglyMeasurable
      hF.aestronglyMeasurable)
  have hLip : LipschitzWith 1 (fun r : ℝ => min r 0) := LipschitzWith.id.min_const _
  refine ⟨hF.of_le hm (ae_of_all _ fun v => ?_), ?_⟩
  · rw [he]
    simpa only [min_self, sub_zero, NNReal.coe_one, one_mul] using hLip.norm_sub_le (g v) 0
  · refine (fracDiffENorm_le_mul_of_norm_sub_le (C := 1) (g := g) ?_).trans_eq (by simp)
    intro x y
    rw [he x, he y]
    simpa only [NNReal.coe_one, one_mul] using hLip.norm_sub_le (g x) (g y)

/-- Assume `p` converges to `p₀` at infinity, `∀ n, ‖u n‖ ≤ M`, and `WeakTendsto u u₀`. Then the
map `fun n => B (u n) (p n)` converges to `B u₀ p₀` at infinity. -/
private theorem tendsto_bilinear_signedNegativePart {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) {u : ℕ → E} {u₀ : E} {p : ℕ → F} {p₀ : F}
    (hu : WeakTendsto u u₀) (hp : Tendsto p atTop (𝓝 p₀))
    {M : ℝ} (hU : ∀ n, ‖u n‖ ≤ M) :
    Tendsto (fun n => B (u n) (p n)) atTop (𝓝 (B u₀ p₀)) := by
  have h₀ : Tendsto (fun n => B (u n) p₀) atTop (𝓝 (B u₀ p₀)) := hu (B.flip p₀)
  have h₁ : Tendsto (fun n => B (u n) (p n - p₀)) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero_norm (a := fun n => (‖B‖ * M) * ‖p n - p₀‖)
    · intro n
      exact ((B (u n)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((B.le_opNorm (u n)).trans (mul_le_mul_of_nonneg_left (hU n) (norm_nonneg B)))
        (norm_nonneg _))
    · simpa only [sub_self, norm_zero, mul_zero] using
        (tendsto_const_nhds (x := ‖B‖ * M)).mul ((hp.sub (tendsto_const_nhds (x := p₀))).norm)
  have ht := h₀.add h₁
  simp only [map_sub, add_sub_cancel, add_zero] at ht
  exact ht

/-- In the time-regularized negative-part test, strong convergence of the
dual derivative can be paired with weak convergence of the negative parts. -/
theorem tendsto_integral_negativePart_dual_pairing {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : Measure ℝ} {u : ℕ → Lp E 2 ν} {u₀ : Lp E 2 ν}
    {p : ℕ → Lp (StrongDual ℝ E) 2 ν} {p₀ : Lp (StrongDual ℝ E) 2 ν}
    (hu : WeakTendsto u u₀) (hp : Tendsto p atTop (𝓝 p₀))
    {M : ℝ} (hU : ∀ n, ‖u n‖ ≤ M) :
    Tendsto (fun n => ∫ t, p n t (u n t) ∂ν) atTop (𝓝 (∫ t, p₀ t (u₀ t) ∂ν)) := by
  let A : E →L[ℝ] StrongDual ℝ E →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  let B := A.lpPairing ν 2 2
  have hB (y : Lp E 2 ν) (z : Lp (StrongDual ℝ E) 2 ν) :
      B y z = ∫ t, z t (y t) ∂ν :=
    ContinuousLinearMap.lpPairing_eq_integral A y z
  simpa only [hB] using tendsto_bilinear_signedNegativePart B hu hp hU

end KineticTheory.Boltzmann.AMSY
