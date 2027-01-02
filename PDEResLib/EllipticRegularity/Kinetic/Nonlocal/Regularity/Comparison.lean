import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Equation.Truncation
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Regularity.Barrier

/-!
# Spreading of positivity for supersolutions with jumps

A nonnegative supersolution that is at least `1/2` near the origin lies above half of the barrier,
up to the effect of the source. The comparison principle is applied to the positive part of the
difference. A function of time is added that makes the support of this positive part compact.

## Main results

* `IsJumpSub.ae_le_of_transport_ge`: the comparison principle with classical supersolutions.
* `exists_ae_le_of_half_le`: a supersolution that is at least `1/2` near the origin is bounded below
  on a large set at later times.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ}

/-- A smooth function of time that is zero in `[0, T]` and one outside of `(-δ, T + δ)`. -/
private theorem exists_time_cutoff {δ T : ℝ} (hδ : 0 < δ) (hT : 1 ≤ T) :
    ∃ η : ℝ → ℝ, ContDiff ℝ 1 η ∧ (∀ t, η t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≥ 0, 0 ≤ deriv η t) ∧
      (∀ t ∈ Icc 0 T, η t = 0) ∧ ∀ t ∉ Ioo (-δ) (T + δ), η t = 1 := by
  have h0 {t : ℝ} (ht : t ∈ Icc 0 T) : t * (t - T) / δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.1 (by linarith [ht.2])) hδ.le
  refine ⟨fun t ↦ Real.smoothTransition (t * (t - T) / δ), Real.smoothTransition.contDiff.comp
    (by fun_prop), fun t ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun t ht ↦ ?_, fun t ht ↦ Real.smoothTransition.zero_of_nonpos (h0 ht),
    fun t ht ↦ Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 ?_)⟩
  · rcases le_or_gt t T with htT | htT
    · refine (IsLocalMin.deriv_eq_zero (.of_forall fun x ↦ ?_)).ge
      exact (Real.smoothTransition.zero_of_nonpos (h0 ⟨ht, htT⟩)).trans_le
        (Real.smoothTransition.nonneg _)
    · have h := ((hasDerivAt_id t).mul ((hasDerivAt_id t).sub_const T)).div_const δ
      refine ((Real.smoothTransition.contDiffAt.differentiableAt one_ne_zero).hasDerivAt.comp t
        h).deriv.symm ▸ mul_nonneg Real.smoothTransition.monotone.deriv_nonneg ?_
      exact div_nonneg (by simp only [id]; linarith) hδ.le
  · rcases le_or_gt t (-δ) with h | h
    · nlinarith
    · nlinarith [not_lt.1 fun h' ↦ ht ⟨h, h'⟩]

/-- The function of time in the comparison: it has slope at least `κ` for times in `[0, T + 1]`, is
at most `C κ` in `[0, T]`, and is at least `1` outside of `(-δ, T + δ)`. -/
private theorem exists_time_penalty {δ T κ : ℝ} (hδ : 0 < δ) (hT : 1 ≤ T) (hκ : 0 ≤ κ) :
    ∃ q : ℝ → ℝ, ContDiff ℝ 1 q ∧ (∃ M, ∀ t, |q t| ≤ M) ∧ (∀ t, 0 ≤ q t) ∧
      (∀ t ∈ Icc 0 (T + 1), κ ≤ deriv q t) ∧ (∀ t ∉ Ioo (-δ) (T + δ), 1 ≤ q t) ∧
      ∀ t ∈ Icc 0 T, q t ≤ (1 + (T + 1) ^ 2) * Real.pi * κ := by
  obtain ⟨η, hη, hη1, hη', hη0, hηδ⟩ := exists_time_cutoff hδ hT
  set b := κ * (1 + (T + 1) ^ 2) with hb
  have hb0 : 0 ≤ b := by positivity
  have hl (t : ℝ) : b * (Real.arctan t + Real.pi / 2) ∈ Icc 0 (b * Real.pi) :=
    ⟨mul_nonneg hb0 (by linarith [Real.neg_pi_div_two_lt_arctan t]),
      mul_le_mul_of_nonneg_left (by linarith [Real.arctan_lt_pi_div_two t]) hb0⟩
  have h0 (t : ℝ) := add_nonneg (hl t).1 (hη1 t).1
  refine ⟨fun t ↦ b * (Real.arctan t + Real.pi / 2) + η t, (contDiff_const.mul
    (Real.contDiff_arctan.add contDiff_const)).add hη, ⟨b * Real.pi + 1, fun t ↦
    (abs_of_nonneg (h0 t)).trans_le (add_le_add (hl t).2 (hη1 t).2)⟩, h0, fun t ht ↦ ?_,
    fun t ht ↦ by linarith [(hl t).1, hηδ t ht], fun t ht ↦ by linarith [(hl t).2, hη0 t ht]⟩
  have h := (((Real.hasDerivAt_arctan t).add_const (Real.pi / 2)).const_mul b).add
    (hη.differentiable one_ne_zero t).hasDerivAt
  refine (le_add_of_le_of_nonneg ?_ (hη' t ht.1)).trans_eq h.deriv.symm
  rw [hb, mul_one_div, le_div_iff₀ (by positivity)]
  gcongr
  exacts [ht.1, ht.2]

/-- The transport derivative of a function of time minus half of a function. -/
private theorem transport_time_sub {q : ℝ → ℝ} (hq : Differentiable ℝ q) {φ : Phase d → ℝ}
    (hφ : Differentiable ℝ φ) (z : Phase d) :
    transport (fun z ↦ q z.1 - 1 / 2 * φ z) z = deriv q z.1 - 1 / 2 * transport φ z := by
  have h := ((hq z.1).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst).sub
    ((hφ z).hasFDerivAt.const_mul (1 / 2))
  change fderiv ℝ (q ∘ Prod.fst - fun y ↦ 1 / 2 * φ y) z _ = _
  rw [h.fderiv]
  simp [transport]

/-- **The comparison principle**: a subsolution `f` lies below a bounded classical supersolution `φ`
if this holds outside of a compact set. -/
theorem IsJumpSub.ae_le_of_transport_ge {s lam Lam R : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam) {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsJumpKernel s lam Lam R K) {U k : Set (Phase d)} (hU : IsOpen U)
    (hUR : U ⊆ velocityBall d R) {f h φ : Phase d → ℝ} (hf : IsJumpSub s K U f h)
    (hφ : ContDiff ℝ 1 φ) {M N : ℝ} (hM : ∀ z, |φ z| ≤ M)
    (hN : ∀ z w, |velocitySecondDiff φ z w| ≤ N * min 1 (‖w‖ ^ 2)) (hk : IsCompact k) (hkU : k ⊆ U)
    (hfk : ∀ᵐ z, z ∉ k → f z ≤ φ z) (hφk : ∀ z ∈ k, h z + jumpOperator K φ z ≤ transport φ z) :
    f ≤ᵐ[volume] φ := by
  have hzero := (hf.truncation hs hs1 hLam hK hU hUR hφ hM hN hk hkU hfk).ae_eq_zero hs hs1 hlam
    hLam hK hk (hkU.trans hUR) (.of_forall fun z ↦ indicator_nonneg (fun _ _ ↦ le_max_right _ _) z)
    (fun z hz ↦ indicator_of_notMem hz _) (.of_forall
      (indicator_nonpos fun z hz ↦ sub_nonpos.2 (hφk z (And.left hz))))
  filter_upwards [hzero, hfk] with z h1 h2
  by_cases hz : z ∈ k
  · rw [indicator_of_mem hz] at h1
    exact sub_nonpos.1 (max_eq_right_iff.1 h1)
  · exact h2 hz

/-- The second differences of a function of time minus half of a function. -/
private theorem velocitySecondDiff_time_sub (q : ℝ → ℝ) (φ : Phase d → ℝ) (z : Phase d)
    (w : EuclideanSpace ℝ (Fin d)) : velocitySecondDiff (fun z ↦ q z.1 - 1 / 2 * φ z) z w =
      -(1 / 2) * velocitySecondDiff φ z w := by
  simp [velocitySecondDiff, jump]; ring

/-- The jump operator of a function of time minus half of a function. -/
private theorem jumpOperator_time_sub (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ → ℝ)
    (φ : Phase d → ℝ) (z : Phase d) :
    jumpOperator K (fun z ↦ q z.1 - 1 / 2 * φ z) z = -(1 / 2) * jumpOperator K φ z := by
  simp only [jumpOperator, velocitySecondDiff_time_sub, mul_assoc, integral_const_mul]
  ring

/-- **Spreading of positivity**: a nonnegative supersolution `u`, `(∂ₜ + v · ∇ₓ) u ≥ L u - κ`, with
`u ≥ 1/2` near the origin is at least `θ - A κ` at times in `(1, T)` for `|x|, |v| < R₀`. -/
theorem exists_ae_le_of_half_le (d : ℕ) {s lam Lam : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) {r₀ R₀ T : ℝ} (hr₀ : 0 < r₀) (hT : 1 ≤ T) :
    ∃ R θ A : ℝ, 0 < R ∧ 0 < θ ∧ 0 < A ∧
      ∀ (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (u : Phase d → ℝ) (κ : ℝ),
      IsJumpKernel s lam Lam R K → 0 ≤ κ → IsJumpSub s K (ball 0 R) (-u) (fun _ ↦ κ) →
      (∀ᵐ z, 0 ≤ u z) → (∀ᵐ z ∂volume.restrict (ball 0 r₀), 1 / 2 ≤ u z) →
      ∀ᵐ z ∂volume.restrict (Ioo 1 T ×ˢ ball 0 R₀), θ - A * κ ≤ u z := by
  obtain ⟨R₁, θ, δ, N, φ, hR₁, hθ, hδ, hφ, hφ01, hN, hφR, hφr, hφθ, hφK⟩ :=
    exists_barrier (R₀ := R₀) d hs hs1 hlam hLam hr₀ hT
  refine ⟨T + 1 + R₁, θ / 2, (1 + (T + 1) ^ 2) * Real.pi, by positivity, by positivity,
    by positivity, fun K u κ hK hκ hu hu0 hur ↦ ?_⟩
  obtain ⟨δ₁, hδ₁0, hδ₁⟩ := exists_between (lt_min hδ (lt_min hr₀ one_pos))
  obtain ⟨hδ₁δ, hδ₁r, hδ₁1⟩ := by simpa only [lt_min_iff] using hδ₁
  obtain ⟨q, hq, ⟨M, hM⟩, hq0, hqκ, hq1, hqT⟩ := exists_time_penalty hδ₁0 hT hκ
  have hkU : Icc 0 (T + δ₁) ×ˢ closedBall 0 R₁ ⊆ ball (0 : Phase d) (T + 1 + R₁) := fun z hz ↦
    mem_ball_zero_iff.2 (max_lt (abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩)
      (by linarith [mem_closedBall_zero_iff.1 hz.2]))
  have hout : ∀ᵐ z, z ∉ Icc 0 (T + δ₁) ×ˢ closedBall 0 R₁ → (-u) z ≤ q z.1 - 1 / 2 * φ z := by
    filter_upwards [hu0, (ae_restrict_iff' measurableSet_ball).1 hur] with z h0 h1 hzk
    have h2 := (hφ01 z).2
    have hqz := hq0 z.1
    simp only [Pi.neg_apply]
    by_cases ht : z.1 ∈ Ioo (-δ₁) (T + δ₁)
    · rcases le_or_gt R₁ ‖z.2‖ with hz | hz
      · linarith [hφR z ⟨by linarith [ht.1], by linarith [ht.2]⟩ hz]
      have ht0 : z.1 < 0 := not_le.1 fun h ↦ hzk ⟨⟨h, ht.2.le⟩, mem_closedBall_zero_iff.2 hz.le⟩
      rcases le_or_gt r₀ ‖z.2‖ with hz | hz
      · linarith [hφr z ⟨by linarith [ht.1], by linarith⟩ hz]
      · linarith [h1 (mem_ball_zero_iff.2 (max_lt (abs_lt.2
          ⟨by linarith [ht.1], by linarith⟩) hz))]
    · linarith [hq1 _ ht]
  have hle := hu.ae_le_of_transport_ge hs hs1 hlam.le hLam hK isOpen_ball
    (ball_subset_velocityBall le_rfl) (φ := fun z ↦ q z.1 - 1 / 2 * φ z)
    ((hq.comp contDiff_fst).sub (contDiff_const.mul hφ)) (M := M + 1) (N := N)
    (fun z ↦ (abs_sub _ _).trans (add_le_add (hM _) (by
      rw [abs_mul, abs_of_nonneg (hφ01 z).1]; norm_num; linarith [(hφ01 z).2])))
    (fun z w ↦ by
      rw [velocitySecondDiff_time_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans (hN z w))
    (isCompact_Icc.prod (isCompact_closedBall _ _)) hkU hout
    fun z ⟨ht, _⟩ ↦ by
      have h1 := hφK K (hK.mono (by linarith)) z ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [jumpOperator_time_sub, transport_time_sub (hq.differentiable one_ne_zero)
        (hφ.differentiable one_ne_zero)]
      linarith [hqκ z.1 ⟨ht.1, by linarith [ht.2]⟩]
  refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_ball)).2 ?_
  filter_upwards [hle] with z h hz
  have h1 := hφθ z ⟨hz.1.1.le, hz.1.2.le⟩ (mem_ball_zero_iff.1 hz.2).le
  have h2 := hqT z.1 ⟨by linarith [hz.1.1], hz.1.2.le⟩
  simp only [Pi.neg_apply] at h
  linarith

end EllipticRegularity.Kinetic.Nonlocal
