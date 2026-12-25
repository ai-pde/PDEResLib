import PDE.Equations.Parabolic.MaximumPrinciples.SubsolutionComparison
import PDE.Equations.Parabolic.MaximumPrinciples.ZerothOrderMinimumPrinciple
import PDE.Basics.Heat.HeatBoundedUniquenessND
import PDE.Basics.Heat.HeatComparisonMonotoneReaction
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Propagation of positivity for supersolutions of the heat equation

The technical heart of the **strong parabolic maximum principle** for the heat equation, proved
here by an explicit heat-kernel barrier (no Harnack inequality and no heat-ball mean value
formula are needed).

Let `v ≥ 0` be a supersolution of the heat equation (`∂ₜv ≥ Δv`) on a cylinder
`B̄(x₁, R) × [t₁, t₁ + T]`, and suppose `v(·, t₁) ≥ η > 0` on the small ball `B(x₁, r)`,
`2r < R`. Then `v(x, t₁ + T) > 0` for every `x ∈ B̄(x₁, R − 2r)`, provided
`T ≤ (R − r)²/(2n)` (`positivity_propagation`).

**Proof.** Let `φ` be a smooth bump with `φ = 1` on `B̄(x₁, r/2)`, `0 ≤ φ ≤ 1`, `supp φ = B(x₁, r)`,
and let `P = K ∗ φ` be its heat-kernel solution (`Heat.heatExtND 1 φ`), extended by `φ` at time
`0`; `P` is continuous on `ℝⁿ × [0,∞)`, `C²` in `x` and solves `∂ₜP = ΔP` for `t > 0`. Let
`c = max P` over the lateral boundary `∂B(x₁,R) × [0,T]`. The function `w = η (P − c)` is a heat
solution with `w ≤ v(·, t₁ + ·)` on the parabolic boundary of `B(x₁,R) × (0,T]` (at time `0`:
`η φ ≤ v(·,t₁)`; on the lateral boundary: `w ≤ 0 ≤ v`), so `w ≤ v(·, t₁ + ·)` by the
sub/supersolution comparison principle. Finally `P(x,T) > c`: writing `R' = R − r`, for
`y ∈ supp φ` one has `‖x − y‖ < R' < ‖x' − y‖` for every lateral point `x'`, and the Gaussian
kernel satisfies `K(z', s') < K(z, s)` whenever `‖z‖ < R' < ‖z'‖` and `0 < s' ≤ s ≤ R'²/(2n)`
(`heatKernelND_one_lt_of_lt_of_lt`: the time monotonicity of `s ↦ s^{−n/2} e^{−R'²/(4s)}` on
`(0, R'²/(2n)]` follows from `log(s/s') ≤ s/s' − 1`), so `P(x,T) > P(x',s')` for all lateral
`(x', s')` (`heatConvolutionHKND_bump_lt`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace Parabolic.HeatPositivity

open Heat

variable {n : ℕ}

/-! ### The Gaussian kernel with `α = 1` -/

/-- `K₁(z, s) = exp(−(n/2) log(4πs) − ‖z‖²/(4s))` for `s > 0`. -/
theorem heatKernelND_one_eq {s : ℝ} (hs : 0 < s) (z : E n) :
    heatKernelND 1 z s =
      Real.exp (-((n : ℝ) / 2) * Real.log (4 * Real.pi * s) - ‖z‖ ^ 2 / (4 * s)) := by
  unfold heatKernelND
  have h4 : 0 < 4 * Real.pi * s := by positivity
  have hsqrt : Real.sqrt (4 * Real.pi * 1 * s) ^ n = (4 * Real.pi * s) ^ ((n : ℝ) / 2) := by
    rw [mul_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h4.le]
    congr 1; ring
  rw [hsqrt, one_div, ← Real.rpow_neg h4.le, Real.rpow_def_of_pos h4, ← Real.exp_add, mul_one]
  congr 1; ring

/-- Time monotonicity of `s ↦ K₁` at fixed radius `R`: for `0 < s' ≤ s ≤ R²/(2n)`,
`exp(−(n/2) log(4πs') − R²/(4s')) ≤ exp(−(n/2) log(4πs) − R²/(4s))`. -/
theorem kernel_profile_mono {R s s' : ℝ} (hs' : 0 < s') (hss' : s' ≤ s)
    (hsR : 2 * n * s ≤ R ^ 2) :
    Real.exp (-((n : ℝ) / 2) * Real.log (4 * Real.pi * s') - R ^ 2 / (4 * s')) ≤
      Real.exp (-((n : ℝ) / 2) * Real.log (4 * Real.pi * s) - R ^ 2 / (4 * s)) := by
  have hs : 0 < s := hs'.trans_le hss'
  rw [Real.exp_le_exp]
  have hlog : Real.log (4 * Real.pi * s) - Real.log (4 * Real.pi * s') = Real.log (s / s') := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have hle : Real.log (s / s') ≤ s / s' - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hkey : (n : ℝ) / 2 * (s / s' - 1) ≤ R ^ 2 / (4 * s') - R ^ 2 / (4 * s) := by
    have hid : R ^ 2 / (4 * s') - R ^ 2 / (4 * s) - (n : ℝ) / 2 * (s / s' - 1)
        = (s - s') / s' * (R ^ 2 / (4 * s) - (n : ℝ) / 2) := by
      field_simp
    have h1 : 0 ≤ (s - s') / s' := div_nonneg (by linarith) hs'.le
    have h2 : 0 ≤ R ^ 2 / (4 * s) - (n : ℝ) / 2 := by
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    nlinarith [mul_nonneg h1 h2]
  have h3 : (n : ℝ) / 2 * (Real.log (4 * Real.pi * s) - Real.log (4 * Real.pi * s')) ≤
      R ^ 2 / (4 * s') - R ^ 2 / (4 * s) := by
    rw [hlog]
    calc (n : ℝ) / 2 * Real.log (s / s') ≤ (n : ℝ) / 2 * (s / s' - 1) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ _ := hkey
  linarith

/-- **Gaussian comparison**: if `‖z‖ < R < ‖z'‖` and `0 < s' ≤ s ≤ R²/(2n)`, then
`K₁(z', s') < K₁(z, s)`. -/
theorem heatKernelND_one_lt_of_lt_of_lt {R s s' : ℝ} (hs' : 0 < s') (hss' : s' ≤ s)
    (hsR : 2 * n * s ≤ R ^ 2) {z z' : E n} (hz : ‖z‖ < R) (hz' : R < ‖z'‖) :
    heatKernelND 1 z' s' < heatKernelND 1 z s := by
  have hs : 0 < s := hs'.trans_le hss'
  rw [heatKernelND_one_eq hs', heatKernelND_one_eq hs]
  have hR : 0 ≤ R := (norm_nonneg z).trans hz.le
  have h1 : Real.exp (-((n : ℝ) / 2) * Real.log (4 * Real.pi * s') - ‖z'‖ ^ 2 / (4 * s')) <
      Real.exp (-((n : ℝ) / 2) * Real.log (4 * Real.pi * s') - R ^ 2 / (4 * s')) := by
    rw [Real.exp_lt_exp]
    have : R ^ 2 < ‖z'‖ ^ 2 := by nlinarith
    have : R ^ 2 / (4 * s') < ‖z'‖ ^ 2 / (4 * s') := div_lt_div_of_pos_right this (by positivity)
    linarith
  have h2 := kernel_profile_mono (R := R) hs' hss' hsR
  have h3 : Real.exp (-((n : ℝ) / 2) * Real.log (4 * Real.pi * s) - R ^ 2 / (4 * s)) <
      Real.exp (-((n : ℝ) / 2) * Real.log (4 * Real.pi * s) - ‖z‖ ^ 2 / (4 * s)) := by
    rw [Real.exp_lt_exp]
    have : ‖z‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg z]
    have : ‖z‖ ^ 2 / (4 * s) < R ^ 2 / (4 * s) := div_lt_div_of_pos_right this (by positivity)
    linarith
  exact h1.trans (h2.trans_lt h3)

/-! ### The heat-kernel solution of a bump -/

/-- The smooth bump centred at `x₁`: `φ = 1` on `B̄(x₁, r/2)`, `0 ≤ φ ≤ 1`, `supp φ = B(x₁, r)`. -/
noncomputable def bump (x₁ : E n) {r : ℝ} (hr : 0 < r) : ContDiffBump x₁ :=
  ⟨r / 2, r, by positivity, by linarith⟩

theorem bump_rOut (x₁ : E n) {r : ℝ} (hr : 0 < r) : (bump x₁ hr).rOut = r := rfl

theorem abs_bump_le (x₁ : E n) {r : ℝ} (hr : 0 < r) (y : E n) : |bump x₁ hr y| ≤ 1 := by
  rw [abs_of_nonneg (bump x₁ hr).nonneg]
  exact (bump x₁ hr).le_one

theorem bump_mem_ball_of_ne_zero (x₁ : E n) {r : ℝ} (hr : 0 < r) {y : E n}
    (hy : bump x₁ hr y ≠ 0) : y ∈ ball x₁ r := by
  have : y ∈ Function.support (bump x₁ hr) := hy
  rwa [(bump x₁ hr).support_eq] at this

/-- Integrability of `K₁(x − ·, s) φ`. -/
theorem integrable_heatKernelND_mul_bump (x₁ : E n) {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 < s)
    (x : E n) : Integrable (fun y => heatKernelND 1 (x - y) s * bump x₁ hr y) :=
  (integrable_heatKernelND_slice one_pos hs x).mul_bdd (bump x₁ hr).continuous.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_bump_le x₁ hr y)

/-- `K₁ ∗ φ > 0` for `s > 0`. -/
theorem heatConvolutionHKND_bump_pos (x₁ : E n) {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 < s)
    (x : E n) : 0 < heatConvolutionHKND 1 (bump x₁ hr) x s := by
  unfold heatConvolutionHKND
  have hnn : 0 ≤ fun y => heatKernelND 1 (x - y) s * bump x₁ hr y := fun y =>
    mul_nonneg (heatKernelND_pos (α := 1) (t := s) one_pos hs).le (bump x₁ hr).nonneg
  rw [integral_pos_iff_support_of_nonneg hnn (integrable_heatKernelND_mul_bump x₁ hr hs x)]
  refine lt_of_lt_of_le (measure_ball_pos volume x₁ hr) (measure_mono fun y hy => ?_)
  exact (mul_pos (heatKernelND_pos (α := 1) (t := s) one_pos hs) ((bump x₁ hr).pos_of_mem_ball hy)).ne'

theorem heatExtND_bump_nonneg (x₁ : E n) {r : ℝ} (hr : 0 < r) (x : E n) (s : ℝ) :
    0 ≤ heatExtND 1 (bump x₁ hr) x s := by
  unfold heatExtND
  split_ifs with h
  · exact (heatConvolutionHKND_bump_pos x₁ hr h x).le
  · exact (bump x₁ hr).nonneg

/-- **Strict comparison of kernel solutions**: for `0 < s' ≤ s ≤ R'²/(2n)`, a target point `x`
with `‖x − x₁‖ + r ≤ R'` and a far point `x'` with `‖x' − x₁‖ ≥ R' + r`,
`(K₁ ∗ φ)(x', s') < (K₁ ∗ φ)(x, s)`. -/
theorem heatConvolutionHKND_bump_lt (x₁ : E n) {r : ℝ} (hr : 0 < r) {R' s s' : ℝ}
    (hs' : 0 < s') (hss' : s' ≤ s) (hsR : 2 * n * s ≤ R' ^ 2) {x x' : E n}
    (hx : ‖x - x₁‖ + r ≤ R') (hx' : R' + r ≤ ‖x' - x₁‖) :
    heatConvolutionHKND 1 (bump x₁ hr) x' s' < heatConvolutionHKND 1 (bump x₁ hr) x s := by
  set φ := bump x₁ hr with hφ
  have hs : 0 < s := hs'.trans_le hss'
  have hI1 := integrable_heatKernelND_mul_bump x₁ hr hs x
  have hI2 := integrable_heatKernelND_mul_bump x₁ hr hs' x'
  -- the pointwise kernel comparison on the support of `φ`
  have hker : ∀ y ∈ ball x₁ r, heatKernelND 1 (x' - y) s' < heatKernelND 1 (x - y) s := by
    intro y hy
    have hyr : ‖y - x₁‖ < r := by rw [← dist_eq_norm]; exact mem_ball.mp hy
    refine heatKernelND_one_lt_of_lt_of_lt hs' hss' hsR ?_ ?_
    · calc ‖x - y‖ ≤ ‖x - x₁‖ + ‖x₁ - y‖ := norm_sub_le_norm_sub_add_norm_sub x x₁ y
        _ < ‖x - x₁‖ + r := by rw [norm_sub_rev x₁ y]; linarith
        _ ≤ R' := hx
    · have h1 := norm_sub_norm_le (x' - x₁) (y - x₁)
      rw [sub_sub_sub_cancel_right] at h1
      linarith
  have hnn : 0 ≤ fun y => heatKernelND 1 (x - y) s * φ y - heatKernelND 1 (x' - y) s' * φ y := by
    intro y
    simp only [Pi.zero_apply]
    rw [← sub_mul]
    by_cases hy : φ y = 0
    · rw [hy, mul_zero]
    · exact mul_nonneg (sub_nonneg.mpr (hker y (bump_mem_ball_of_ne_zero x₁ hr hy)).le) φ.nonneg
  unfold heatConvolutionHKND
  rw [← sub_pos, ← integral_sub hI1 hI2,
    integral_pos_iff_support_of_nonneg hnn (hI1.sub hI2)]
  refine lt_of_lt_of_le (measure_ball_pos volume x₁ hr) (measure_mono fun y hy => ?_)
  show heatKernelND 1 (x - y) s * φ y - heatKernelND 1 (x' - y) s' * φ y ≠ 0
  rw [← sub_mul]
  exact (mul_pos (sub_pos.mpr (hker y hy)) (φ.pos_of_mem_ball hy)).ne'

/-- The same comparison for the extension `heatExtND` (allowing `s' = 0`). -/
theorem heatExtND_bump_lt (x₁ : E n) {r : ℝ} (hr : 0 < r) {R' s s' : ℝ}
    (hs : 0 < s) (hs' : 0 ≤ s') (hss' : s' ≤ s) (hsR : 2 * n * s ≤ R' ^ 2) {x x' : E n}
    (hx : ‖x - x₁‖ + r ≤ R') (hx' : R' + r ≤ ‖x' - x₁‖) :
    heatExtND 1 (bump x₁ hr) x' s' < heatExtND 1 (bump x₁ hr) x s := by
  rw [heatExtND_of_pos hs]
  rcases hs'.lt_or_eq with h | h
  · rw [heatExtND_of_pos h]
    exact heatConvolutionHKND_bump_lt x₁ hr h hss' hsR hx hx'
  · rw [← h, heatExtND_zero]
    have hR' : 0 ≤ R' := by linarith [norm_nonneg (x - x₁)]
    have h0 : bump x₁ hr x' = 0 := by
      apply (bump x₁ hr).zero_of_le_dist
      rw [bump_rOut, dist_eq_norm]
      linarith
    rw [h0]
    exact heatConvolutionHKND_bump_pos x₁ hr hs x

/-! ### One-window propagation of positivity -/

/-- **Propagation of positivity** for a nonnegative supersolution `v` of the heat equation on the
cylinder `B̄(x₁,R) × [t₁, t₁ + T]`, `2r < R`, `T ≤ (R − r)²/(2n)`: if `v(·, t₁) ≥ η > 0` on
`B(x₁, r)`, then `v(x, t₁ + T) > 0` for every `x ∈ B̄(x₁, R − 2r)`. -/
theorem positivity_propagation (hn : 0 < n) {x₁ : E n} {r R : ℝ} (hr : 0 < r) (hrR : 2 * r < R)
    {v d : E n → ℝ → ℝ} {t₁ T : ℝ} (hT : 0 < T) (hTR : 2 * n * T ≤ (R - r) ^ 2)
    (hcont : ContinuousOn (fun p : E n × ℝ => v p.1 p.2) (closedBall x₁ R ×ˢ Icc t₁ (t₁ + T)))
    (hspace : ∀ x ∈ ball x₁ R, ∀ t ∈ Ioc t₁ (t₁ + T), ContDiffAt ℝ 2 (fun y => v y t) x)
    (htime : ∀ x ∈ ball x₁ R, ∀ t ∈ Ioc t₁ (t₁ + T), HasDerivAt (v x) (d x t) t)
    (hsuper : ∀ x ∈ ball x₁ R, ∀ t ∈ Ioc t₁ (t₁ + T), laplacian (fun y => v y t) x ≤ d x t)
    (hnonneg : ∀ x ∈ closedBall x₁ R, ∀ t ∈ Icc t₁ (t₁ + T), 0 ≤ v x t)
    {η : ℝ} (hη : 0 < η) (hinit : ∀ x ∈ ball x₁ r, η ≤ v x t₁) :
    ∀ x ∈ closedBall x₁ (R - 2 * r), 0 < v x (t₁ + T) := by
  intro x hx
  have hR : 0 < R := by linarith
  set φ := bump x₁ hr with hφ
  have hφc : Continuous φ := φ.continuous
  have hφm : AEStronglyMeasurable φ volume := hφc.aestronglyMeasurable
  have hφB : ∀ y, |φ y| ≤ 1 := abs_bump_le x₁ hr
  set P : E n → ℝ → ℝ := heatExtND 1 φ with hP
  have hPcont : ContinuousOn (fun p : E n × ℝ => P p.1 p.2) (univ ×ˢ Ici 0) :=
    continuousOn_heatExtND hn one_pos hφc hφB
  have hPs : ∀ s, 0 < s → (fun z => P z s) = fun z => heatConvolutionHKND 1 φ z s :=
    fun s hs => funext fun z => heatExtND_of_pos hs z
  -- the lateral maximum of `P`
  set K : Set (E n × ℝ) := sphere x₁ R ×ˢ Icc 0 T with hK
  have hKc : IsCompact K := (isCompact_sphere x₁ R).prod isCompact_Icc
  have hKne : K.Nonempty := by
    refine ⟨(x₁ + R • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ), 0), ?_, ?_⟩
    · show dist _ x₁ = R
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one,
        mul_one, Real.norm_eq_abs, abs_of_pos hR]
    · exact ⟨le_rfl, hT.le⟩
  obtain ⟨⟨x', s'⟩, hK', hmax⟩ := hKc.exists_isMaxOn hKne
    (hPcont.mono fun p hp => ⟨trivial, hp.2.1⟩)
  have hx'R : ‖x' - x₁‖ = R := by rw [← dist_eq_norm]; exact hK'.1
  have hs'I : s' ∈ Icc 0 T := hK'.2
  set c : ℝ := P x' s' with hc
  have hc0 : 0 ≤ c := heatExtND_bump_nonneg x₁ hr x' s'
  -- the comparison functions
  set u₁ : E n → ℝ → ℝ := fun y s => η * (P y s - c) with hu₁
  set u₂ : E n → ℝ → ℝ := fun y s => v y (t₁ + s) with hu₂
  have hclos : closure (ball x₁ R) = closedBall x₁ R := closure_ball x₁ hR.ne'
  have hfr : frontier (ball x₁ R) = sphere x₁ R := frontier_ball x₁ hR.ne'
  have h₁_cont : ContinuousOn (fun p : E n × ℝ => u₁ p.1 p.2) (closure (ball x₁ R) ×ˢ Icc 0 T) := by
    have : ContinuousOn (fun p : E n × ℝ => η * (P p.1 p.2 - c)) (closure (ball x₁ R) ×ˢ Icc 0 T) :=
      continuousOn_const.mul ((hPcont.mono fun p hp => ⟨trivial, hp.2.1⟩).sub continuousOn_const)
    exact this
  have h₂_cont : ContinuousOn (fun p : E n × ℝ => u₂ p.1 p.2) (closure (ball x₁ R) ×ˢ Icc 0 T) := by
    rw [hclos]
    have hmap : MapsTo (fun p : E n × ℝ => (p.1, t₁ + p.2)) (closedBall x₁ R ×ˢ Icc 0 T)
        (closedBall x₁ R ×ˢ Icc t₁ (t₁ + T)) := fun p hp =>
      ⟨hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have := hcont.comp (Continuous.continuousOn (by fun_prop)) hmap
    exact this
  have h₁_space : ∀ y ∈ ball x₁ R, ∀ s ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun z => u₁ z s) y := by
    intro y _ s hs
    have : (fun z => u₁ z s) = fun z => η * (heatConvolutionHKND 1 φ z s - c) := by
      funext z; simp only [hu₁, hP, heatExtND_of_pos hs.1]
    rw [this]
    exact contDiffAt_const.mul
      ((contDiffAt_x_heatConvolutionHKND_of_bounded one_pos hs.1 hφm hφB y).sub contDiffAt_const)
  have h₂_space : ∀ y ∈ ball x₁ R, ∀ s ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun z => u₂ z s) y :=
    fun y hy s hs => hspace y hy (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set d₁ : E n → ℝ → ℝ := fun y s => η * (1 * laplacian (fun z => heatConvolutionHKND 1 φ z s) y)
    with hd₁
  have h₁_time : ∀ y ∈ ball x₁ R, ∀ s ∈ Ioc 0 T, HasDerivAt (u₁ y) (d₁ y s) s := by
    intro y _ s hs
    have h0 := hasDerivAt_t_heatConvolutionHKND_eq_laplacian one_pos hs.1 hφm hφB y
    have h1 : HasDerivAt (fun τ => P y τ) (1 * laplacian (fun z => heatConvolutionHKND 1 φ z s) y)
        s :=
      h0.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hs.1) fun τ hτ =>
        heatExtND_of_pos hτ y)
    have h2 : HasDerivAt (fun τ => η * (P y τ - c))
        (η * (1 * laplacian (fun z => heatConvolutionHKND 1 φ z s) y)) s :=
      (h1.sub_const c).const_mul η
    exact h2
  have h₁_sub : ∀ y ∈ ball x₁ R, ∀ s ∈ Ioc 0 T, d₁ y s ≤ spatialLaplacian u₁ y s := by
    intro y _ s hs
    have hl1 : spatialLaplacian (fun z σ => (fun _ : ℝ => η) σ * (fun z σ => P z σ - c) z σ) y s
        = η * spatialLaplacian (fun z σ => P z σ - c) y s :=
      spatialLaplacian_const_mul_slice (fun _ => η) (fun z σ => P z σ - c) y s
    have hl2 : spatialLaplacian (fun z σ => P z σ - c) y s
        = laplacian (fun z => heatConvolutionHKND 1 φ z s) y := by
      rw [spatialLaplacian_eq_heat_laplacian]
      have hP2 : ContDiffAt ℝ 2 (fun z => P z s) y := by
        rw [hPs s hs.1]
        exact contDiffAt_x_heatConvolutionHKND_of_bounded one_pos hs.1 hφm hφB y
      have := laplacian_sub_of_contDiffAt hP2 (contDiffAt_const (c := c))
      rw [this, laplacian_const, sub_zero, hPs s hs.1]
    have hl : spatialLaplacian u₁ y s = η * laplacian (fun z => heatConvolutionHKND 1 φ z s) y := by
      rw [← hl2, ← hl1]
    rw [hl, hd₁]
    simp only [one_mul, le_refl]
  have h₂_time : ∀ y ∈ ball x₁ R, ∀ s ∈ Ioc 0 T,
      HasDerivAt (u₂ y) ((fun y s => d y (t₁ + s)) y s) s := by
    intro y hy s hs
    exact (htime y hy (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp_const_add t₁ s
  have h₂_super : ∀ y ∈ ball x₁ R, ∀ s ∈ Ioc 0 T,
      spatialLaplacian u₂ y s ≤ (fun y s => d y (t₁ + s)) y s := by
    intro y hy s hs
    have : spatialLaplacian u₂ y s = laplacian (fun z => v z (t₁ + s)) y :=
      spatialLaplacian_eq_heat_laplacian u₂ y s
    rw [this]
    exact hsuper y hy (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hinit' : ∀ y ∈ closure (ball x₁ R), u₁ y 0 ≤ u₂ y 0 := by
    intro y hy
    rw [hclos] at hy
    have hv0 : 0 ≤ v y t₁ := hnonneg y hy t₁ ⟨le_rfl, by linarith⟩
    show η * (P y 0 - c) ≤ v y (t₁ + 0)
    rw [add_zero, hP, heatExtND_zero]
    by_cases hyr : y ∈ ball x₁ r
    · have h1 := hinit y hyr
      have h2 : φ y ≤ 1 := φ.le_one
      nlinarith
    · have h0 : φ y = 0 := by
        apply φ.zero_of_le_dist
        rw [bump_rOut]
        exact not_lt.mp (fun h => hyr (mem_ball.mpr h))
      rw [h0]
      nlinarith
  have hlat : ∀ y ∈ frontier (ball x₁ R), ∀ s ∈ Icc 0 T, u₁ y s ≤ u₂ y s := by
    intro y hy s hs
    rw [hfr] at hy
    have hmem : (y, s) ∈ K := mem_prod.mpr ⟨hy, hs⟩
    have h1 : P y s ≤ c := hmax hmem
    have h2 : 0 ≤ v y (t₁ + s) :=
      hnonneg y (sphere_subset_closedBall hy) (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    show η * (P y s - c) ≤ v y (t₁ + s)
    nlinarith
  have hcomp := comparison_le_of_subsolution_supersolution isOpen_ball isBounded_ball
    (nonempty_ball.mpr hR) hT h₁_cont h₂_cont h₁_space h₂_space h₁_time h₁_sub h₂_time h₂_super
    hinit' hlat
  have hxR : x ∈ closure (ball x₁ R) := by
    rw [hclos]
    exact closedBall_subset_closedBall (by linarith) hx
  have hfin := hcomp x hxR T ⟨hT.le, le_rfl⟩
  -- `P x T > c`
  have hxn : ‖x - x₁‖ + r ≤ R - r := by
    have : dist x x₁ ≤ R - 2 * r := mem_closedBall.mp hx
    rw [dist_eq_norm] at this
    linarith
  have hPlt : c < P x T :=
    heatExtND_bump_lt x₁ hr hT hs'I.1 hs'I.2 hTR hxn (by rw [hx'R]; linarith)
  have : 0 < η * (P x T - c) := mul_pos hη (sub_pos.mpr hPlt)
  show 0 < v x (t₁ + T)
  exact lt_of_lt_of_le this hfin

end Parabolic.HeatPositivity
