import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import PDE.Basics.Wave.WaveEnergyConservation1D

/-!
# Burgers' equation `u_t + u u_x = 0` by characteristics, up to the breaking time

For `C¹` data `g` with `g' ≥ −M` (`M > 0`) and `|g| ≤ B`, the characteristic map
`F_t(ζ) = ζ + t g(ζ)` is a strictly increasing bijection of `ℝ` for `0 ≤ t < 1/M`. Its inverse
`ζ(x,t)` (the characteristic label) defines the classical solution `u(x,t) = g(ζ(x,t))`, which
satisfies the implicit relation `u = g(x − tu)`, the initial condition `u(·,0) = g`, is `C^n`
when `g` is, solves Burgers' equation, and has `u_x = g'(ζ)/(1 + t g'(ζ))`. At a stationary
characteristic `ζ₀` (`g(ζ₀) = 0`) with `g'(ζ₀) = −M`, `u_x(ζ₀, t) = −M/(1 − tM) → −∞` as
`t ↑ 1/M`: the gradient blows up exactly at the breaking time `T = 1/M`. If `F_{1/M}` is still
injective, then at every other point the labels converge and `u_x` stays bounded.
-/

open Wave Filter Topology Set
open scoped ContDiff

namespace Burgers

/-- Data for the breaking-time analysis: `g ∈ C¹`, `g' ≥ −M > −∞`, `|g| ≤ B`. -/
structure BreakingData (g : ℝ → ℝ) (M B : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 g
  M_pos : 0 < M
  deriv_ge : ∀ ζ, -M ≤ deriv g ζ
  bounded : ∀ ζ, |g ζ| ≤ B

/-- The characteristic map `F_t(ζ) = ζ + t g(ζ)` (position at time `t` of the characteristic
issued from `ζ`). -/
def charMap (g : ℝ → ℝ) (t ζ : ℝ) : ℝ := ζ + t * g ζ

theorem charMap_zero (g : ℝ → ℝ) (ζ : ℝ) : charMap g 0 ζ = ζ := by simp [charMap]

theorem hasDerivAt_charMap {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t ζ : ℝ) :
    HasDerivAt (charMap g t) (1 + t * deriv g ζ) ζ := by
  have hd : HasDerivAt g (deriv g ζ) ζ :=
    ((hg.differentiable one_ne_zero) ζ).hasDerivAt
  have h1 : HasDerivAt id 1 ζ := hasDerivAt_id ζ
  have h2 : HasDerivAt (fun x ↦ t * g x) (t * deriv g ζ) ζ := hd.const_mul t
  exact (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall (fun x ↦ by simp [charMap]))

/-- For `0 ≤ t`, `tM < 1`: `F_t' ≥ 1 − tM > 0`, so `F_t` is strictly increasing. -/
theorem charMap_strictMono {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) : StrictMono (charMap g t) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_charMap h.contDiff t x).deriv]
  have hge : -M ≤ deriv g x := h.deriv_ge x
  nlinarith

/-- `|F_t(ζ) − ζ| ≤ tB`, hence `F_t` is onto. -/
theorem charMap_surjective {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) : Function.Surjective (charMap g t) := by
  have hcont : Continuous (charMap g t) := by
    apply Continuous.add continuous_id (Continuous.const_mul _ t)
    exact h.contDiff.continuous
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (h.bounded 0)
  -- charMap g t ζ ≥ ζ - t * B
  have hlo : ∀ ζ, ζ - t * B ≤ charMap g t ζ := by
    intro ζ
    simp only [charMap]
    have := h.bounded ζ
    have habs : -(t * B) ≤ t * g ζ := by
      nlinarith [abs_le.mp (h.bounded ζ)]
    linarith
  -- charMap g t ζ ≤ ζ + t * B
  have hhi : ∀ ζ, charMap g t ζ ≤ ζ + t * B := by
    intro ζ
    simp only [charMap]
    nlinarith [abs_le.mp (h.bounded ζ)]
  have htop : Tendsto (charMap g t) atTop atTop := by
    apply tendsto_atTop_mono hlo
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  have hbot : Tendsto (charMap g t) atBot atBot := by
    apply tendsto_atBot_mono (fun ζ ↦ (hhi ζ))
    exact tendsto_atBot_add_const_right _ _ tendsto_id
  exact hcont.surjective htop hbot

/-- The characteristic label `ζ(x,t)`: the inverse of `F_t`. -/
noncomputable def label (g : ℝ → ℝ) (t x : ℝ) : ℝ := Function.invFun (charMap g t) x

theorem charMap_label {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) (x : ℝ) : charMap g t (label g t x) = x := by
  exact Function.invFun_eq (charMap_surjective h ht htM x)

theorem label_charMap {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) (ζ : ℝ) : label g t (charMap g t ζ) = ζ := by
  exact Function.leftInverse_invFun (charMap_strictMono h ht htM).injective ζ

theorem label_eq_of_charMap_eq {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) {ζ x : ℝ} (hζ : charMap g t ζ = x) : label g t x = ζ := by
  rw [← hζ, label_charMap h ht htM]

theorem label_zero {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) (x : ℝ) : label g 0 x = x := by
  have : charMap g 0 x = x := charMap_zero g x
  exact label_eq_of_charMap_eq h le_rfl (by nlinarith [h.M_pos]) this

/-- **The solution** `u(x,t) = g(ζ(x,t))`. -/
noncomputable def sol (g : ℝ → ℝ) (x t : ℝ) : ℝ := g (label g t x)

theorem sol_zero {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) (x : ℝ) : sol g x 0 = g x := by
  simp [sol, label_zero h]

/-- **Implicit formula** `u = g(x − t u)`. -/
theorem sol_eq_implicit {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) (x : ℝ) : sol g x t = g (x - t * sol g x t) := by
  -- sol g x t = g (label g t x), and charMap g t (label g t x) = x
  -- so x = label + t * g(label), hence x - t * g(label) = label
  have hcm := charMap_label h ht htM x
  simp only [sol]
  congr 1
  simp only [charMap] at hcm
  linarith

/-- Uniqueness of the implicit formula: any `y` with `y = g(x − t y)` equals `u(x,t)`. -/
theorem eq_sol_of_implicit {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) {x y : ℝ} (hy : y = g (x - t * y)) : y = sol g x t := by
  -- Let ζ := x - t * y. Then charMap g t ζ = ζ + t * g ζ = (x - t*y) + t*y = x.
  set ζ := x - t * y with hζ_def
  have hcm : charMap g t ζ = x := by
    simp only [charMap]
    rw [← hy]
    linarith
  have hlbl : label g t x = ζ := label_eq_of_charMap_eq h ht htM hcm
  simp only [sol, hlbl]
  exact hy

private theorem deriv_charMap_pos {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ}
    (ht : 0 ≤ t) (htM : t * M < 1) (ζ : ℝ) : 0 < 1 + t * deriv g ζ := by
  have hge : -M ≤ deriv g ζ := h.deriv_ge ζ
  nlinarith

private theorem deriv_charMap_ne_zero {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ}
    (ht : 0 ≤ t) (htM : t * M < 1) (ζ : ℝ) : (1 + t * deriv g ζ) ≠ 0 :=
  ne_of_gt (deriv_charMap_pos h ht htM ζ)

private theorem continuous_label {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ}
    (ht : 0 ≤ t) (htM : t * M < 1) : Continuous (label g t) := by
  have hm := charMap_strictMono h ht htM
  have hs := charMap_surjective h ht htM
  have hmono : Monotone (label g t) := by
    intro a b hab; by_contra h'; push Not at h'
    have := hm h'; rw [charMap_label h ht htM, charMap_label h ht htM] at this; linarith
  have hsurj : Function.Surjective (label g t) := fun ζ ↦
    ⟨charMap g t ζ, label_charMap h ht htM ζ⟩
  exact hmono.continuous_of_surjective hsurj

-- charMap g t is surjective for all t (only needs |g| ≤ B)
private theorem charMap_surjective_all {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) (t : ℝ) :
    Function.Surjective (charMap g t) := by
  have hcont : Continuous (charMap g t) :=
    continuous_id.add (continuous_const.mul h.contDiff.continuous)
  have hlo : ∀ ζ, ζ - |t| * B ≤ charMap g t ζ := by
    intro ζ; simp only [charMap]
    have : |t * g ζ| ≤ |t| * B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bounded ζ) (abs_nonneg t)
    linarith [neg_abs_le (t * g ζ)]
  have hhi : ∀ ζ, charMap g t ζ ≤ ζ + |t| * B := by
    intro ζ; simp only [charMap]
    have : |t * g ζ| ≤ |t| * B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bounded ζ) (abs_nonneg t)
    linarith [le_abs_self (t * g ζ)]
  exact hcont.surjective
    (tendsto_atTop_mono hlo (tendsto_atTop_add_const_right _ _ tendsto_id))
    (tendsto_atBot_mono hhi (tendsto_atBot_add_const_right _ _ tendsto_id))

-- charMap_label for all t
private theorem charMap_label_all {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) (t x : ℝ) :
    charMap g t (label g t x) = x :=
  Function.invFun_eq (charMap_surjective_all h t x)

-- sol satisfies the implicit equation for all t
private theorem sol_implicit_all {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) (x t : ℝ) :
    sol g x t = g (x - t * sol g x t) := by
  simp only [sol]; congr 1; have := charMap_label_all h t x; simp only [charMap] at this; linarith

-- If L : ℝ →L[ℝ] ℝ with L 1 ≠ 0, then L is invertible
private theorem clm_invertible_of_ne_zero (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) : L.IsInvertible := by
  have hL1 : ∀ x, L x = L 1 * x := fun x ↦ by
    calc L x = x • L 1 := by rw [← L.map_smul]; ring_nf
    _ = L 1 * x := by rw [smul_eq_mul, mul_comm]
  have : L = L 1 • ContinuousLinearMap.id ℝ ℝ := by ext : 1; exact hL1 _
  rw [this]
  exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap (L 1 • .id ℝ ℝ) ((L 1)⁻¹ • .id ℝ ℝ)
    (ContinuousLinearMap.ext fun x ↦ by
      show L 1 * ((L 1)⁻¹ * x) = x; rw [← mul_assoc, mul_inv_cancel₀ hL, one_mul])
    (ContinuousLinearMap.ext fun x ↦ by
      show (L 1)⁻¹ * (L 1 * x) = x; rw [← mul_assoc, inv_mul_cancel₀ hL, one_mul]),
    rfl⟩

/-- `u` is `C^n` on `ℝ × [0, 1/M)` when `g ∈ C^n`. Proved directly via the IFT on the implicit
equation `y = g(x − t y)`, then the label regularity follows. -/
theorem contDiffAt_sol {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {n : ℕ} (hn : 1 ≤ n)
    (hg : ContDiff ℝ n g) {t : ℝ} (ht : 0 ≤ t) (htM : t * M < 1) (x : ℝ) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ sol g p.1 p.2) (x, t) := by
  -- IFT on F((x,t), y) = y − g(x − t y). Set y₀ = sol g x t, ζ₀ = label g t x.
  set y₀ := sol g x t
  set ζ₀ := label g t x
  set F : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.2 - g (p.1.1 - p.1.2 * p.2) with hF_def
  set u : (ℝ × ℝ) × ℝ := ((x, t), y₀) with hu_def
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (show (n : ℕ) ≠ 0 from by omega)
  -- F is C^n at u
  have hF_smooth : ContDiffAt ℝ n F u :=
    contDiffAt_snd.sub (hg.contDiffAt.comp _ (contDiffAt_fst.fst.sub (contDiffAt_fst.snd.mul contDiffAt_snd)))
  -- F(u) = 0
  have hF_zero : F u = 0 := by
    simp only [F, u, y₀]; exact sub_eq_zero.mpr (sol_implicit_all h x t)
  -- ∂F/∂y at u: use chain rule to compute (fderiv ∘ inr) 1
  have hζ₀_pos : (0 : ℝ) < 1 + t * deriv g ζ₀ := deriv_charMap_pos h ht htM ζ₀
  have hζ₀_eq : ζ₀ = x - t * y₀ := by
    simp only [ζ₀, y₀, sol]; have := charMap_label h ht htM x; simp [charMap] at this; linarith
  -- Compute HasDerivAt for y ↦ F((x,t), y)
  have hinner : HasDerivAt (fun y ↦ x - t * y) (-t) y₀ := by
    have h1 : HasDerivAt (fun _ : ℝ ↦ x) 0 y₀ := hasDerivAt_const y₀ x
    have h2 : HasDerivAt (fun y ↦ t * y) t y₀ := hasDerivAt_const_mul t
    exact (HasDerivAt.sub h1 h2).congr_deriv (by ring)
  have hgy : HasDerivAt (fun y ↦ g (x - t * y)) (deriv g ζ₀ * (-t)) y₀ := by
    have hgd : HasDerivAt g (deriv g ζ₀) (x - t * y₀) := by
      rw [← hζ₀_eq]; exact (hg.differentiable hn0 ζ₀).hasDerivAt
    exact hgd.comp y₀ hinner
  have hFy : HasDerivAt (fun y ↦ F ((x, t), y)) (1 + t * deriv g ζ₀) y₀ := by
    show HasDerivAt (fun y ↦ y - g (x - t * y)) _ y₀
    exact (HasDerivAt.sub (hasDerivAt_id y₀) hgy).congr_deriv (by ring)
  have hF_diff : DifferentiableAt ℝ F u := hF_smooth.differentiableAt hn0
  have hchain : HasFDerivAt (fun y ↦ F ((x, t), y))
      (fderiv ℝ F u ∘L .inr ℝ (ℝ × ℝ) ℝ) y₀ :=
    hF_diff.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right (x, t) y₀)
  have hcomp_eq : fderiv ℝ F u ∘L .inr ℝ (ℝ × ℝ) ℝ =
      ContinuousLinearMap.smulRight 1 (1 + t * deriv g ζ₀) :=
    hchain.unique hFy.hasFDerivAt
  have hinv : (fderiv ℝ F u ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [hcomp_eq]; apply clm_invertible_of_ne_zero; simp [ContinuousLinearMap.smulRight_apply]
    exact ne_of_gt hζ₀_pos
  -- Apply the implicit function theorem: get ψ smooth at (x, t)
  have hcd := hF_smooth.contDiffAt_implicitFunction hn0 hinv
  -- Show sol agrees with ψ near (x, t)
  have hev := hF_smooth.eventually_apply_eq_iff_implicitFunction hn0 hinv
  -- sol satisfies the implicit equation: F((x',t'), sol g x' t') = 0
  -- Joint continuity of sol at (x, t)
  have hsol_cont : ContinuousAt (fun p : ℝ × ℝ ↦ sol g p.1 p.2) (x, t) := by
    suffices h_lab : ContinuousAt (fun p : ℝ × ℝ ↦ label g p.2 p.1) (x, t) by
      exact (h.contDiff.continuous.continuousAt).comp h_lab
    rw [Metric.continuousAt_iff]; intro ε hε
    have hB : 0 ≤ B := le_trans (abs_nonneg _) (h.bounded 0)
    set c := 1 - t * M
    have hc : 0 < c := by linarith
    by_cases ht0 : t = 0
    · -- Case t = 0: ζ₀ = x, |label g t' x' - x| ≤ |x'-x| + |t'|B < δ(1+B) = ε
      subst ht0
      have hζ₀x : label g 0 x = x := label_zero h x
      have h1B : (0 : ℝ) < 1 + B := by linarith
      set δ := ε / (1 + B)
      refine ⟨δ, by positivity, fun ⟨x', t'⟩ hd ↦ ?_⟩
      simp only [Prod.dist_eq] at hd; rw [max_lt_iff] at hd
      obtain ⟨hx', ht'⟩ := hd
      rw [show dist (label g t' x') (label g 0 x) = |label g t' x' - x| by
        rw [Real.dist_eq, hζ₀x]]
      have hξ'_eq : label g t' x' = x' - t' * g (label g t' x') := by
        have := charMap_label_all h t' x'; simp only [charMap] at this; linarith
      rw [Real.dist_eq] at hx' ht'; simp only [sub_zero] at ht'
      -- label g t' x' - x = (x' - x) - t' g(ξ')
      have h_eq : label g t' x' - x = (x' - x) - t' * g (label g t' x') := by linarith [hξ'_eq]
      calc |label g t' x' - x|
          ≤ |x' - x| + |t'| * B := by
            rw [show label g t' x' - x = (x' - x) + (-(t' * g (label g t' x'))) from by linarith [hξ'_eq]]
            have := abs_add_le (x' - x) (-(t' * g (label g t' x')))
            rw [abs_neg, abs_mul] at this
            nlinarith [h.bounded (label g t' x'), abs_nonneg t']
        _ < δ + δ * B := by nlinarith [abs_nonneg (x' - x)]
        _ = ε := by
            have : δ * (1 + B) = ε := by
              show ε / (1 + B) * (1 + B) = ε
              exact div_mul_cancel₀ ε (ne_of_gt h1B)
            linarith
    · -- Case t > 0: restrict to t' > 0 using δ ≤ t/2
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      set δ := min (min (t / 2) (c / (2 * (M + 1)))) (ε * c / (4 * (1 + B)))
      have hδ_pos : 0 < δ := by
        apply lt_min
        · exact lt_min (by linarith) (div_pos hc (by linarith [h.M_pos]))
        · exact div_pos (mul_pos hε hc) (by nlinarith)
      refine ⟨δ, hδ_pos, fun ⟨x', t'⟩ hd ↦ ?_⟩
      simp only [Prod.dist_eq] at hd; rw [max_lt_iff] at hd
      obtain ⟨hx', ht'⟩ := hd; rw [Real.dist_eq] at hx' ht' ⊢
      have ht'_bd : |t' - t| < t / 2 := lt_of_lt_of_le ht' ((min_le_left _ _).trans (min_le_left _ _))
      have ht'_pos : 0 ≤ t' := by linarith [(abs_lt.mp ht'_bd).1]
      have ht'_near : |t' - t| < c / (2 * (M + 1)) :=
        lt_of_lt_of_le ht' ((min_le_left _ _).trans (min_le_right _ _))
      -- Clear denominator for t' bounds
      have hd2M : (0 : ℝ) < 2 * (M + 1) := by linarith [h.M_pos]
      have hraw : (t' - t) * (2 * (M + 1)) < c := by
        have := (abs_lt.mp ht'_near).2; rwa [lt_div_iff₀ hd2M] at this
      have hraw_neg : -c < (t' - t) * (2 * (M + 1)) := by
        have h1 := (abs_lt.mp ht'_near).1
        have h_simp : -(c / (2 * (M + 1))) * (2 * (M + 1)) = -c := by
          rw [neg_mul, div_mul_cancel₀ c (ne_of_gt hd2M)]
        linarith [mul_lt_mul_of_pos_right h1 hd2M]
      have ht'M : t' * M < 1 := by
        by_cases hle : t ≤ t'
        · have : (t' - t) * M ≤ (t' - t) * (2 * (M + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith [h.M_pos]) (by linarith)
          linarith
        · push Not at hle; nlinarith [h.M_pos]
      have hc' : c / 2 ≤ 1 - t' * M := by
        by_cases hle : t ≤ t'
        · -- (t'-t)*(M+1) < c/2 (from hraw), (t'-t)*M ≤ (t'-t)*(M+1), so (t'-t)*M < c/2
          have h1 : (t' - t) * (M + 1) < c / 2 := by linarith
          have h2 : (t' - t) * M ≤ (t' - t) * (M + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
        · push Not at hle; nlinarith [h.M_pos]
      -- charMap g t' ζ₀ = x + (t' - t) g(ζ₀)
      have hcm_ζ₀ : charMap g t' ζ₀ = x + (t' - t) * g ζ₀ := by
        have : charMap g t ζ₀ = x := charMap_label h ht htM x
        simp only [charMap] at this ⊢; linarith
      -- derivative lower bound for charMap g t'
      have hlo : ∀ ζ, (1 - t' * M : ℝ) ≤ deriv (charMap g t') ζ := by
        intro ζ; rw [(hasDerivAt_charMap h.contDiff t' ζ).deriv]
        nlinarith [h.deriv_ge ζ, ht'_pos]
      have hd_cM : Differentiable ℝ (charMap g t') :=
        differentiable_id.add ((h.contDiff.differentiable one_ne_zero).const_mul t')
      -- MVT key bound: (1 - t'M)|label g t' x' - ζ₀| ≤ |x' - x| + |t' - t| B
      have hc'_pos : (0 : ℝ) < 1 - t' * M := by linarith
      have key : (1 - t' * M) * |label g t' x' - ζ₀| ≤ |x' - x| + |t' - t| * B := by
        have habs : (1 - t' * M) * |label g t' x' - ζ₀| ≤ |x' - charMap g t' ζ₀| := by
          by_cases hle : ζ₀ ≤ label g t' x'
          · have hmvt := mul_sub_le_image_sub_of_le_deriv hd_cM hlo hle
            rw [charMap_label_all h] at hmvt
            rw [abs_of_nonneg (sub_nonneg.mpr hle),
                abs_of_nonneg (by nlinarith [mul_nonneg hc'_pos.le (sub_nonneg.mpr hle)])]
            exact hmvt
          · push Not at hle
            have hmvt := mul_sub_le_image_sub_of_le_deriv hd_cM hlo (le_of_lt hle)
            rw [charMap_label_all h] at hmvt
            rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hle)),
                abs_of_nonpos (by nlinarith [mul_nonneg hc'_pos.le (sub_nonneg.mpr (le_of_lt hle))])]
            linarith
        calc (1 - t' * M) * |label g t' x' - ζ₀|
            ≤ |x' - charMap g t' ζ₀| := habs
          _ = |(x' - x) + (-((t' - t) * g ζ₀))| := by rw [hcm_ζ₀]; congr 1; ring
          _ ≤ |x' - x| + |((t' - t) * g ζ₀)| := by
              linarith [abs_add_le (x' - x) (-((t' - t) * g ζ₀)), abs_neg ((t' - t) * g ζ₀)]
          _ = |x' - x| + |t' - t| * |g ζ₀| := by rw [abs_mul]
          _ ≤ |x' - x| + |t' - t| * B := by
              nlinarith [h.bounded ζ₀, abs_nonneg (t' - t)]
      -- From key: |label g t' x' - ζ₀| ≤ 2(|x'-x| + |t'-t|B) / c < ε
      calc |label g t' x' - ζ₀|
          ≤ (|x' - x| + |t' - t| * B) / (c / 2) := by
              rw [le_div_iff₀ (by positivity : (0 : ℝ) < c / 2)]
              calc |label g t' x' - ζ₀| * (c / 2)
                  ≤ |label g t' x' - ζ₀| * (1 - t' * M) :=
                    mul_le_mul_of_nonneg_left hc' (abs_nonneg _)
                _ = (1 - t' * M) * |label g t' x' - ζ₀| := by ring
                _ ≤ |x' - x| + |t' - t| * B := key
        _ < (δ + δ * B) / (c / 2) := by
              apply div_lt_div_of_pos_right _ (by positivity : (0 : ℝ) < c / 2)
              have := abs_nonneg (x' - x); have := abs_nonneg (t' - t); nlinarith
        _ = δ * (1 + B) * 2 / c := by ring
        _ ≤ (ε * c / (4 * (1 + B))) * (1 + B) * 2 / c := by
              apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ c)
              apply mul_le_mul_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ 2)
              exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : (0 : ℝ) ≤ 1 + B)
        _ = ε / 2 := by field_simp; ring
        _ < ε := by linarith
  -- Now: sol satisfies F = 0 everywhere, and sol is continuous at (x,t),
  -- so ((x',t'), sol g x' t') → u, and by IFT uniqueness, sol = ψ near (x,t)
  have hsol_F : ∀ x' t', F ((x', t'), sol g x' t') = 0 := by
    intro x' t'
    show sol g x' t' - g (x' - t' * sol g x' t') = 0
    exact sub_eq_zero.mpr (sol_implicit_all h x' t')
  have htend : Tendsto (fun p : ℝ × ℝ ↦ ((p.1, p.2), sol g p.1 p.2))
      (𝓝 (x, t)) (𝓝 u) := by
    simp only [u, y₀]; exact ContinuousAt.prodMk continuousAt_id hsol_cont
  have heq : (fun p : ℝ × ℝ ↦ sol g p.1 p.2) =ᶠ[𝓝 (x, t)]
      hF_smooth.implicitFunction hn0 hinv := by
    have hfilt := htend.eventually hev
    refine hfilt.mono fun ⟨x', t'⟩ hiff ↦ ?_
    rw [hF_zero] at hiff
    exact (hiff.mp (hsol_F x' t')).symm
  have hcd' : ContDiffAt ℝ n (hF_smooth.implicitFunction hn0 hinv) (x, t) := hcd
  exact hcd'.congr_of_eventuallyEq heq

/-- **Joint regularity of the label** (inverse function theorem for `(ζ,t) ↦ (F_t(ζ), t)`): if
`g ∈ C^n` (`n ≥ 1`) then `(x,t) ↦ ζ(x,t)` is `C^n` at every `(x,t)` with `0 ≤ t`, `tM < 1`. -/
theorem contDiffAt_label {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {n : ℕ} (hn : 1 ≤ n)
    (hg : ContDiff ℝ n g) {t : ℝ} (ht : 0 ≤ t) (htM : t * M < 1) (x : ℝ) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ label g p.2 p.1) (x, t) := by
  -- label g t' x' = x' - t' * sol g x' t', so it's C^n from contDiffAt_sol
  have hsol := contDiffAt_sol h hn hg ht htM x
  have : (fun p : ℝ × ℝ ↦ label g p.2 p.1) =ᶠ[𝓝 (x, t)]
      (fun p : ℝ × ℝ ↦ p.1 - p.2 * sol g p.1 p.2) := by
    -- label g t' x' = x' - t' * sol g x' t' when charMap g t' is surjective
    exact Eventually.of_forall (fun ⟨x', t'⟩ ↦ by
      simp only [sol]; have := charMap_label_all h t' x'; simp [charMap] at this; linarith)
  exact (contDiffAt_fst.sub (contDiffAt_snd.mul hsol)).congr_of_eventuallyEq this

/-- `ζ_x = 1/(1 + t g'(ζ))`. -/
theorem hasDerivAt_label_x {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) (x : ℝ) :
    HasDerivAt (fun x ↦ label g t x) (1 / (1 + t * deriv g (label g t x))) x := by
  have hζ := label g t x
  have hcont : ContinuousAt (label g t) x := (continuous_label h ht htM).continuousAt
  have hf : HasDerivAt (charMap g t) (1 + t * deriv g (label g t x)) (label g t x) :=
    hasDerivAt_charMap h.contDiff t (label g t x)
  have hne : (1 + t * deriv g (label g t x)) ≠ 0 := deriv_charMap_ne_zero h ht htM _
  have hfg : ∀ᶠ y in 𝓝 x, charMap g t (label g t y) = y :=
    Eventually.of_forall (fun y ↦ charMap_label h ht htM y)
  have hd := hf.of_local_left_inverse hcont hne hfg
  rwa [one_div]

/-- `ζ_t = −g(ζ)/(1 + t g'(ζ))`. -/
theorem hasDerivAt_label_t {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) (x : ℝ) :
    HasDerivAt (fun t ↦ label g t x) (-g (label g t x) / (1 + t * deriv g (label g t x))) t := by
  set ζ₀ := label g t x
  set d := 1 + t * deriv g ζ₀
  have hd_pos : 0 < d := deriv_charMap_pos h ht htM ζ₀
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  -- label g · x is differentiable at t (from contDiffAt_label)
  have h_label_diff : DifferentiableAt ℝ (fun t' ↦ label g t' x) t := by
    have hcd := contDiffAt_label h (by omega : 1 ≤ 1) h.contDiff ht htM x
    exact (hcd.differentiableAt (by norm_cast)).comp t
      ((differentiableAt_const x).prodMk differentiableAt_id)
  set a := deriv (fun t' ↦ label g t' x) t
  have ha : HasDerivAt (fun t' ↦ label g t' x) a t := h_label_diff.hasDerivAt
  have hg' : HasDerivAt g (deriv g ζ₀) ζ₀ :=
    ((h.contDiff.differentiable one_ne_zero) ζ₀).hasDerivAt
  have hchain : HasDerivAt (fun t' ↦ g (label g t' x)) (deriv g ζ₀ * a) t := hg'.comp t ha
  -- d/dt [t * g(label g t x)] = g(ζ₀) + t * g'(ζ₀) * a  (product rule)
  have hprod : HasDerivAt (fun t' ↦ t' * g (label g t' x)) (g ζ₀ + t * (deriv g ζ₀ * a)) t := by
    have h1 := (hasDerivAt_id t).mul hchain
    simp only [id, one_mul] at h1; exact h1
  -- d/dt [label + t * g(label)] = a + g(ζ₀) + t * g'(ζ₀) * a
  have hsum : HasDerivAt (fun t' ↦ label g t' x + t' * g (label g t' x))
      (a + (g ζ₀ + t * (deriv g ζ₀ * a))) t := ha.add hprod
  -- But label g t' x + t' * g(label g t' x) = charMap g t' (label g t' x) = x for all t'
  have heq_const : (fun t' ↦ label g t' x + t' * g (label g t' x)) = fun _ ↦ x :=
    funext (fun t' ↦ by have := charMap_label_all h t' x; simp only [charMap] at this; linarith)
  have hconst : HasDerivAt (fun t' ↦ label g t' x + t' * g (label g t' x)) 0 t := by
    rw [heq_const]; exact hasDerivAt_const t x
  -- So a + g(ζ₀) + t * g'(ζ₀) * a = 0, hence a = -g(ζ₀) / d
  have h_eq : a + (g ζ₀ + t * (deriv g ζ₀ * a)) = 0 := hsum.unique hconst
  have h_solve : a = -g ζ₀ / d := by
    have : a * d = -g ζ₀ := by nlinarith
    rwa [eq_div_iff hd_ne]
  rwa [h_solve] at ha

/-- **`u_x = g'(ζ)/(1 + t g'(ζ))`.** -/
theorem dx_sol {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) (x : ℝ) :
    dx (sol g) x t = deriv g (label g t x) / (1 + t * deriv g (label g t x)) := by
  -- dx (sol g) x t = deriv (fun ξ ↦ g (label g t ξ)) x
  -- = g'(label g t x) * (label_x) = g'(ζ) * (1/(1 + t g'(ζ)))
  simp only [dx, sol]
  have hζ := hasDerivAt_label_x h ht htM x
  have hg' : HasDerivAt g (deriv g (label g t x)) (label g t x) :=
    ((h.contDiff.differentiable one_ne_zero) (label g t x)).hasDerivAt
  have hcomp : HasDerivAt (fun ξ ↦ g (label g t ξ))
      (deriv g (label g t x) * (1 / (1 + t * deriv g (label g t x)))) x :=
    hg'.comp x hζ
  rw [hcomp.deriv]
  ring

/-- **`u_t = −g(ζ)g'(ζ)/(1 + t g'(ζ))`.** -/
theorem dt_sol {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) (x : ℝ) :
    dt (sol g) x t = -(g (label g t x) * deriv g (label g t x)) / (1 + t * deriv g (label g t x)) := by
  simp only [dt, sol]
  have hζ := hasDerivAt_label_t h ht htM x
  have hg' : HasDerivAt g (deriv g (label g t x)) (label g t x) :=
    ((h.contDiff.differentiable one_ne_zero) (label g t x)).hasDerivAt
  have hcomp : HasDerivAt (fun τ ↦ g (label g τ x))
      (deriv g (label g t x) * (-g (label g t x) / (1 + t * deriv g (label g t x)))) t :=
    hg'.comp t hζ
  rw [hcomp.deriv]
  ring

/-- **Burgers' equation** `u_t + u u_x = 0` on `ℝ × [0, 1/M)`. -/
theorem sol_burgers {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) (x : ℝ) : dt (sol g) x t + sol g x t * dx (sol g) x t = 0 := by
  rw [dt_sol h ht htM x, dx_sol h ht htM x, sol]
  have hd : (1 + t * deriv g (label g t x)) ≠ 0 := deriv_charMap_ne_zero h ht htM _
  field_simp
  ring

/-- A zero `ζ₀` of `g` is a stationary characteristic: `ζ(ζ₀, t) = ζ₀`. -/
theorem label_of_zero {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) {ζ₀ : ℝ} (h0 : g ζ₀ = 0) : label g t ζ₀ = ζ₀ := by
  apply label_eq_of_charMap_eq h ht htM
  simp [charMap, h0]

/-- **Gradient blow-up**: at a zero `ζ₀` of `g` with `g'(ζ₀) = −M`,
`u_x(ζ₀, t) = −M/(1 − tM)`. -/
theorem dx_sol_stationary {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {t : ℝ} (ht : 0 ≤ t)
    (htM : t * M < 1) {ζ₀ : ℝ} (h0 : g ζ₀ = 0) (hM : deriv g ζ₀ = -M) :
    dx (sol g) ζ₀ t = -M / (1 - t * M) := by
  rw [dx_sol h ht htM, label_of_zero h ht htM h0, hM]
  ring

/-- `u_x(ζ₀, t) → −∞` as `t ↑ 1/M`. -/
theorem tendsto_dx_sol_stationary {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B) {ζ₀ : ℝ}
    (h0 : g ζ₀ = 0) (hM : deriv g ζ₀ = -M) :
    Tendsto (fun t ↦ dx (sol g) ζ₀ t) (𝓝[<] (1 / M)) atBot := by
  have hM_pos := h.M_pos
  have h1M_pos : (0 : ℝ) < 1 / M := div_pos one_pos hM_pos
  -- Eventually in 𝓝[<] (1/M), we can apply dx_sol_stationary
  have hev : ∀ᶠ t in 𝓝[<] (1 / M), dx (sol g) ζ₀ t = -M / (1 - t * M) := by
    filter_upwards [Ioo_mem_nhdsLT h1M_pos] with t ⟨ht_pos, htM⟩
    have htM' : t * M < 1 := by rwa [lt_div_iff₀ hM_pos] at htM
    exact dx_sol_stationary h ht_pos.le htM' h0 hM
  rw [Filter.tendsto_congr' hev]
  -- Show -M / (1 - t*M) → -∞ as t → (1/M)⁻
  -- Write as -M * (1 - t*M)⁻¹
  show Tendsto (fun t ↦ -M / (1 - t * M)) (𝓝[<] (1 / M)) atBot
  simp_rw [div_eq_mul_inv]
  rw [show (fun t ↦ -M * (1 - t * M)⁻¹) = (fun x ↦ -M * x) ∘ (fun t ↦ (1 - t * M)⁻¹)
    from rfl]
  apply (tendsto_const_mul_atBot_of_neg (by linarith : -M < 0)).mpr
  -- Show (1 - t*M)⁻¹ → +∞
  apply Filter.Tendsto.inv_tendsto_nhdsGT_zero
  -- Show (1 - t*M) → 0⁺ as t → (1/M)⁻
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hcont : Tendsto (fun t ↦ 1 - t * M) (𝓝 (1 / M)) (𝓝 (1 - 1 / M * M)) :=
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt
    have h_eq : 1 - 1 / M * M = 0 := by rw [div_mul_cancel₀ 1 (ne_of_gt hM_pos)]; ring
    rw [h_eq] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1 / M)
    rw [Set.mem_Ioi]
    have ht' : t * M < 1 := (lt_div_iff₀ hM_pos).1 ht
    exact sub_pos.2 ht'

/-- **Labels converge at the breaking time** when `F_{1/M}` is injective: if
`F_{1/M}(ζ*) = x` then `ζ(x,t) → ζ*` as `t ↑ 1/M` (labels are bounded, `|ζ − x| ≤ tB`, and every
limit point is a preimage of `x` under `F_{1/M}`). -/
theorem tendsto_label_breaking {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B)
    (hinj : Function.Injective (charMap g (1 / M))) {x ζs : ℝ} (hζ : charMap g (1 / M) ζs = x) :
    Tendsto (fun t ↦ label g t x) (𝓝[<] (1 / M)) (𝓝 ζs) := by
  have hM_pos := h.M_pos
  have h1M_pos : (0 : ℝ) < 1 / M := div_pos one_pos hM_pos
  -- Sequential characterization
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hns_nhds : Tendsto ns atTop (𝓝 (1 / M)) :=
    tendsto_nhds_of_tendsto_nhdsWithin hns
  -- Labels are bounded: |label g (ns n) x - x| ≤ |ns n| * B
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (g 0)) (h.bounded 0)
  set K := (1 / M + 1) * B with hK_def
  have hev_in : ∀ᶠ n in atTop, label g (ns n) x ∈ Icc (x - K) (x + K) := by
    filter_upwards [hns_nhds.eventually (Ioo_mem_nhds (by linarith : 1 / M - 1 < 1 / M)
      (by linarith : 1 / M < 1 / M + 1))] with n hn
    have heq := charMap_label_all h (ns n) x
    simp only [charMap] at heq
    have hbnd : |label g (ns n) x - x| ≤ |ns n| * B := by
      have : label g (ns n) x - x = -(ns n * g (label g (ns n) x)) := by linarith
      rw [this, abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left (h.bounded _) (abs_nonneg _)
    have hns_bnd : |ns n| < 1 / M + 1 := by
      rw [abs_lt]; exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
    rw [Set.mem_Icc]
    have := (abs_le.mp hbnd).1
    have := (abs_le.mp hbnd).2
    constructor <;> nlinarith
  -- Extract convergent subsequence
  obtain ⟨ζ, _, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_Icc.tendsto_subseq' hev_in.frequently
  -- At the limit: charMap g (1/M) ζ = x
  have hcharMap_lim : charMap g (1 / M) ζ = x := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ charMap g p.1 p.2) := by
      simp only [charMap]
      exact continuous_snd.add (continuous_fst.mul (h.contDiff.continuous.comp continuous_snd))
    have hprod : Tendsto (fun n ↦ (ns (φ n), label g (ns (φ n)) x)) atTop (𝓝 (1 / M, ζ)) := by
      rw [nhds_prod_eq]
      exact (hns_nhds.comp hφ_mono.tendsto_atTop).prodMk hφ_lim
    have hlim : Tendsto (fun n ↦ charMap g (ns (φ n)) (label g (ns (φ n)) x)) atTop
        (𝓝 (charMap g (1 / M) ζ)) :=
      hcont.continuousAt.tendsto.comp hprod
    have hconst : (fun n ↦ charMap g (ns (φ n)) (label g (ns (φ n)) x)) = fun _ ↦ x :=
      funext fun n ↦ charMap_label_all h _ x
    rw [hconst] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim |>.symm
  -- By injectivity: ζ = ζs
  have hζ_eq : ζ = ζs := hinj (hcharMap_lim.trans hζ.symm)
  exact ⟨φ, hζ_eq ▸ hφ_lim⟩

/-- **No blow-up elsewhere**: if `1 + g'(ζ*)/M ≠ 0` at the breaking-time label `ζ*` of `x`, then
`u_x(x,t)` converges (to a finite limit) as `t ↑ 1/M`. -/
theorem tendsto_dx_sol_breaking {g : ℝ → ℝ} {M B : ℝ} (h : BreakingData g M B)
    (hinj : Function.Injective (charMap g (1 / M))) {x ζs : ℝ} (hζ : charMap g (1 / M) ζs = x)
    (hne : 1 + (1 / M) * deriv g ζs ≠ 0) :
    Tendsto (fun t ↦ dx (sol g) x t) (𝓝[<] (1 / M))
      (𝓝 (deriv g ζs / (1 + (1 / M) * deriv g ζs))) := by
  have hM_pos := h.M_pos
  have h1M_pos : (0 : ℝ) < 1 / M := div_pos one_pos hM_pos
  -- Eventually dx (sol g) x t = deriv g (label g t x) / (1 + t * deriv g (label g t x))
  have hev : ∀ᶠ t in 𝓝[<] (1 / M),
      dx (sol g) x t = deriv g (label g t x) / (1 + t * deriv g (label g t x)) := by
    filter_upwards [Ioo_mem_nhdsLT h1M_pos] with t ⟨ht_pos, htM⟩
    exact dx_sol h ht_pos.le (by rwa [lt_div_iff₀ hM_pos] at htM) x
  rw [Filter.tendsto_congr' hev]
  -- label g t x → ζs as t → 1/M
  have hlabel : Tendsto (fun t ↦ label g t x) (𝓝[<] (1 / M)) (𝓝 ζs) :=
    tendsto_label_breaking h hinj hζ
  -- deriv g is continuous
  have hcont_deriv : Continuous (deriv g) := h.contDiff.continuous_deriv_one
  -- deriv g (label g t x) → deriv g ζs
  have hnum : Tendsto (fun t ↦ deriv g (label g t x)) (𝓝[<] (1 / M)) (𝓝 (deriv g ζs)) :=
    hcont_deriv.continuousAt.tendsto.comp hlabel
  -- t → 1/M
  have ht_lim : Tendsto (fun t : ℝ ↦ t) (𝓝[<] (1 / M)) (𝓝 (1 / M)) :=
    tendsto_nhds_of_tendsto_nhdsWithin (tendsto_id)
  -- 1 + t * deriv g (label g t x) → 1 + (1/M) * deriv g ζs
  have hden : Tendsto (fun t ↦ 1 + t * deriv g (label g t x))
      (𝓝[<] (1 / M)) (𝓝 (1 + (1 / M) * deriv g ζs)) :=
    tendsto_const_nhds.add (ht_lim.mul hnum)
  -- Quotient converges
  exact hnum.div hden hne

end Burgers
