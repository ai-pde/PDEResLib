import PDEResLib.EllipticRegularity.Nonlocal.Energy.Harnack
import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.LocalBound

/-!
# Expansion of positivity for parabolic fractional De Giorgi classes

Let `u ≤ 1` on `[0, δ] × B_1` be in the upper class, with small tails of `(u − 1)₊`. If `u(0) ≤ 0`
on a fraction `μ₀` of `B_1`, then `u ≤ 1 − θ` on `[δ/2, δ] × B_{1/2}`, for a short time `δ`. The
proof has three steps:

* the energy inequality keeps a part of the information on the measure for a short time;
* the good term of the energy inequality, integrated in time, bounds `∫ ∫ (u − 1 + η)₊` by `C η²`;
* the local bound on small cylinders turns this into a pointwise bound.
 The information `u ≤ 1 − θ` on `B_{1/2}` is again information on a fraction of `B_1`, so that a
finite number of short steps gives the bound on `[τ₀, S] × B_{1/2}` for arbitrary times `0 < τ₀ ≤
S`.

## References

* L. Caffarelli, C. H. Chan, A. Vasseur, *Regularity theory for parabolic nonlinear integral
  operators*, J. Amer. Math. Soc. 24 (2011).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s μ H : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The integral of `u₊²` over a cylinder, for `u ≤ m`, in terms of the integral of `u₊`. -/
theorem setLIntegral_posPart_sq_le {u : ℝ → E → ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    {B : Set E} {m J : ℝ} (hm : 0 ≤ m)
    (hu : ∀ t ∈ I, ∀ᵐ x ∂volume.restrict B, u t x ≤ m)
    (hJ : ∫⁻ t in I, ∫⁻ x in B, ENNReal.ofReal (max (u t x) 0) ≤ ENNReal.ofReal J) :
    ∫⁻ t in I, ∫⁻ x in B, ENNReal.ofReal (max (u t x) 0 ^ 2) ≤ ENNReal.ofReal (m * J) := by
  rw [ENNReal.ofReal_mul hm]
  refine le_trans ?_ (mul_le_mul' le_rfl hJ)
  simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hI fun τ hτ ↦ lintegral_mono_ae ((hu τ hτ).mono fun x hx ↦ ?_)
  rw [← ENNReal.ofReal_mul hm, sq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (max_le hx hm) (le_max_right _ _))

variable (d) in

/-- **The tail of a shifted truncation**: if `u ≤ 1` on `B_1` and `Tail((u − 1)₊; 0, 1) ≤ κ`, then
`Tail((u − 1 + κ)₊; x₀, ρ) ≤ D κ` for `|x₀| ≤ 1/2` and `ρ ≤ 1`. -/
theorem exists_tail_shift_le (hs : 0 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ (u : E → ℝ) (κ : ℝ), 0 < κ →
      (∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u y ≤ 1) →
      fractionalTail d s (fun y ↦ max (u y - 1) 0) 0 1 ≤ ENNReal.ofReal κ →
      ∀ x₀ : E, ‖x₀‖ ≤ 1 / 2 → ∀ ρ, 0 < ρ → ρ ≤ 1 →
        fractionalTail d s (fun y ↦ max (u y - (1 - κ)) 0) x₀ ρ ≤ ENNReal.ofReal (D * κ) := by
  obtain ⟨T, -, hT⟩ := exists_fractionalTail d hs
  have hC := T.C_pos
  refine ⟨2 ^ ((d : ℝ) + 2 * s) + T.C, by positivity, fun u κ hκ h1 htail x₀ hx₀ ρ hρ hρ1 ↦ ?_⟩
  have h2 : fractionalTail d s (fun y ↦ max (u y - 1) 0) x₀ ρ ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) + 2 * s) * κ) := by
    refine (fractionalTail_le_of_dist_le (x := 0) (R := 1) (σ := 1 / 2) hs.le one_pos hρ.le
      (by norm_num) (by rwa [dist_zero_right, mul_one]) ?_).trans ?_
    · filter_upwards [h1] with y hy
      exact max_eq_right (by linarith)
    · rw [ENNReal.ofReal_mul (p := 2 ^ ((d : ℝ) + 2 * s)) (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) htail
      rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.inv_rpow zero_le_two, ← Real.rpow_neg
        zero_le_two, neg_neg, div_one]
      exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hρ.le hρ1 (by positivity))
  exact (fractionalTail_le_ofReal_add hT hκ.le (by positivity) (.of_forall fun y ↦
    abs_max_zero_le_add (by linarith) hκ.le) x₀ hρ h2).trans_eq (by ring_nf)

/-- The energy of `(u − 1 + κ)₊` for functions `u ≤ 1` on `B_1`. -/
theorem setLIntegral_sq_shift_le {u : E → ℝ} {κ r : ℝ} (hκ : 0 ≤ κ) (hr : r ≤ 1)
    (h1 : ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u y ≤ 1) :
    ∫⁻ x in ball (0 : E) r, ENNReal.ofReal (max (u x - (1 - κ)) 0 ^ 2) ≤
      ENNReal.ofReal (κ ^ 2) * ENNReal.ofReal (volume (ball (0 : E) 1)).toReal := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine setLIntegral_ofReal_le (by positivity) ?_ ?_
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr) h1] with x hx
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hκ) 2
  · rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    exact measure_mono (ball_subset_ball hr)

variable (d) in
/-- **The terms of lower order at the level `1 − κ`** are at most `M κ²`, for functions `u ≤ 1` on
`B_1` with `Tail((u − 1)₊; 0, 1) ≤ κ`. -/
theorem exists_fdgLowerTerms_le (hs : 0 < s) {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hr : r ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (u : E → ℝ) (κ : ℝ), 0 < κ →
      (∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u y ≤ 1) →
      fractionalTail d s (fun y ↦ max (u y - 1) 0) 0 1 ≤ ENNReal.ofReal κ →
      fdgLowerTerms s u (1 - κ) 0 ρ r ≤ ENNReal.ofReal (M * κ ^ 2) := by
  obtain ⟨D, hD, hDt⟩ := exists_tail_shift_le d hs
  have hV : 0 < (volume (ball (0 : E) 1)).toReal := volume_real_ball_pos d
  have hr0 : 0 < r := hρ.trans hρr
  have hrρ : 0 < r - ρ := sub_pos.2 hρr
  refine ⟨(volume (ball (0 : E) 1)).toReal * (r ^ (2 * (1 - s)) / (r - ρ) ^ 2 +
    (r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s)) * D), by positivity,
    fun u κ hκ h1 htail ↦ ?_⟩
  have hI1 := setLIntegral_ofReal_le (f := fun x ↦ max (u x - (1 - κ)) 0) hκ.le
    ((ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr) h1).mono fun x hx ↦
      max_le (by linarith) hκ.le)
    ((measure_mono (ball_subset_ball hr)).trans_eq (ENNReal.ofReal_toReal
      (measure_ball_lt_top (μ := volume)).ne).symm)
  refine (add_le_add (mul_le_mul' le_rfl (setLIntegral_sq_shift_le hκ.le hr h1)) (mul_le_mul'
    (mul_le_mul' le_rfl hI1) (hDt u κ hκ h1 htail 0 (by simp) r hr0 hr))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

/-- The initial energy: `∫_{B_r} v₊² ≤ (1 − μ₀) |B_1|` if `v ≤ 1` on `B_1` and `v ≤ 0` on a
fraction `μ₀` of `B_1`. -/
private theorem setLIntegral_sq_posPart_le_of_volume {v : E → ℝ} (hv : Measurable v)
    (h1 : ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), v y ≤ 1) {μ₀ r : ℝ} (hμ₀ : 0 < μ₀)
    (hμ₁ : μ₀ ≤ 1) (hr : r ≤ 1)
    (hmeas : ENNReal.ofReal μ₀ * volume (ball (0 : E) 1) ≤
      volume {y | y ∈ ball (0 : E) 1 ∧ v y ≤ 0}) :
    ∫⁻ x in ball (0 : E) r, ENNReal.ofReal (max (v x) 0 ^ 2) ≤
      ENNReal.ofReal ((1 - μ₀) * (volume (ball (0 : E) 1)).toReal) := by
  set V := (volume (ball (0 : E) 1)).toReal
  set S₀ := {y | y ∈ ball (0 : E) 1 ∧ v y ≤ 0}
  have hSm : MeasurableSet S₀ := measurableSet_ball.inter (measurableSet_le hv measurable_const)
  have h2 : (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (max (v x) 0 ^ 2)) + volume S₀ ≤
      volume (ball (0 : E) 1) := by
    rw [← Measure.restrict_eq_self volume (fun y hy ↦ hy.1 : S₀ ⊆ ball 0 1),
      ← lintegral_indicator_one hSm, ← lintegral_add_right _ (measurable_one.indicator hSm),
      ← setLIntegral_one (ball 0 1)]
    refine lintegral_mono_ae (h1.mono fun x hx ↦ ?_)
    by_cases hxS : x ∈ S₀
    · simp [max_eq_right hxS.2, hxS]
    · rw [indicator_of_notMem hxS, add_zero, ENNReal.ofReal_le_one]
      exact pow_le_one₀ (le_max_right _ _) (max_le hx zero_le_one)
  refine (lintegral_mono_set (ball_subset_ball hr)).trans (ENNReal.le_of_add_le_add_right
    (a := ENNReal.ofReal μ₀ * volume (ball (0 : E) 1)) (by finiteness)
    (((add_le_add_right hmeas _).trans h2).trans_eq ?_))
  rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← add_mul,
    ← ENNReal.ofReal_add (by linarith) hμ₀.le, sub_add_cancel, ENNReal.ofReal_one, one_mul]

/-- The fraction of `B_1` covered by `B_ρ` for `ρ ≥ 1 − μ₀/(8d)`. -/
private theorem one_sub_div_le_pow (hd : 0 < d) {μ₀ ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : 1 - μ₀ / (8 * d) ≤ ρ) : 1 - μ₀ / 8 ≤ ρ ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 := one_add_mul_le_pow (a := ρ - 1) (by linarith) d
  have h3 : d * -(μ₀ / (8 * d)) ≤ d * (ρ - 1) := by gcongr; linarith
  rw [show d * -(μ₀ / (8 * d)) = -(μ₀ / 8) by field_simp] at h3
  rw [add_sub_cancel] at h2
  linarith

/-- **Propagation in time of the information on the measure**: if `u ≤ 1` on `[0, δ] × B_1` and
`u(0) ≤ 0` on a fraction `μ₀` of `B_1`, then `u(t) ≤ 1 − μ₀/16` on a fraction `μ₀/4` in `B_ρ` for
all `t ≤ δ`, if `δ` is small and `ρ` is close to `1`. -/
theorem exists_volume_le_propagation (hd : 0 < d) (hs : 0 < s) (hH : 0 ≤ H) {μ₀ ρ : ℝ}
    (hμ₀ : 0 < μ₀) (hμ₁ : μ₀ ≤ 1) (hρ0 : 0 < ρ) (hρ : 1 - μ₀ / (8 * d) ≤ ρ) (hρ1 : ρ < 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 ≤ δ → δ ≤ δ₀ → ∀ u : ℝ → E → ℝ, Measurable (Function.uncurry u) →
      MemPFDGPlus s μ H (Icc 0 δ) (ball 0 1) u →
      (∀ t ∈ Icc 0 δ, ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u t y ≤ 1) →
      (∀ᵐ t ∂volume.restrict (Icc 0 δ),
        fractionalTail d s (fun y ↦ max (u t y - 1) 0) 0 1 ≤ ENNReal.ofReal 1) →
      ENNReal.ofReal μ₀ * volume (ball (0 : E) 1) ≤ volume {y | y ∈ ball (0 : E) 1 ∧ u 0 y ≤ 0} →
      ∀ t ∈ Icc 0 δ, ENNReal.ofReal (μ₀ / 4 * (volume (ball (0 : E) 1)).toReal) ≤
        volume ({y | u t y ≤ 1 - μ₀ / 16} ∩ ball (0 : E) ρ) := by
  set r := (1 + ρ) / 2 with hr
  obtain ⟨M, hM, hlow⟩ := exists_fdgLowerTerms_le d hs hρ0 (by linarith : ρ < r) (by linarith)
  set V := (volume (ball (0 : E) 1)).toReal with hVdef
  have hV : 0 < V := volume_real_ball_pos d
  refine ⟨μ₀ * V / (4 * (H * M + 1)), by positivity,
    fun δ hδ hδ₀ u hu hP h1 htail hmeas t ht ↦ ?_⟩
  have hut (t : ℝ) : Measurable (u t) := by fun_prop
  -- the energy inequality at the level zero
  have hE := (le_self_add).trans
    (hP 0 r (ball_subset_ball (by linarith)) ρ hρ0 (by linarith) 0 0 t ht.1
      (Icc_subset_Icc le_rfl ht.2))
  simp only [sub_zero] at hE
  have hL : ∫⁻ τ in Icc 0 t, fdgLowerTerms s (u τ) 0 0 ρ r ≤ ENNReal.ofReal (M * δ) := by
    refine (lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)).trans ((lintegral_mono_ae
      (g := fun _ ↦ ENNReal.ofReal M) ?_).trans_eq ?_)
    · filter_upwards [htail, ae_restrict_mem measurableSet_Icc] with τ h2 h3
      simpa using hlow (u τ) 1 one_pos (h1 τ h3) h2
    · rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hM.le, sub_zero]
  -- Chebyshev at the time `t`
  set ε := μ₀ / 16 with hε
  have hA : MeasurableSet {y | u t y ≤ 1 - ε} := measurableSet_le (hut t) measurable_const
  have hcheb : (1 - ε) ^ 2 * volume.real (ball (0 : E) ρ \ {y | u t y ≤ 1 - ε}) ≤
      (1 - μ₀) * V + H * (M * δ) := by
    have h3 : 0 ≤ (1 - μ₀) * V := mul_nonneg (by linarith) hV.le
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (sq_nonneg _),
      ofReal_measureReal ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne,
      ENNReal.ofReal_add h3 (by positivity),
      ENNReal.ofReal_mul hH, ← setLIntegral_const]
    refine ((setLIntegral_mono' (measurableSet_ball.diff hA) fun x hx ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by linarith) ?_ 2)).trans (lintegral_mono_set sdiff_subset)).trans
      (hE.trans (add_le_add (setLIntegral_sq_posPart_le_of_volume (hut 0) (h1 0 ⟨le_rfl, hδ⟩)
        hμ₀ hμ₁ (by linarith) hmeas) (mul_le_mul' le_rfl hL)))
    exact le_max_of_le_left (not_le.1 hx.2).le
  -- the measure of the complement
  have hbern := one_sub_div_le_pow hd hρ0 hρ
  have hδM : H * (M * δ) ≤ μ₀ / 4 * V := by
    rw [le_div_iff₀ (by positivity)] at hδ₀
    nlinarith [mul_nonneg hH hM.le]
  have h4 : 1 - 3 * μ₀ / 4 ≤ (1 - ε) ^ 2 * (1 - μ₀ / 2) := by
    rw [hε]
    nlinarith [sq_nonneg μ₀, mul_nonneg (sq_nonneg μ₀) (by linarith : 0 ≤ 1 - μ₀ / 2)]
  have hb : volume.real (ball (0 : E) ρ \ {y | u t y ≤ 1 - ε}) ≤ (1 - μ₀ / 2) * V := by
    refine le_of_mul_le_mul_left (hcheb.trans ?_) (pow_pos (by linarith) 2 : 0 < (1 - ε) ^ 2)
    nlinarith
  have hsum := measureReal_inter_add_sdiff (μ := volume) (s := ball (0 : E) ρ) hA
    measure_ball_lt_top.ne
  rw [measureReal_def _ (ball (0 : E) ρ), volume_ball_eq 0 hρ0, ENNReal.toReal_ofReal
    (by positivity), measureReal_def _ (ball (0 : E) 1), ← hVdef] at hsum
  rw [inter_comm]
  refine ENNReal.ofReal_le_of_le_toReal (show _ ≤ volume.real _ from ?_)
  nlinarith

/-- **The good term integrated in time**: if `u ≤ 1` on `[0, δ] × B_1` and `u(t) ≤ 1 − ε` on a set
of measure at least `m` in `B_ρ` for every `t`, then `∫ ∫ (u − 1 + η)₊` is at most a multiple of
`η²`. The number `M` bounds the terms of lower order at the level `1 − η`. -/
theorem MemPFDGPlus.lintegral_lintegral_posPart_le (hs : 0 < s) (hμ : 0 < μ) (hH : 0 ≤ H)
    {u : ℝ → E → ℝ} (hu : Measurable (Function.uncurry u)) {δ ρ r ε η m M : ℝ} (hδ : 0 ≤ δ)
    (hP : MemPFDGPlus s μ H (Icc 0 δ) (ball 0 1) u) (hρ : 0 < ρ) (hρr : ρ < r) (hr : r ≤ 1)
    (hη : 0 < η) (hηε : η ≤ ε / 2) (hM : 0 ≤ M)
    (h1 : ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u 0 y ≤ 1)
    (hlow : ∀ᵐ t ∂volume.restrict (Icc 0 δ),
      fdgLowerTerms s (u t) (1 - η) 0 ρ r ≤ ENNReal.ofReal (M * η ^ 2))
    (hS : ∀ t ∈ Icc 0 δ, ENNReal.ofReal m ≤ volume ({y | u t y ≤ 1 - ε} ∩ ball (0 : E) ρ)) :
    ENNReal.ofReal (μ * (ε / 2 * 2 ^ (-((d : ℝ) + 2 * s)) * m)) *
        (∫⁻ t in Icc 0 δ, ∫⁻ x in ball (0 : E) ρ, ENNReal.ofReal (max (u t x - (1 - η)) 0)) ≤
      ENNReal.ofReal (((volume (ball (0 : E) 1)).toReal + H * (M * δ)) * η ^ 2) := by
  have hut (t : ℝ) : Measurable (u t) := by fun_prop
  have hgood : ∀ t ∈ Icc 0 δ, ENNReal.ofReal (ε / 2 * 2 ^ (-((d : ℝ) + 2 * s)) * m) *
      (∫⁻ x in ball (0 : E) ρ, ENNReal.ofReal (max (u t x - (1 - η)) 0)) ≤
        fdgGoodTerm s (u t) (1 - η) 0 ρ := fun t ht ↦ by
    have h := fdgGoodTerm_ge (u := fun y ↦ 1 * u t y + -(1 - ε)) (ℓ := ε - η) hs.le (by linarith)
      (hρr.le.trans hr) ((measurableSet_le (hut t) measurable_const).inter measurableSet_ball)
      (fun y hy ↦ by have : u t y ≤ 1 - ε := hy.1; linarith) inter_subset_right
    have e (x : E) : u t x + -(1 - ε) - (ε - η) = u t x - (1 - η) := by ring
    rw [fdgGoodTerm_affine s (u t) one_pos, show (ε - η - -(1 - ε)) / 1 = 1 - η by ring] at h
    simp only [one_pow, ENNReal.ofReal_one, one_mul, e] at h
    refine le_trans (mul_le_mul' ?_ le_rfl) h
    rw [ENNReal.ofReal_mul (mul_nonneg (by linarith) (by positivity))]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr; linarith)) (hS t ht)
  have hE := (le_add_self).trans (hP 0 r (ball_subset_ball hr) ρ hρ hρr (1 - η) 0 δ hδ subset_rfl)
  rw [ENNReal.ofReal_mul hμ.le, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc fun t ht ↦
    (hgood t ht).trans le_add_self)).trans (hE.trans ((add_le_add (setLIntegral_sq_shift_le hη.le
      hr h1) (mul_le_mul' le_rfl (lintegral_mono_ae hlow))).trans_eq ?_))
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hH, ← ENNReal.ofReal_add
    (by positivity) (by positivity)]
  ring_nf

/-- **Decay after a short time**: if `u ≤ 1` on `[0, δ] × B_1`, the tails of `(u − 1)₊` are small
and `u(0) ≤ 0` on a fraction `μ₀` of `B_1`, then `u ≤ 1 − θ` on `[δ/2, δ] × B_{1/2}`. The time `δ`
can be taken smaller than any given number. -/
theorem exists_short_time_decay (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hμ : 0 < μ) (hH : 0 ≤ H)
    {μ₀ τ₀ : ℝ} (hμ₀ : 0 < μ₀) (hμ₁ : μ₀ ≤ 1) (hτ₀ : 0 < τ₀) :
    ∃ δ θ ε₀ : ℝ, 0 < δ ∧ δ ≤ τ₀ ∧ 0 < θ ∧ θ < 1 ∧ 0 < ε₀ ∧ ∀ u : ℝ → E → ℝ,
      Measurable (Function.uncurry u) → MemPFDGPlus s μ H (Icc 0 δ) (ball 0 1) u →
      (∀ t ∈ Icc 0 δ, ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u t y ≤ 1) →
      (∀ᵐ t ∂volume.restrict (Icc 0 δ),
        fractionalTail d s (fun y ↦ max (u t y - 1) 0) 0 1 ≤ ENNReal.ofReal ε₀) →
      ENNReal.ofReal μ₀ * volume (ball (0 : E) 1) ≤ volume {y | y ∈ ball (0 : E) 1 ∧ u 0 y ≤ 0} →
      ∀ t ∈ Icc (δ / 2) δ, ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)), u t y ≤ 1 - θ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hV : 0 < (volume (ball (0 : E) 1)).toReal := volume_real_ball_pos d
  -- radii
  obtain ⟨ρ, hρ78, hρμ, hρ1⟩ : ∃ ρ : ℝ, 7 / 8 ≤ ρ ∧ 1 - μ₀ / (8 * d) ≤ ρ ∧ ρ < 1 := by
    have : 0 < μ₀ / (8 * d) := by positivity
    exact ⟨max (7 / 8) (1 - μ₀ / (8 * d)), le_max_left _ _, le_max_right _ _,
      max_lt (by norm_num) (by linarith)⟩
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨M, hM, hlow⟩ := exists_fdgLowerTerms_le d hs hρ0 (by linarith : ρ < (1 + ρ) / 2)
    (by linarith)
  obtain ⟨D, hD, hDt⟩ := exists_tail_shift_le d hs
  obtain ⟨δ₀, hδ₀, hprop⟩ := exists_volume_le_propagation (d := d) (μ := μ) hd hs hH hμ₀ hμ₁ hρ0 hρμ
    hρ1
  obtain ⟨δ, hδ, hδδ₀, hδτ₀⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ τ₀ :=
    ⟨min δ₀ τ₀, lt_min hδ₀ hτ₀, min_le_left _ _, min_le_right _ _⟩
  -- the local bound
  obtain ⟨σ, hσ, hσ1, hσD⟩ := exists_pos_le_mul_le one_pos one_half_pos hD.le
  obtain ⟨C, hC, hloc⟩ := exists_localBound_of_memPFDGPlus (d := d) hd hs hs1 hμ hH hσ hσ1
  obtain ⟨r₀, hr₀, hr₀4, hr₀δ⟩ := exists_mul_rpow_le_of_pos (by positivity : 0 < 2 * s) 1
    (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 4)
  rw [one_mul] at hr₀δ
  -- the constants
  set g := μ * (μ₀ / 16 / 2 * 2 ^ (-((d : ℝ) + 2 * s)) *
    (μ₀ / 4 * (volume (ball (0 : E) 1)).toReal)) with hgdef
  have hg : 0 < g := by rw [hgdef]; positivity
  set L := (volume (ball (0 : E) 1)).toReal + H * (M * δ) with hLdef
  have hL : 0 < L := by rw [hLdef]; positivity
  obtain ⟨η, hη, hη1, hη2⟩ := exists_pos_le_mul_le (by positivity : 0 < μ₀ / 16 / 2)
    (by positivity : 0 < r₀ ^ (2 * s) * r₀ ^ d * g) (by positivity : 0 ≤ 4 * C * L)
  refine ⟨δ, η / 2, η, hδ, hδτ₀, by positivity, by linarith, hη,
    fun u hu hP h1 htail hmeas t ht ↦ ?_⟩
  have hgood := hP.lintegral_lintegral_posPart_le (r := (1 + ρ) / 2) hs hμ hH hu hδ.le hρ0
    (by linarith) (by linarith) hη hη1 hM.le (h1 0 ⟨le_rfl, hδ.le⟩)
    (by
      filter_upwards [htail, ae_restrict_mem measurableSet_Icc] with t h2 h3
      exact hlow (u t) η hη (h1 t h3) h2)
    (hprop δ hδ.le hδδ₀ u hu hP h1 (htail.mono fun t h ↦
      h.trans (ENNReal.ofReal_le_ofReal (by linarith))) hmeas)
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hg).ne')
    (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos hg] at hgood
  -- the local bound on small cylinders
  refine ae_restrict_ball_of_forall (r := r₀ / 2) (by positivity) fun x₀ hx₀ ↦ ?_
  have hx₀' : ‖x₀‖ < 1 / 2 := mem_ball_zero_iff.1 hx₀
  have hsub : ball x₀ r₀ ⊆ ball (0 : E) ρ := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hsubt : Icc (t - r₀ ^ (2 * s)) t ⊆ Icc 0 δ := Icc_subset_Icc (by linarith [ht.1]) ht.2
  have hv := hloc x₀ t r₀ hr₀ (fun t x ↦ 1 * u t x + -(1 - η)) (by fun_prop)
    ((hP.affine one_pos _).mono hsubt (hsub.trans (ball_subset_ball hρ1.le))) (D * η) (η / 2)
    (by positivity) (by positivity) (by nlinarith) ?_ ?_ t
    ⟨sub_le_self _ (by positivity), le_rfl⟩
  · filter_upwards [hv] with y hy
    linarith
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubt htail,
      ae_restrict_mem measurableSet_Icc] with τ h2 h3
    simp only [one_mul, ← sub_eq_add_neg]
    exact hDt (u τ) η hη (h1 τ (hsubt h3)) h2 x₀ hx₀'.le _ (by positivity) (by linarith)
  · simp only [one_mul, ← sub_eq_add_neg]
    refine (mul_le_mul' le_rfl (setLIntegral_posPart_sq_le measurableSet_Icc hη.le
      (fun τ hτ ↦ (ae_restrict_of_ae_restrict_of_subset (hsub.trans (ball_subset_ball hρ1.le))
        (h1 τ (hsubt hτ))).mono fun x hx ↦ by linarith)
      (((lintegral_mono_set hsubt).trans (lintegral_mono fun τ ↦
        lintegral_mono_set hsub)).trans hgood))).trans ?_
    rw [← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hg]
    linarith [mul_le_mul_of_nonneg_right hη2 (sq_nonneg η)]

/-- **One more step in time**: a bound `u ≤ 1 − θ` on `B_{1/2}` at the time `t` gives the bound
`u ≤ 1 − θ θ₂` at the time `t + δ`. -/
private theorem memPFDGPlus_decay_step {δ θ₂ ε₂ θ S t : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hstep : ∀ u : ℝ → E → ℝ, Measurable (Function.uncurry u) →
      MemPFDGPlus s μ H (Icc 0 δ) (ball 0 1) u →
      (∀ t ∈ Icc 0 δ, ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u t y ≤ 1) →
      (∀ᵐ t ∂volume.restrict (Icc 0 δ),
        fractionalTail d s (fun y ↦ max (u t y - 1) 0) 0 1 ≤ ENNReal.ofReal ε₂) →
      ENNReal.ofReal ((1 / 2) ^ d) * volume (ball (0 : E) 1) ≤
        volume {y | y ∈ ball (0 : E) 1 ∧ u 0 y ≤ 0} →
      ∀ t ∈ Icc (δ / 2) δ, ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)), u t y ≤ 1 - θ₂)
    {u : ℝ → E → ℝ} (hu : Measurable (Function.uncurry u))
    (hP : MemPFDGPlus s μ H (Icc 0 S) (ball 0 1) u)
    (h1 : ∀ t ∈ Icc 0 S, ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u t y ≤ 1)
    (htail : ∀ᵐ t ∂volume.restrict (Icc 0 S),
      fractionalTail d s (fun y ↦ max (u t y - 1) 0) 0 1 ≤ ENNReal.ofReal (θ * ε₂))
    (ht0 : 0 ≤ t) (htS : t + δ ≤ S)
    (ht : ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)), u t y ≤ 1 - θ) :
    ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)), u (t + δ) y ≤ 1 - θ * θ₂ := by
  have hsub : ∀ τ ∈ Icc 0 δ, t + τ ∈ Icc 0 S := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hv := hstep (fun τ y ↦ θ⁻¹ * u (t + τ) y + -(θ⁻¹ * (1 - θ)))
  have hsub : ∀ τ ∈ Icc 0 δ, t + τ ∈ Icc 0 S := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hθ' := inv_pos.2 hθ
  have hv := hstep (fun τ y ↦ θ⁻¹ * u (t + τ) y + (1 - θ⁻¹)) (by fun_prop)
    ((hP.comp_add_time t hsub).affine hθ' _)
    (fun τ hτ ↦ (h1 _ (hsub τ hτ)).mono fun y hy ↦ by nlinarith) ?_ ?_ δ ⟨by linarith, le_rfl⟩
  · filter_upwards [hv] with y hy
    have h2 : θ⁻¹ * (u (t + δ) y - 1) ≤ -θ₂ := by linarith
    rw [inv_mul_le_iff₀ hθ] at h2
    linarith
  · filter_upwards [ae_restrict_comp_affine t one_pos measurableSet_Icc measurableSet_Icc
      (by simpa only [one_mul] using hsub) htail] with τ hτ
    have e : (fun y ↦ max (θ⁻¹ * u (t + τ) y + (1 - θ⁻¹) - 1) 0) =
        fun y ↦ θ⁻¹ * max (u (t + 1 * τ) y - 1) 0 := by
      funext y
      rw [mul_max_of_nonneg _ _ hθ'.le, mul_zero, one_mul]
      ring_nf
    rw [e, fractionalTail_smul, Real.eNorm_eq_ofReal hθ'.le]
    refine (mul_le_mul' le_rfl hτ).trans_eq ?_
    rw [← ENNReal.ofReal_mul hθ'.le, inv_mul_cancel_left₀ hθ.ne']
  · rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
      ← ENNReal.ofReal_mul (by positivity), ← measureReal_def, ← volume_ball_eq 0 one_half_pos]
    rw [ae_restrict_iff' measurableSet_ball] at ht
    refine measure_mono_ae (ht.mono fun y hy hyb ↦ ⟨ball_subset_ball (by norm_num) hyb, ?_⟩)
    have h2 : θ⁻¹ * u t y ≤ θ⁻¹ * (1 - θ) := mul_le_mul_of_nonneg_left (hy hyb) hθ'.le
    rw [mul_sub, inv_mul_cancel₀ hθ.ne'] at h2
    rw [add_zero]
    linarith

/-- **Expansion of positivity in time**, stated for the upper class: if `u ≤ 1` on `[0, S] × B_1`,
the tails of `(u − 1)₊` are small and `u(0) ≤ 0` on a fraction `μ₀` of `B_1`, then `u ≤ 1 − θ` on
`[τ₀, S] × B_{1/2}`. -/
theorem exists_decay_of_memPFDGPlus (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hμ : 0 < μ)
    (hH : 0 ≤ H) {μ₀ τ₀ S : ℝ} (hμ₀ : 0 < μ₀) (hμ₁ : μ₀ ≤ 1) (hτ₀ : 0 < τ₀) (hS : τ₀ ≤ S) :
    ∃ θ ε₀ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < ε₀ ∧ ∀ u : ℝ → E → ℝ,
      Measurable (Function.uncurry u) → MemPFDGPlus s μ H (Icc 0 S) (ball 0 1) u →
      (∀ t ∈ Icc 0 S, ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u t y ≤ 1) →
      (∀ᵐ t ∂volume.restrict (Icc 0 S),
        fractionalTail d s (fun y ↦ max (u t y - 1) 0) 0 1 ≤ ENNReal.ofReal ε₀) →
      ENNReal.ofReal μ₀ * volume (ball (0 : E) 1) ≤ volume {y | y ∈ ball (0 : E) 1 ∧ u 0 y ≤ 0} →
      ∀ t ∈ Icc τ₀ S, ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)), u t y ≤ 1 - θ := by
  obtain ⟨δ₁, θ₁, ε₁, hδ₁, hδτ, hθ₁, hθ₁1, hε₁, h₁⟩ :=
    exists_short_time_decay (d := d) hd hs hs1 hμ hH hμ₀ hμ₁ hτ₀
  obtain ⟨δ₂, θ₂, ε₂, hδ₂, hδ₂₁, hθ₂, hθ₂1, hε₂, h₂⟩ :=
    exists_short_time_decay (d := d) hd hs hs1 hμ hH (μ₀ := (1 / 2) ^ d) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) (half_pos hδ₁)
  have key : ∀ n : ℕ, ∃ θ ε₀ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < ε₀ ∧ ∀ u : ℝ → E → ℝ,
      Measurable (Function.uncurry u) → MemPFDGPlus s μ H (Icc 0 S) (ball 0 1) u →
      (∀ t ∈ Icc 0 S, ∀ᵐ y ∂volume.restrict (ball (0 : E) 1), u t y ≤ 1) →
      (∀ᵐ t ∂volume.restrict (Icc 0 S),
        fractionalTail d s (fun y ↦ max (u t y - 1) 0) 0 1 ≤ ENNReal.ofReal ε₀) →
      ENNReal.ofReal μ₀ * volume (ball (0 : E) 1) ≤ volume {y | y ∈ ball (0 : E) 1 ∧ u 0 y ≤ 0} →
      ∀ t ∈ Icc (δ₁ / 2) S, t ≤ δ₁ + n * (δ₂ / 2) →
        ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)), u t y ≤ 1 - θ := by
    intro n
    induction n with
    | zero =>
      refine ⟨θ₁, ε₁, hθ₁, hθ₁1, hε₁, fun u hu hP h1 htail hmeas t ht htn ↦ ?_⟩
      have hsub : Icc 0 δ₁ ⊆ Icc 0 S := Icc_subset_Icc le_rfl (hδτ.trans hS)
      rw [Nat.cast_zero, zero_mul, add_zero] at htn
      exact h₁ u hu (hP.mono hsub subset_rfl) (fun t ht ↦ h1 t (hsub ht))
        (ae_restrict_of_ae_restrict_of_subset hsub htail) hmeas t ⟨ht.1, htn⟩
    | succ n ih =>
      obtain ⟨θ, ε, hθ, hθ1, hε, h⟩ := ih
      refine ⟨θ * θ₂, min ε (θ * ε₂), by positivity, by nlinarith, lt_min hε (by positivity),
        fun u hu hP h1 htail hmeas t ht htn ↦ ?_⟩
      have hprev := h u hu hP h1 (htail.mono fun t h ↦
        h.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) hmeas
      push_cast at htn
      by_cases htn' : t ≤ δ₁ + n * (δ₂ / 2)
      · filter_upwards [hprev t ht htn'] with y hy
        nlinarith
      · have hn : 0 ≤ (n : ℝ) * (δ₂ / 2) := by positivity
        have h3 := memPFDGPlus_decay_step hδ₂ hθ h₂ hu hP h1 (htail.mono fun t h ↦
          h.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) (t := t - δ₂) (by linarith)
          (by linarith [ht.2]) (hprev (t - δ₂) ⟨by linarith, by linarith [ht.2]⟩ (by linarith))
        rwa [sub_add_cancel] at h3
  obtain ⟨n, hn⟩ := exists_nat_ge ((S - δ₁) / (δ₂ / 2))
  obtain ⟨θ, ε₀, hθ, hθ1, hε₀, h⟩ := key n
  refine ⟨θ, ε₀, hθ, hθ1, hε₀, fun u hu hP h1 htail hmeas t ht ↦
    h u hu hP h1 htail hmeas t ⟨by linarith [ht.1], ht.2⟩ ?_⟩
  rw [div_le_iff₀ (by positivity)] at hn
  linarith [ht.2]

end EllipticRegularity
