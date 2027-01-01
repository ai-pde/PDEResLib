import PDEResLib.EllipticRegularity.Foundations.Geometry.Cylinders
import PDEResLib.EllipticRegularity.Parabolic.Viscosity.ABP

/-!
# Spreading of positivity for parabolic supersolutions

Let `u ≥ 0` be a supersolution, `𝓜⁻(D²u) − ∂ₜu ≤ f`, with `f` small in `L^{d+1}`.

* If `u` is large on most of a cylinder, it is large on the central ball at the final time. This
  follows from the Alexandrov–Bakelman–Pucci estimate for `u − 4t(1 − |x|²)`.
* If `u ≥ h` on a ball at some time, then `u ≥ θh` on every larger ball at later times. This follows
  from the maximum principle and the subsolution `e^{−kt} (r₀² + σt − |x|²)₊²`, whose support
  expands at an arbitrary speed `σ`.

Together: if `u` is large on most of a cylinder, it is bounded below on an arbitrarily large
cylinder directly after it.

## Main definitions

* `IsNonnegSuper λ Λ W u f e`: a nonnegative supersolution on `W` with `‖f‖_{L^{d+1}(W)} ≤ e`.

## Main results

* `exists_le_of_measure_le`, `exists_le_of_le_ball`: the two statements above.
* `exists_le_forward_of_measure_le`: the combination.

## References

* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: I*, Comm. Pure Appl.
  Math. 45 (1992), 27–76.
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {lam Lam e : ℝ} {u f : ℝ × (𝔼 d) → ℝ} {W W' : Set (ℝ × 𝔼 d)}

/-! ### Nonnegative supersolutions -/

/-- The parabolic affine map is a measurable embedding. -/
theorem measurableEmbedding_parabolicMap (z₀ : ℝ × 𝔼 d) {r : ℝ} (hr : 0 < r) :
    MeasurableEmbedding (parabolicMap z₀ r) :=
  (parabolic d).measurableEmbedding_map z₀ r hr

/-- The measure of a preimage under the parabolic affine map. -/
theorem volume_preimage_parabolicMap (z₀ : ℝ × 𝔼 d) {r : ℝ} (hr : 0 < r) (A : Set (ℝ × 𝔼 d)) :
    volume (parabolicMap z₀ r ⁻¹' A) = ENNReal.ofReal (r ^ (-(d + 2 : ℝ))) * volume A := by
  have h1 : Measure.map (parabolicMap z₀ r) volume =
      ENNReal.ofReal (r ^ (-(d + 2 : ℝ))) • volume := (parabolic d).map_measure z₀ r hr
  rw [← (measurableEmbedding_parabolicMap z₀ hr).map_apply, h1, smul_apply, smul_eq_mul]

/-- A cylinder `(a, b] × B_r(x)` with `a < b` and `r > 0` has positive measure. -/
theorem volume_Ioc_prod_ball_ne_zero {a b r : ℝ} (hab : a < b) (hr : 0 < r) (x : 𝔼 d) :
    volume (Ioc a b ×ˢ ball x r) ≠ 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne' (measure_ball_pos _ _ hr).ne'

/-- A cylinder `(a, b] × B_r(x)` has finite measure. -/
theorem volume_Ioc_prod_ball_ne_top (a b r : ℝ) (x : 𝔼 d) :
    volume (Ioc a b ×ˢ ball x r) ≠ ∞ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

/-- The norm of the right-hand side after a parabolic change of variables. -/
theorem eLpNorm_comp_parabolicMap (z₀ : ℝ × 𝔼 d) {r : ℝ} (hr : 0 < r)
    (hf : AEStronglyMeasurable f (volume.restrict W)) :
    eLpNorm (fun z ↦ r ^ 2 * f (parabolicMap z₀ r z)) (d + 1 : ℕ)
      (volume.restrict (parabolicMap z₀ r ⁻¹' W)) =
      ENNReal.ofReal (r ^ (d / (d + 1) : ℝ)) * eLpNorm f (d + 1 : ℕ) (volume.restrict W) := by
  have he := measurableEmbedding_parabolicMap z₀ hr
  have h1 : Measure.map (parabolicMap z₀ r) volume =
      ENNReal.ofReal (r ^ (-(d + 2 : ℝ))) • volume := (parabolic d).map_measure z₀ r hr
  have h2 := he.eLpNorm_map_measure (g := f) (p := (d + 1 : ℕ))
    (μ := volume.restrict (parabolicMap z₀ r ⁻¹' W))
  rw [← he.restrict_map, h1, Measure.restrict_smul,
    eLpNorm_smul_measure_of_ne_top (ENNReal.natCast_ne_top _) f _ hf, Function.comp_def,
    smul_eq_mul] at h2
  change eLpNorm ((r ^ 2) • fun z ↦ f (parabolicMap z₀ r z)) _ _ = _
  rw [eLpNorm_const_smul, ← h2, Real.eNorm_of_nonneg (by positivity), ← mul_assoc,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_mul hr.le, ← Real.rpow_natCast, ← Real.rpow_add hr, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  congr 3
  push_cast
  field_simp
  ring

/-- A nonnegative supersolution `u` of `𝓜⁻(D²u) − ∂ₜu ≤ f` on `W`, with `f` continuous on `W` and
`‖f‖_{L^{d+1}(W)} ≤ e`. -/
structure IsNonnegSuper (lam Lam : ℝ) (W : Set (ℝ × 𝔼 d)) (u f : ℝ × (𝔼 d) → ℝ) (e : ℝ) :
    Prop where
  /-- The equation. -/
  super : IsParabolicPucciSuper lam Lam f W u
  /-- The right-hand side is continuous. -/
  continuousOn_rhs : ContinuousOn f W
  /-- The function is nonnegative. -/
  nonneg : ∀ z ∈ W, 0 ≤ u z
  /-- The bound for the right-hand side. -/
  norm_le : eLpNorm f (d + 1 : ℕ) (volume.restrict W) ≤ ENNReal.ofReal e

namespace IsNonnegSuper

/-- The right-hand side is measurable. -/
theorem aestronglyMeasurable_rhs (h : IsNonnegSuper lam Lam W u f e) :
    AEStronglyMeasurable f (volume.restrict W) :=
  aestronglyMeasurable_of_eLpNorm_ne_top (h.norm_le.trans_lt ENNReal.ofReal_lt_top).ne

/-- Restriction to a smaller set. -/
theorem mono (h : IsNonnegSuper lam Lam W u f e) (hW : W' ⊆ W) :
    IsNonnegSuper lam Lam W' u f e where
  super := h.super.mono hW
  continuousOn_rhs := h.continuousOn_rhs.mono hW
  nonneg := fun z hz ↦ h.nonneg z (hW hz)
  norm_le := (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hW)).trans h.norm_le

/-- Parabolic changes of variables and division by a positive number. -/
theorem rescale (h : IsNonnegSuper lam Lam W u f e) (z₀ : ℝ × 𝔼 d) {r a : ℝ} (hr : 0 < r)
    (ha : 0 < a) :
    IsNonnegSuper lam Lam (parabolicMap z₀ r ⁻¹' W) (fun z ↦ a⁻¹ * u (parabolicMap z₀ r z))
      (fun z ↦ a⁻¹ * (r ^ 2 * f (parabolicMap z₀ r z))) (a⁻¹ * (r ^ (d / (d + 1) : ℝ) * e)) where
  super := by simpa using (h.super.comp_affine z₀ hr).affine (inv_pos.2 ha) 0
  continuousOn_rhs := continuousOn_const.mul (continuousOn_const.mul (h.continuousOn_rhs.comp
    (contDiff_parabolicMap z₀ r (n := 0)).continuous.continuousOn fun _ hz ↦ hz))
  nonneg := fun z hz ↦ mul_nonneg (inv_nonneg.2 ha.le) (h.nonneg _ hz)
  norm_le := by
    change eLpNorm (a⁻¹ • fun z ↦ r ^ 2 * f (parabolicMap z₀ r z)) _ _ ≤ _
    rw [eLpNorm_const_smul, eLpNorm_comp_parabolicMap z₀ hr h.aestronglyMeasurable_rhs,
      Real.eNorm_of_nonneg (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact h.norm_le

/-- A larger bound for the right-hand side. -/
theorem mono_bound (h : IsNonnegSuper lam Lam W u f e) {e' : ℝ} (he : e ≤ e') :
    IsNonnegSuper lam Lam W u f e' :=
  { h with norm_le := h.norm_le.trans (ENNReal.ofReal_le_ofReal he) }

end IsNonnegSuper

/-! ### Large values on most of a cylinder -/

/-- The Hessian of `|x|²`. -/
theorem hessian_norm_sq (x : 𝔼 d) :
    hessian (fun y ↦ ‖y‖ ^ 2) x = (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simpa using hessian_comp_norm_sub_sq 0 x hasDerivAt_id (hasDerivAt_const _ 1)

/-- The operator applied to the polynomial `−4t(1 − |x|²)`. -/
private theorem pucciPlus_sub_timeDeriv_le (hlL : lam ≤ Lam) (hl : 0 < lam) {z : ℝ × 𝔼 d}
    (hz : z ∈ Ioc (0 : ℝ) 1 ×ˢ ball (0 : 𝔼 d) 1) :
    pucciPlus lam Lam (spaceHessian (fun q ↦ -4 * q.1 * (1 - ‖q.2‖ ^ 2)) z) -
      timeDeriv (fun q ↦ -4 * q.1 * (1 - ‖q.2‖ ^ 2)) z ≤ 8 * (d * Lam) + 4 := by
  have hLam : 0 < Lam := hl.trans_le hlL
  have h1 : spaceHessian (fun q : ℝ × 𝔼 d ↦ -4 * q.1 * (1 - ‖q.2‖ ^ 2)) z =
      (8 * z.1) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have h2 : (fun x : 𝔼 d ↦ -4 * z.1 * (1 - ‖x‖ ^ 2)) =
        fun x ↦ (4 * z.1) * ‖x‖ ^ 2 + -(4 * z.1) := by
      funext x
      ring
    rw [spaceHessian, h2, hessian_const_mul_add, hessian_norm_sq, smul_smul]
    congr 1
    ring
  have h2 : timeDeriv (fun q : ℝ × 𝔼 d ↦ -4 * q.1 * (1 - ‖q.2‖ ^ 2)) z =
      -4 * (1 - ‖z.2‖ ^ 2) := by
    have h3 : HasDerivAt (fun s : ℝ ↦ -4 * s * (1 - ‖z.2‖ ^ 2)) (-4 * 1 * (1 - ‖z.2‖ ^ 2)) z.1 :=
      ((hasDerivAt_id z.1).const_mul (-4)).mul_const _
    refine h3.deriv.trans ?_
    ring
  have h3 := (pucciPlus_le_of_posSemidef (lam := lam)
    (M := (8 * z.1) • (1 : Matrix (Fin d) (Fin d) ℝ)) hlL
    (Matrix.PosSemidef.one.smul (by linarith [hz.1.1]))).1
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h3
  rw [h1, h2]
  have h4 : Lam * (8 * z.1 * d) ≤ Lam * (8 * 1 * d) := by
    have := hz.1.2
    gcongr
  nlinarith [sq_nonneg ‖z.2‖]

/-- **Large values on most of a cylinder.** If `u > 4` in the cylinder `(0, 1] × B₁` outside a set
of small measure, then `u ≥ 1` on the central ball at the final time. -/
theorem exists_le_of_measure_le (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ (u f : ℝ × (𝔼 d) → ℝ),
      IsNonnegSuper lam Lam (Icc 0 1 ×ˢ closedBall 0 1) u f ε →
      volume {z | z ∈ Ioc (0 : ℝ) 1 ×ˢ ball (0 : 𝔼 d) 1 ∧ u z ≤ 4} ≤ ENNReal.ofReal c →
      ∀ y ∈ closedBall (0 : 𝔼 d) (1 / 2), 1 ≤ u (1, y) := by
  have hLam : 0 < Lam := hl.trans_le hlL
  obtain ⟨C, hC, habp⟩ := abp (d := d) hd hl hlL
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 8 * (d * Lam) + 4 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨(1 / (2 * C * B)) ^ (d + 1) / 2, 1 / (2 * C), by positivity, by positivity,
    fun u f hu hmeas y hy ↦ ?_⟩
  by_contra! hcon
  have hy1 : ‖y‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hy
  set φ : ℝ × (𝔼 d) → ℝ := fun q ↦ -4 * q.1 * (1 - ‖q.2‖ ^ 2) with hφ
  have hφc : ContDiff ℝ 2 φ :=
    (contDiff_const.mul contDiff_fst).mul (contDiff_const.sub (contDiff_snd.norm_sq ℝ))
  have hsub : Ioc (0 : ℝ) 1 ×ˢ ball (0 : 𝔼 d) 1 ⊆ Icc 0 1 ×ˢ closedBall 0 1 :=
    Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall
  have key := habp 0 1 (fun z ↦ u z + φ z) (fun z ↦ f z + B)
    ((IsParabolicPucciSuper.add_contDiff hl hlL (hu.mono hsub).super
      fun z _ ↦ hφc.contDiffAt).mono_rhs fun z hz ↦ by
        rw [hB]
        exact add_le_add_right (pucciPlus_sub_timeDeriv_le hlL hl hz) _)
    (hu.super.1.add hφc.continuous.continuousOn) (hu.continuousOn_rhs.add continuousOn_const)
    (fun y hy ↦ by simpa [hφ] using hu.nonneg (0, y) ⟨⟨le_rfl, zero_le_one⟩, hy⟩)
    (fun s hs y hy ↦ by
      have := hu.nonneg (s, y) ⟨hs, sphere_subset_closedBall hy⟩
      rw [mem_sphere_zero_iff_norm] at hy
      simpa [hφ, hy] using this)
    (1, y) ⟨⟨zero_le_one, le_rfl⟩, closedBall_subset_closedBall (by norm_num) hy⟩
  set K := parabolicContact 0 1 fun z ↦ u z + φ z
  have hKs : K ⊆ Ioc (0 : ℝ) 1 ×ˢ ball (0 : 𝔼 d) 1 := fun z hz ↦ hz.1
  have huK := hu.mono (hKs.trans hsub)
  have hrhs := eLpNorm_max_add_le (p := (d + 1 : ℕ)) (by exact_mod_cast Nat.le_add_left 1 d)
    (ENNReal.natCast_ne_top _) huK.aestronglyMeasurable_rhs (ξ := fun _ ↦ B)
    aestronglyMeasurable_const .univ hB0.le fun x ↦ (indicator_of_mem (mem_univ x) fun _ ↦ B).ge
  rw [Measure.restrict_apply_univ, ENNReal.toReal_natCast] at hrhs
  -- a lower bound for the measure of the contact set
  have h1 := ofReal_pow_le_of_one_le hC hB0 (n := d + 1) d.succ_ne_zero (V := volume K)
    ((ENNReal.one_le_ofReal.2 (le_trans ?_ (le_max_left _ _))).trans (key.trans
      (mul_le_mul_right (hrhs.trans (add_le_add_left huK.norm_le _)) _)))
  swap
  · simp only [hφ]
    nlinarith [norm_nonneg y]
  -- the contact set is small
  have h2 := h1.trans ((measure_mono (t := {z | z ∈ Ioc (0 : ℝ) 1 ×ˢ ball (0 : 𝔼 d) 1 ∧ u z ≤ 4})
    fun z hz ↦ ⟨hKs hz, ?_⟩).trans hmeas)
  · rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    linarith [pow_pos (by positivity : 0 < 1 / (2 * C * B)) (d + 1)]
  have h3 : u z + φ z < 0 := hz.2.1
  have h4 : z.1 * (1 - ‖z.2‖ ^ 2) ≤ 1 * 1 := mul_le_mul (hKs hz).1.2
    (by linarith [sq_nonneg ‖z.2‖])
    (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (hKs hz).2).le)) zero_le_one
  simp only [hφ] at h3
  linarith

/-! ### Expansion of positivity -/

/-- The Hessian of `(c − |x|²)²`. -/
theorem hessian_sq_sub_norm_sq (c : ℝ) (x : 𝔼 d) :
    hessian (fun y ↦ (c - ‖y‖ ^ 2) ^ 2) x =
      (8 : ℝ) • Matrix.vecMulVec (fun k ↦ x k) (fun k ↦ x k) -
        (4 * (c - ‖x‖ ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h (t : ℝ) : HasDerivAt (fun t ↦ (c - t) ^ 2) (-2 * (c - t)) t := by
    simpa [Pi.pow_def] using ((hasDerivAt_id t).const_sub c).pow 2
  have h' (t : ℝ) : HasDerivAt (fun t ↦ -2 * (c - t)) 2 t := by
    simpa using ((hasDerivAt_id t).const_sub c).const_mul (-2)
  have h1 := hessian_comp_norm_sub_sq 0 x h (h' _)
  simp only [sub_zero] at h1
  rw [h1, sub_eq_add_neg (_ • Matrix.vecMulVec _ _), ← neg_smul]
  congr 2 <;> ring

/-- The barrier `e^{−kt} (r₀² + σt − |x|²)₊²`, supported in an expanding ball. -/
def expandingBarrier (r₀ σ k : ℝ) (z : ℝ × 𝔼 d) : ℝ :=
  Real.exp (-k * z.1) * max (r₀ ^ 2 + σ * z.1 - ‖z.2‖ ^ 2) 0 ^ 2

/-- The barrier is continuous. -/
theorem continuous_expandingBarrier (r₀ σ k : ℝ) :
    Continuous (expandingBarrier r₀ σ k : ℝ × (𝔼 d) → ℝ) := by
  unfold expandingBarrier
  fun_prop

/-- The barrier is nonnegative. -/
theorem expandingBarrier_nonneg (r₀ σ k : ℝ) (z : ℝ × 𝔼 d) : 0 ≤ expandingBarrier r₀ σ k z :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- The function `e^{−kt} (r₀² + σt − |x|²)²` is a subsolution where the bracket is positive. -/
private theorem le_operator_spread (hl : 0 < lam) (hlL : lam ≤ Lam) {r₀ σ k : ℝ} (hr₀ : 0 < r₀)
    (hσ : 0 ≤ σ) (hk : k = (8 * lam + 4 * (d * Lam) + 2 * σ) ^ 2 / (32 * lam * r₀ ^ 2))
    {z : ℝ × 𝔼 d} (hz : 0 ≤ z.1) (hg : 0 < r₀ ^ 2 + σ * z.1 - ‖z.2‖ ^ 2) :
    timeDeriv (fun q : ℝ × 𝔼 d ↦ Real.exp (-k * q.1) * (r₀ ^ 2 + σ * q.1 - ‖q.2‖ ^ 2) ^ 2) z ≤
      pucciMinus lam Lam (spaceHessian (fun q : ℝ × 𝔼 d ↦
        Real.exp (-k * q.1) * (r₀ ^ 2 + σ * q.1 - ‖q.2‖ ^ 2) ^ 2) z) := by
  set g := r₀ ^ 2 + σ * z.1 - ‖z.2‖ ^ 2 with hgdef
  have hLam : 0 < Lam := hl.trans_le hlL
  have h1 : timeDeriv (fun q : ℝ × 𝔼 d ↦
      Real.exp (-k * q.1) * (r₀ ^ 2 + σ * q.1 - ‖q.2‖ ^ 2) ^ 2) z =
      Real.exp (-k * z.1) * (-k * g ^ 2 + 2 * g * σ) := by
    have h2 : HasDerivAt (fun s : ℝ ↦ -k * s) (-k * 1) z.1 := (hasDerivAt_id z.1).const_mul (-k)
    have h3 : HasDerivAt (fun s : ℝ ↦ r₀ ^ 2 + σ * s - ‖z.2‖ ^ 2) (σ * 1) z.1 :=
      (((hasDerivAt_id z.1).const_mul σ).const_add _).sub_const _
    refine (h2.exp.mul (h3.pow 2)).deriv.trans ?_
    simp only [Pi.pow_apply, ← hgdef]
    push_cast
    ring
  have h2 : spaceHessian (fun q : ℝ × 𝔼 d ↦
      Real.exp (-k * q.1) * (r₀ ^ 2 + σ * q.1 - ‖q.2‖ ^ 2) ^ 2) z =
      Real.exp (-k * z.1) • ((8 : ℝ) • Matrix.vecMulVec (fun k ↦ z.2 k) (fun k ↦ z.2 k) -
        (4 * g) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    have h3 := hessian_const_mul_add (fun y : 𝔼 d ↦ (r₀ ^ 2 + σ * z.1 - ‖y‖ ^ 2) ^ 2)
      (Real.exp (-k * z.1)) 0 z.2
    simp only [add_zero] at h3
    rw [spaceHessian, h3, hessian_sq_sub_norm_sq]
  rw [h1, h2, pucciMinus_smul (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_pucciMinus_vecMulVec_sub hl hlL
    (by norm_num : (0 : ℝ) ≤ 8) (by positivity : 0 ≤ 4 * g) _)) (Real.exp_pos _).le
  have h3 : (fun k ↦ z.2 k) ⬝ᵥ (fun k ↦ z.2 k) = ‖z.2‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, ← sq]
  rw [h3]
  set A : ℝ := 8 * lam * r₀ ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set D : ℝ := 8 * lam + 4 * (d * Lam) + 2 * σ with hD
  have hkA : 4 * A * k = D ^ 2 := by
    rw [hk, hA]
    field_simp
    ring
  -- the discriminant
  have h4 : 0 ≤ A - D * g + k * g ^ 2 := by
    refine nonneg_of_mul_nonneg_right (a := 4 * A) ?_ (by positivity)
    have : 4 * A * (A - D * g + k * g ^ 2) = (2 * A - D * g) ^ 2 := by
      linear_combination g ^ 2 * hkA
    rw [this]
    positivity
  have h5 : ‖z.2‖ ^ 2 = r₀ ^ 2 + σ * z.1 - g := by rw [hgdef]; ring
  have h6 : 0 ≤ lam * (σ * z.1) := by positivity
  rw [h5]
  simp only [hA, hD] at h4
  linarith

/-- The class of supersolutions is stable under subtraction of the expanding barrier. -/
private theorem sub_spread (hl : 0 < lam) (hlL : lam ≤ Lam) {r₀ σ k h : ℝ} (hr₀ : 0 < r₀)
    (hσ : 0 ≤ σ) (hk : k = (8 * lam + 4 * (d * Lam) + 2 * σ) ^ 2 / (32 * lam * r₀ ^ 2))
    (hh : 0 ≤ h) (hu : IsParabolicPucciSuper lam Lam f W u) (hW : ∀ z ∈ W, 0 ≤ z.1) :
    IsParabolicPucciSuper lam Lam f W fun z ↦
      u z - h * expandingBarrier r₀ σ k z := by
  refine ⟨hu.1.sub (continuous_const.mul (continuous_expandingBarrier r₀ σ k)).continuousOn,
    fun z hz φ hφ he hle ↦ ?_⟩
  simp only [expandingBarrier] at he hle
  rcases le_or_gt (r₀ ^ 2 + σ * z.1 - ‖z.2‖ ^ 2) 0 with h0 | h0
  · -- the barrier vanishes at `z`
    refine hu.2 z hz φ hφ ?_ (hle.mono fun y hy hyt ↦ (hy hyt).trans ?_)
    · rw [← he, max_eq_right h0]
      ring
    · exact sub_le_self _ (mul_nonneg hh (expandingBarrier_nonneg r₀ σ k y))
  -- the barrier is smooth near `z`
  set ψ : ℝ × (𝔼 d) → ℝ := fun q ↦
    Real.exp (-k * q.1) * (r₀ ^ 2 + σ * q.1 - ‖q.2‖ ^ 2) ^ 2
  have hψh : ContDiffAt ℝ 2 (fun q ↦ h * ψ q + 0) z :=
    ((contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (((contDiff_const.add (contDiff_const.mul contDiff_fst)).sub
        (contDiff_snd.norm_sq ℝ)).pow 2))).add contDiff_const).contDiffAt
  have h1 := hu.2 z hz (fun q ↦ φ q + (h * ψ q + 0)) (hφ.add hψh) (by
    rw [← he, max_eq_left h0.le]
    ring) (by
    filter_upwards [hle, (by fun_prop : Continuous fun y : ℝ × 𝔼 d ↦
      r₀ ^ 2 + σ * y.1 - ‖y.2‖ ^ 2).continuousAt.eventually (lt_mem_nhds h0)] with y hy hy0 hyt
    have := hy hyt
    rw [max_eq_left hy0.le] at this
    linarith)
  dsimp only at h1 ⊢
  rw [spaceHessian_add hφ hψh, timeDeriv_add hφ hψh, spaceHessian_const_mul_add,
    timeDeriv_const_mul_add] at h1
  have h2 := pucciMinus_add_pucciMinus_le hl hlL (M := spaceHessian φ z)
    (N := h • spaceHessian ψ z)
  rw [pucciMinus_smul hh] at h2
  have h3 := mul_le_mul_of_nonneg_left (le_operator_spread hl hlL hr₀ hσ hk (hW z hz) h0) hh
  linarith

/-- **Expansion of positivity**, with the barrier. -/
theorem exists_spread_le (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r₀ σ : ℝ), 0 < r₀ → 0 ≤ σ → ∃ k : ℝ, 0 < k ∧
      ∀ (T : ℝ) (u f : ℝ × (𝔼 d) → ℝ) (e h : ℝ), 0 ≤ T → r₀ ^ 2 + σ * T ≤ 1 → 0 ≤ e → 0 ≤ h →
        IsNonnegSuper lam Lam (Icc 0 T ×ˢ closedBall 0 1) u f e →
        (∀ y ∈ closedBall (0 : 𝔼 d) r₀, h ≤ u (0, y)) →
        ∀ t ∈ Icc 0 T, ∀ y ∈ closedBall (0 : 𝔼 d) 1,
          h * expandingBarrier r₀ σ k (t, y) - C * e ≤ u (t, y) := by
  have hLam : 0 < Lam := hl.trans_le hlL
  obtain ⟨C, hC, habp⟩ := abp (d := d) hd hl hlL
  refine ⟨C, hC, fun r₀ σ hr₀ hσ ↦
    ⟨(8 * lam + 4 * (d * Lam) + 2 * σ) ^ 2 / (32 * lam * r₀ ^ 2), by positivity,
      fun T u f e h hT hT1 he hh hu hinit t ht y hy ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (8 * lam + 4 * (d * Lam) + 2 * σ) ^ 2 / (32 * lam * r₀ ^ 2) := ⟨_, rfl⟩
  rw [← hk]
  have hsub : Ioc 0 T ×ˢ ball (0 : 𝔼 d) 1 ⊆ Icc 0 T ×ˢ closedBall 0 1 :=
    Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall
  have hr1 : r₀ ^ 2 ≤ 1 := by nlinarith [mul_nonneg hσ hT]
  have key := habp 0 T _ f
    (sub_spread hl hlL hr₀ hσ hk hh (hu.super.mono hsub) fun z hz ↦ hz.1.1.le) (hu.super.1.sub
    (continuous_const.mul (continuous_expandingBarrier r₀ σ k)).continuousOn)
    hu.continuousOn_rhs (fun y hy ↦ by
    simp only [expandingBarrier, mul_zero, Real.exp_zero, one_mul, add_zero, sub_nonneg]
    rcases le_or_gt ‖y‖ r₀ with h1 | h1
    · refine (mul_le_of_le_one_right hh (pow_le_one₀ (le_max_right _ _) ?_)).trans
        (hinit y (mem_closedBall_zero_iff.2 h1))
      exact max_le (by linarith [sq_nonneg ‖y‖]) zero_le_one
    · rw [max_eq_right (by nlinarith), zero_pow two_ne_zero, mul_zero]
      exact hu.nonneg _ ⟨⟨le_rfl, hT⟩, hy⟩) (fun s hs y hy ↦ by
    have h1 : σ * s ≤ σ * T := by gcongr; exact hs.2
    rw [expandingBarrier, mem_sphere_zero_iff_norm.1 hy, max_eq_right (by linarith),
      zero_pow two_ne_zero, mul_zero, mul_zero, sub_zero]
    exact hu.nonneg _ ⟨hs, sphere_subset_closedBall hy⟩) (t, y) ⟨ht, hy⟩
  set K := parabolicContact 0 T fun z ↦ u z - h * expandingBarrier r₀ σ k z
  have huK : IsNonnegSuper lam Lam K u f e := hu.mono fun z hz ↦ hsub hz.1
  have h1 : eLpNorm (fun q ↦ max (f q) 0) (d + 1 : ℕ) (volume.restrict K) ≤ ENNReal.ofReal e := by
    refine (eLpNorm_mono ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      huK.aestronglyMeasurable_rhs) fun q ↦ ?_).trans huK.norm_le
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (Real.le_norm_self _) (norm_nonneg _)
  have h2 := key.trans (mul_le_mul_right h1 _)
  rw [← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  linarith [(le_max_left _ _).trans h2]

/-- Changes of variables with a factor `R s`, `R ≥ 1`, `s ≤ 1`, multiply the bound for the
right-hand side by at most `R`. -/
theorem IsNonnegSuper.rescale_mul (h : IsNonnegSuper lam Lam W u f e) (he : 0 ≤ e) (z₀ : ℝ × 𝔼 d)
    {R s : ℝ} (hR : 1 ≤ R) (hs : 0 < s) (hs1 : s ≤ 1) :
    IsNonnegSuper lam Lam (parabolicMap z₀ (R * s) ⁻¹' W) (fun z ↦ u (parabolicMap z₀ (R * s) z))
      (fun z ↦ (R * s) ^ 2 * f (parabolicMap z₀ (R * s) z)) (R * e) := by
  have hR0 : 0 < R := by linarith
  have h1 := (h.rescale z₀ (mul_pos hR0 hs) one_pos).mono_bound (e' := R * e) (by
    rw [inv_one, one_mul]
    gcongr
    calc (R * s) ^ (d / (d + 1) : ℝ) ≤ R ^ (d / (d + 1) : ℝ) := by
          gcongr
          exact mul_le_of_le_one_right hR0.le hs1
      _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR
          (div_le_one_of_le₀ (by linarith) (by positivity))
      _ = R := Real.rpow_one R)
  simpa only [inv_one, one_mul] using h1

/-- **Lower bound for the barrier.** If `σ τ = ρ² + 1`, the support of the barrier has passed the
ball of radius `ρ/R` at the times between `τ/R²` and `T/R²`. -/
private theorem le_expandingBarrier {r₀ ρ σ τ T R k : ℝ} (hσ : 0 ≤ σ) (hστ : σ * τ = ρ ^ 2 + 1)
    (hk : 0 ≤ k) {z : ℝ × 𝔼 d} (hz : z ∈ Icc (τ / R ^ 2) (T / R ^ 2) ×ˢ closedBall 0 (ρ / R)) :
    Real.exp (-k * (T / R ^ 2)) * (1 / R ^ 2) ^ 2 ≤ expandingBarrier (r₀ / R) σ k z := by
  have h1 : 1 / R ^ 2 ≤ (r₀ / R) ^ 2 + σ * z.1 - ‖z.2‖ ^ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz.2) 2
    have h3 : σ * (τ / R ^ 2) = (ρ / R) ^ 2 + 1 / R ^ 2 := by
      rw [← mul_div_assoc, hστ, div_pow, add_div]
    linarith [sq_nonneg (r₀ / R), mul_le_mul_of_nonneg_left hz.1.1 hσ]
  rw [expandingBarrier, neg_mul, neg_mul]
  gcongr
  · exact hz.1.2
  · exact h1.trans (le_max_left _ _)

/-- **Expansion of positivity.** Let `r₀, ρ > 0` and `0 < τ ≤ T`. If `u ≥ h` on the ball of radius
`r₀ s` at some time, then `u ≥ θh − Ce` on the ball of radius `ρ s` at the times between `τ s²` and
`T s²` later, provided that the equation holds on a ball of radius `R s` up to that time. -/
theorem exists_le_of_le_ball (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {r₀ ρ τ T : ℝ}
    (hr₀ : 0 < r₀) (hτ : 0 < τ) (hτT : τ ≤ T) :
    ∃ θ R C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 1 ≤ R ∧ 0 < C ∧ ∀ (W : Set (ℝ × 𝔼 d)) (u f : ℝ × (𝔼 d) → ℝ)
      (e h s t₀ : ℝ) (x₀ : 𝔼 d), 0 ≤ e → 0 ≤ h → 0 < s → s ≤ 1 → IsNonnegSuper lam Lam W u f e →
      (∀ y ∈ closedBall x₀ (r₀ * s), h ≤ u (t₀, y)) →
      ∀ t ∈ Icc (t₀ + τ * s ^ 2) (t₀ + T * s ^ 2), Icc t₀ t ×ˢ closedBall x₀ (R * s) ⊆ W →
        ∀ y ∈ closedBall x₀ (ρ * s), θ * h - C * e ≤ u (t, y) := by
  obtain ⟨C, hC, hspread⟩ := exists_spread_le (d := d) hd hl hlL
  have hT : 0 < T := hτ.trans_le hτT
  obtain ⟨σ, hστ⟩ : ∃ σ : ℝ, σ * τ = ρ ^ 2 + 1 := ⟨(ρ ^ 2 + 1) / τ, div_mul_cancel₀ _ hτ.ne'⟩
  have hσ0 : 0 < σ := pos_of_mul_pos_left (hστ ▸ by positivity) hτ.le
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 1 + r₀ ^ 2 + σ * T := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    have : 0 ≤ r₀ ^ 2 + σ * T := by positivity
    linarith
  have hR0 : 0 < R := by linarith
  have hRR : R ≤ R ^ 2 := le_self_pow₀ hR1 two_ne_zero
  obtain ⟨k, hk, hspr⟩ := hspread (r₀ / R) σ (by positivity) hσ0.le
  refine ⟨Real.exp (-k * (T / R ^ 2)) * (1 / R ^ 2) ^ 2, R, C * R, by positivity, ?_, hR1,
    by positivity, fun W u f e h s t₀ x₀ he hh hs hs1 hu hinit t ht hW y hy ↦ ?_⟩
  · refine (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 ?_)).trans
      (pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)))
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hk.le) (by positivity)
  have hRs : 0 < R * s := by positivity
  obtain ⟨t', ht'⟩ : ∃ t', t' = (t - t₀) / (R * s) ^ 2 := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : 𝔼 d, y' = (R * s)⁻¹ • (y - x₀) := ⟨_, rfl⟩
  have hback : parabolicMap (t₀, x₀) (R * s) (t', y') = (t, y) := by
    rw [ht', hy']
    exact parabolicMap_div_smul (t₀, x₀) (t, y) hRs.ne'
  have hyn : ‖y'‖ ≤ ρ / R := by
    rw [hy', norm_smul, norm_inv, Real.norm_of_nonneg hRs.le, inv_mul_le_iff₀ hRs]
    refine (mem_closedBall_iff_norm.1 hy).trans_eq ?_
    field_simp
  have hρR : ρ ≤ R := by nlinarith [mul_le_mul_of_nonneg_left hτT hσ0.le]
  have ht1 : τ / R ^ 2 ≤ t' := by
    rw [ht', mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [ht.1, pow_pos hR0 2]
  have ht2 : t' ≤ T / R ^ 2 := by
    rw [ht', mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [ht.2, pow_pos hR0 2]
  have hT1 : (r₀ / R) ^ 2 + σ * (T / R ^ 2) ≤ 1 := by
    rw [div_pow, ← mul_div_assoc, ← add_div, div_le_one (by positivity)]
    linarith
  have hsub : Icc 0 t' ×ˢ closedBall (0 : 𝔼 d) 1 ⊆ parabolicMap (t₀, x₀) (R * s) ⁻¹' W := by
    rw [← preimage_parabolicMap_Icc_prod_closedBall (t₀, x₀) hRs]
    refine preimage_mono (Eq.trans_subset ?_ hW)
    rw [ht', mul_div_cancel₀ _ (by positivity), mul_zero, add_zero, add_sub_cancel, smul_zero,
      add_zero, mul_one]
  have hv := (hu.rescale_mul he (t₀, x₀) hR1 hs hs1).mono hsub
  have h1 := hspr _ _ _ (R * e) h (le_trans (by positivity) ht1)
    (le_trans (by gcongr) hT1) (by positivity) hh hv (fun q hq ↦ by
    simp only [parabolicMap, mul_zero, add_zero]
    refine hinit _ ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hRs.le]
    refine (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hq) hRs.le).trans_eq ?_
    field_simp) t' ⟨le_trans (by positivity) ht1, le_rfl⟩ y'
    (mem_closedBall_zero_iff.2 (hyn.trans (div_le_one_of_le₀ hρR hR0.le)))
  rw [hback] at h1
  have h2 := mul_le_mul_of_nonneg_left (le_expandingBarrier (r₀ := r₀) (z := (t', y')) hσ0.le hστ
    hk.le ⟨⟨ht1, ht2⟩, mem_closedBall_zero_iff.2 hyn⟩) hh
  linarith

/-! ### The estimate after a cylinder -/

/-- **Large values on most of a cylinder**, for cylinders of any size `s ≤ 1`. If `u > 4h` in
`(t₀ − s², t₀] × B_{s/2}(x₀)` outside a set of measure `c s^{d+2}`, then `u ≥ h` on
`B̄_{s/4}(x₀)` at the time `t₀ − 3s²/4`. -/
private theorem exists_le_of_measure_le_rescaled (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ (W : Set (ℝ × 𝔼 d)) (u f : ℝ × (𝔼 d) → ℝ) (e h s t₀ : ℝ)
      (x₀ : 𝔼 d), 0 < h → 0 < s → s ≤ 1 → 0 ≤ e → e ≤ ε * h → IsNonnegSuper lam Lam W u f e →
      Icc (t₀ - s ^ 2) (t₀ - 3 / 4 * s ^ 2) ×ˢ closedBall x₀ (s / 2) ⊆ W →
      volume {z | z ∈ Ioc (t₀ - s ^ 2) t₀ ×ˢ ball x₀ (s / 2) ∧ u z ≤ 4 * h} ≤
        ENNReal.ofReal (c * s ^ (d + 2)) →
      ∀ y ∈ closedBall x₀ (1 / 4 * s), h ≤ u (t₀ - 3 / 4 * s ^ 2, y) := by
  obtain ⟨c, ε, hc, hε, hmeas⟩ := exists_le_of_measure_le (d := d) hd hl hlL
  refine ⟨c / 2 ^ (d + 2), ε, by positivity, hε,
    fun W u f e h s t₀ x₀ hh hs hs1 he heh hu hW hmeas' y hy ↦ ?_⟩
  have hs2 : 0 < s / 2 := by positivity
  have ht : t₀ - s ^ 2 + (s / 2) ^ 2 = t₀ - 3 / 4 * s ^ 2 := by ring
  have hsub : Icc (0 : ℝ) 1 ×ˢ closedBall (0 : 𝔼 d) 1 ⊆
      parabolicMap (t₀ - s ^ 2, x₀) (s / 2) ⁻¹' W := by
    rw [← preimage_parabolicMap_Icc_prod_closedBall (t₀ - s ^ 2, x₀) hs2]
    simp only [mul_zero, add_zero, smul_zero, mul_one, ht]
    exact preimage_mono hW
  have h1 := hmeas _ _ (((hu.rescale (t₀ - s ^ 2, x₀) hs2 hh).mono hsub).mono_bound (by
    rw [inv_mul_le_iff₀ hh, mul_comm h]
    exact (mul_le_of_le_one_left he
      (Real.rpow_le_one hs2.le (by linarith) (by positivity))).trans heh)) (by
    have h2 : {z | z ∈ Ioc (0 : ℝ) 1 ×ˢ ball (0 : 𝔼 d) 1 ∧
        h⁻¹ * u (parabolicMap (t₀ - s ^ 2, x₀) (s / 2) z) ≤ 4} ⊆
        parabolicMap (t₀ - s ^ 2, x₀) (s / 2) ⁻¹'
          {z | z ∈ Ioc (t₀ - s ^ 2) t₀ ×ˢ ball x₀ (s / 2) ∧ u z ≤ 4 * h} := by
      rintro q ⟨hq1, hq2⟩
      rw [← preimage_parabolicMap_Ioc_prod_ball (t₀ - s ^ 2, x₀) hs2] at hq1
      simp only [mul_zero, add_zero, smul_zero, mul_one, ht] at hq1
      exact ⟨Set.prod_mono (Ioc_subset_Ioc_right (by linarith [sq_nonneg s])) subset_rfl hq1,
        by rwa [inv_mul_le_iff₀ hh, mul_comm] at hq2⟩
    refine (measure_mono h2).trans ?_
    rw [volume_preimage_parabolicMap _ hs2]
    refine (mul_le_mul_right hmeas' _).trans_eq ?_
    have h3 : (s / 2) ^ (-(d + 2 : ℝ)) = ((s / 2) ^ (d + 2))⁻¹ := by
      rw [Real.rpow_neg hs2.le]
      exact_mod_cast congrArg (·⁻¹) (Real.rpow_natCast (s / 2) (d + 2))
    rw [← ENNReal.ofReal_mul (by positivity), h3, div_pow]
    congr 1
    field_simp) ((s / 2)⁻¹ • (y - x₀)) (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs2.le,
        inv_mul_le_iff₀ hs2]
      exact (mem_closedBall_iff_norm.1 hy).trans_eq (by ring))
  have h4 : parabolicMap (t₀ - s ^ 2, x₀) (s / 2) (1, (s / 2)⁻¹ • (y - x₀)) =
      (t₀ - 3 / 4 * s ^ 2, y) := by
    simp [parabolicMap, smul_smul, hs.ne', ← ht]
  rwa [h4, le_inv_mul_iff₀ hh, mul_one] at h1

/-- **From measure to a lower bound at later times.** There is `μ₀ > 0` such that for all `ρ, T`
there are `M, ε₀, R` with the following property. If `u > M h` in the cylinder
`(t₀ − s², t₀] × B_{s/2}(x₀)` outside a set of measure `μ₀ s^{d+2}`, then `u ≥ h` in the cylinder
`[t₀, t₀ + T s²] × B̄_{ρs}(x₀)` directly after it. The equation is required on a ball of radius
`R s` up to the time of the lower bound. -/
theorem exists_le_forward_of_measure_le (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ ρ T : ℝ, 0 ≤ T → ∃ M ε₀ R : ℝ, 1 < M ∧ 0 < ε₀ ∧ 1 ≤ R ∧
      ∀ (W : Set (ℝ × 𝔼 d)) (u f : ℝ × (𝔼 d) → ℝ) (e h s t₀ : ℝ) (x₀ : 𝔼 d), 0 ≤ e → 0 < h →
      0 < s → s ≤ 1 → e ≤ ε₀ * h → IsNonnegSuper lam Lam W u f e →
      volume {z | z ∈ Ioc (t₀ - s ^ 2) t₀ ×ˢ ball x₀ (s / 2) ∧ u z ≤ M * h} ≤
        ENNReal.ofReal (μ₀ * s ^ (d + 2)) →
      ∀ t ∈ Icc t₀ (t₀ + T * s ^ 2), Icc (t₀ - s ^ 2) t ×ˢ closedBall x₀ (R * s) ⊆ W →
        ∀ y ∈ closedBall x₀ (ρ * s), h ≤ u (t, y) := by
  obtain ⟨μ₀, ε₁, hμ₀, hε₁, hmeas⟩ := exists_le_of_measure_le_rescaled (d := d) hd hl hlL
  refine ⟨μ₀, hμ₀, fun ρ T hT ↦ ?_⟩
  obtain ⟨θ, R, C, hθ, hθ1, hR, hC, hprop⟩ := exists_le_of_le_ball (d := d) hd hl hlL
    (r₀ := 1 / 4) (ρ := ρ) (τ := 3 / 4) (T := T + 3 / 4) (by norm_num) (by norm_num) (by linarith)
  have hM : 8 ≤ 8 / θ := by rw [le_div_iff₀ hθ]; linarith
  refine ⟨8 / θ, min ε₁ (1 / C), R, by linarith, by positivity, hR,
    fun W u f e h s t₀ x₀ he hh hs hs1 heh hu hmeas' t ht hW y hy ↦ ?_⟩
  have hs2' : 0 < s ^ 2 := by positivity
  have hsR : s ≤ R * s := le_mul_of_one_le_left hs.le hR
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 / θ * h := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  have hLh : h ≤ L := by
    rw [hL]
    refine le_mul_of_one_le_left hh.le ?_
    rw [le_div_iff₀ hθ]
    linarith
  -- the lower bound on a small ball at the time `t₀ − 3s²/4`, and its expansion
  have h2 := hmeas W u f e L s t₀ x₀ hL0 hs hs1 he
    (heh.trans (mul_le_mul (min_le_left _ _) hLh hh.le hε₁.le)) hu
    ((Set.prod_mono (Icc_subset_Icc le_rfl (by linarith [ht.1]))
      (closedBall_subset_closedBall (by linarith))).trans hW)
    (by rwa [hL, show 4 * (2 / θ * h) = 8 / θ * h by ring])
  have h3 := hprop W u f e L s (t₀ - 3 / 4 * s ^ 2) x₀ he hL0.le hs hs1 hu h2 t
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
    (fun q hq ↦ hW ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩) y hy
  have h4 : θ * L = 2 * h := by rw [hL]; field_simp
  have h5 : C * e ≤ h := by
    have h6 := heh.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
    rwa [one_div_mul_eq_div, le_div_iff₀' hC] at h6
  linarith

end EllipticRegularity.Parabolic
