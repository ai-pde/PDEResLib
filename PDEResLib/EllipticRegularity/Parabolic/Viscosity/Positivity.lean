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

/-- The norm of the right-hand side after a parabolic change of variables. -/
theorem eLpNorm_comp_parabolicMap (z₀ : ℝ × 𝔼 d) {r : ℝ} (hr : 0 < r)
    (hf : AEStronglyMeasurable f (volume.restrict W)) :
    eLpNorm (fun z ↦ r ^ 2 * f (parabolicMap z₀ r z)) (d + 1 : ℕ)
      (volume.restrict (parabolicMap z₀ r ⁻¹' W)) =
      ENNReal.ofReal (r ^ (d / (d + 1) : ℝ)) * eLpNorm f (d + 1 : ℕ) (volume.restrict W) := by
  have he := measurableEmbedding_parabolicMap z₀ hr
  have h1 : Measure.map (parabolicMap z₀ r) volume =
      ENNReal.ofReal (r ^ (-(d + 2 : ℝ))) • volume := (parabolic d).map_measure z₀ r hr
  have h2 : eLpNorm (fun z ↦ f (parabolicMap z₀ r z)) (d + 1 : ℕ)
      (volume.restrict (parabolicMap z₀ r ⁻¹' W)) =
      ENNReal.ofReal (r ^ (-(d + 2 : ℝ))) ^ (1 / (d + 1 : ℝ)) *
        eLpNorm f (d + 1 : ℕ) (volume.restrict W) := by
    have h3 := he.eLpNorm_map_measure (g := f) (p := (d + 1 : ℕ))
      (μ := volume.restrict (parabolicMap z₀ r ⁻¹' W))
    rw [← he.restrict_map, h1, Measure.restrict_smul,
      eLpNorm_smul_measure_of_ne_top (ENNReal.natCast_ne_top _)] at h3
    swap
    · exact hf
    rw [Function.comp_def] at h3
    rw [← h3, smul_eq_mul]
    congr 2
    rw [one_div, one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast
    rfl
  change eLpNorm ((r ^ 2) • fun z ↦ f (parabolicMap z₀ r z)) _ _ = _
  rw [eLpNorm_const_smul, h2, Real.eNorm_of_nonneg (by positivity), ← mul_assoc,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← Real.rpow_mul hr.le, ← Real.rpow_natCast, ← Real.rpow_add hr]
  congr 1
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
    have hf : AEStronglyMeasurable f (volume.restrict W) :=
      aestronglyMeasurable_of_eLpNorm_ne_top fun h1 ↦ by
        have h2 := h.norm_le
        rw [h1] at h2
        exact ENNReal.ofReal_ne_top (top_le_iff.1 h2)
    rw [eLpNorm_const_smul, eLpNorm_comp_parabolicMap z₀ hr hf,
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
  have h0 : (fun y : 𝔼 d ↦ ‖y‖ ^ 2) = fun y ↦ 0 + (0 : (𝔼 d) →L[ℝ] ℝ) (y - 0) +
      innerSL ℝ (y - 0) (y - 0) := by
    funext y
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    simp
  ext i j
  rw [h0, hessian_quadratic]
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ +
    ⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫ = _
  rcases eq_or_ne i j with rfl | hij
  · simp
    norm_num
  · rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp [hij, hij.symm]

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
  set B : ℝ := 8 * (d * Lam) + 4 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨(1 / (2 * C * B)) ^ (d + 1), 1 / (2 * C), by positivity, by positivity,
    fun u f hu hmeas y hy ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hy1 : ‖y‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hy
  set φ : ℝ × (𝔼 d) → ℝ := fun q ↦ -4 * q.1 * (1 - ‖q.2‖ ^ 2) with hφ
  have hφc : ContDiff ℝ 2 φ :=
    (contDiff_const.mul contDiff_fst).mul (contDiff_const.sub (contDiff_snd.norm_sq ℝ))
  have hsub : Ioc (0 : ℝ) 1 ×ˢ ball (0 : 𝔼 d) 1 ⊆ Icc 0 1 ×ˢ closedBall 0 1 :=
    Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall
  have hw : IsParabolicPucciSuper lam Lam (fun z ↦ f z + B) (Ioc 0 1 ×ˢ ball 0 1)
      fun z ↦ u z + φ z :=
    (IsParabolicPucciSuper.add_contDiff hl hlL (hu.mono hsub).super
      fun z _ ↦ hφc.contDiffAt).mono_rhs fun z hz ↦ by
      have := pucciPlus_sub_timeDeriv_le hlL hl hz
      simp only [hφ]
      linarith
  have key := habp 0 1 (fun z ↦ u z + φ z) (fun z ↦ f z + B) hw
    (hu.super.1.add hφc.continuous.continuousOn) (hu.continuousOn_rhs.add continuousOn_const)
    (fun y hy ↦ by simpa [hφ] using hu.nonneg (0, y) ⟨⟨le_rfl, zero_le_one⟩, hy⟩)
    (fun s hs y hy ↦ by
      have := hu.nonneg (s, y) ⟨hs, sphere_subset_closedBall hy⟩
      rw [mem_sphere_zero_iff_norm] at hy
      simpa [hφ, hy] using this)
    (1, y) ⟨⟨zero_le_one, le_rfl⟩, closedBall_subset_closedBall (by norm_num) hy⟩
  set K := parabolicContact 0 1 fun z ↦ u z + φ z with hK
  have hKs : K ⊆ Ioc (0 : ℝ) 1 ×ˢ ball (0 : 𝔼 d) 1 := fun z hz ↦ hz.1
  -- the left side is at least `2`
  have hlhs : ENNReal.ofReal 2 ≤ ENNReal.ofReal (max (-(u (1, y) + φ (1, y))) 0) := by
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_left _ _))
    simp only [hφ]
    nlinarith [norm_nonneg y]
  -- the contact set is small
  have hKv : volume K ≤ ENNReal.ofReal ((1 / (2 * C * B)) ^ (d + 1)) := by
    suffices hK4 : K ⊆ {z | z ∈ Ioc (0 : ℝ) 1 ×ˢ ball (0 : 𝔼 d) 1 ∧ u z ≤ 4} from
      (measure_mono hK4).trans hmeas
    refine fun z hz ↦ ⟨hKs hz, ?_⟩
    have h1 : u z + φ z < 0 := hz.2.1
    have h2 := (hKs hz).1
    have h3 := mem_ball_zero_iff.1 (hKs hz).2
    have h4 : z.1 * (1 - ‖z.2‖ ^ 2) ≤ 1 * 1 := by
      refine mul_le_mul h2.2 (by linarith [sq_nonneg ‖z.2‖]) ?_ zero_le_one
      nlinarith [norm_nonneg z.2]
    simp only [hφ] at h1
    linarith
  have hKv' : volume K ^ (1 / (d + 1 : ℝ)) ≤ ENNReal.ofReal (1 / (2 * C * B)) := by
    refine (ENNReal.rpow_le_rpow hKv (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    rw [mul_one_div_cancel (by positivity), Real.rpow_one]
  have hfm : AEStronglyMeasurable f (volume.restrict K) :=
    ((hu.continuousOn_rhs.mono hsub).aestronglyMeasurable
      (measurableSet_Ioc.prod measurableSet_ball)).mono_measure (Measure.restrict_mono_set _ hKs)
  have hrhs : eLpNorm (fun q ↦ max (f q + B) 0) (d + 1 : ℕ) (volume.restrict K) ≤
      ENNReal.ofReal (1 / (2 * C)) + ENNReal.ofReal B * ENNReal.ofReal (1 / (2 * C * B)) := by
    calc eLpNorm (fun q ↦ max (f q + B) 0) (d + 1 : ℕ) (volume.restrict K)
        ≤ eLpNorm ((fun q ↦ ‖f q‖) + fun _ ↦ B) (d + 1 : ℕ) (volume.restrict K) := by
          have hmax : Continuous fun y : ℝ ↦ max y 0 := continuous_id.max continuous_const
          refine eLpNorm_mono (hmax.comp_aestronglyMeasurable
            (hfm.add aestronglyMeasurable_const)) fun q ↦ ?_
          rw [Real.norm_of_nonneg (le_max_right _ _), Pi.add_apply,
            Real.norm_of_nonneg (by positivity)]
          exact max_le (by linarith [Real.le_norm_self (f q)]) (by positivity)
      _ ≤ eLpNorm (fun q ↦ ‖f q‖) (d + 1 : ℕ) (volume.restrict K) +
            eLpNorm (fun _ ↦ B) (d + 1 : ℕ) (volume.restrict K) :=
          eLpNorm_add_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le d))
      _ ≤ _ := by
          rw [eLpNorm_norm f hfm, eLpNorm_const' _ (by exact_mod_cast d.succ_ne_zero)
            (ENNReal.natCast_ne_top _), Measure.restrict_apply .univ, univ_inter,
            Real.eNorm_of_nonneg hB0.le, ENNReal.toReal_natCast]
          push_cast
          gcongr
          have h1 := (hu.mono (hKs.trans hsub)).norm_le
          push_cast at h1
          exact h1
  have h1 := hlhs.trans (key.trans (mul_le_mul_right hrhs _))
  rw [← ENNReal.ofReal_mul hB0.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : C * (1 / (2 * C) + B * (1 / (2 * C * B))) = 1 := by field_simp; norm_num
  linarith

/-! ### Expansion of positivity -/

/-- The Hessian of `(c − |x|²)²`. -/
theorem hessian_sq_sub_norm_sq (c : ℝ) (x : 𝔼 d) :
    hessian (fun y ↦ (c - ‖y‖ ^ 2) ^ 2) x =
      (8 : ℝ) • Matrix.vecMulVec (fun k ↦ x k) (fun k ↦ x k) -
        (4 * (c - ‖x‖ ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h0 : ∀ y : 𝔼 d, HasFDerivAt (fun y : 𝔼 d ↦ c - ‖y‖ ^ 2) (-(2 • innerSL ℝ y)) y := fun y ↦
    ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_sub c
  ext i j
  simp only [hessian]
  set e := EuclideanSpace.single j (1 : ℝ)
  have h1 : (fun y ↦ fderiv ℝ (fun y : 𝔼 d ↦ (c - ‖y‖ ^ 2) ^ 2) y e) =
      fun y ↦ (c - ‖y‖ ^ 2) * (-4 * innerSL ℝ e y) := by
    funext y
    rw [((h0 y).pow 2).fderiv]
    simp [real_inner_comm]
    ring
  have h2 : HasFDerivAt (fun y : 𝔼 d ↦ (c - ‖y‖ ^ 2) * (-4 * innerSL ℝ e y)) _ x :=
    (h0 x).mul (((innerSL ℝ e).hasFDerivAt).const_mul (-4))
  rw [h1, h2.fderiv]
  simp [e, Matrix.vecMulVec_apply, Matrix.one_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]
  split_ifs <;> ring

/-- The barrier `e^{−kt} (r₀² + σt − |x|²)₊²`, supported in an expanding ball. -/
def expandingBarrier (r₀ σ k : ℝ) (z : ℝ × 𝔼 d) : ℝ :=
  Real.exp (-k * z.1) * max (r₀ ^ 2 + σ * z.1 - ‖z.2‖ ^ 2) 0 ^ 2

/-- The barrier is continuous. -/
theorem continuous_expandingBarrier (r₀ σ k : ℝ) :
    Continuous (expandingBarrier r₀ σ k : ℝ × (𝔼 d) → ℝ) := by
  have h1 : Continuous fun z : ℝ × 𝔼 d ↦ r₀ ^ 2 + σ * z.1 - ‖z.2‖ ^ 2 := by fun_prop
  have h2 : Continuous fun z : ℝ × 𝔼 d ↦ Real.exp (-k * z.1) := by fun_prop
  exact h2.mul ((h1.max continuous_const).pow 2)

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
  set g : ℝ × (𝔼 d) → ℝ := fun z ↦ r₀ ^ 2 + σ * z.1 - ‖z.2‖ ^ 2 with hg
  have hgc : Continuous g := by fun_prop
  rcases le_or_gt (g z) 0 with h0 | h0
  · -- the barrier vanishes at `z`
    refine hu.2 z hz φ hφ ?_ (hle.mono fun y hy hyt ↦ (hy hyt).trans ?_)
    · rw [← he]
      simp only [hg] at h0
      simp [expandingBarrier, max_eq_right h0]
    · linarith [mul_nonneg hh (expandingBarrier_nonneg r₀ σ k y)]
  -- the barrier is smooth near `z`
  set ψ : ℝ × (𝔼 d) → ℝ := fun q ↦
    Real.exp (-k * q.1) * (r₀ ^ 2 + σ * q.1 - ‖q.2‖ ^ 2) ^ 2 with hψ
  have hψc : ContDiff ℝ 2 ψ := by
    have h1 : ContDiff ℝ 2 fun q : ℝ × 𝔼 d ↦ r₀ ^ 2 + σ * q.1 - ‖q.2‖ ^ 2 :=
      (contDiff_const.add (contDiff_const.mul contDiff_fst)).sub (contDiff_snd.norm_sq ℝ)
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul (h1.pow 2)
  have hψh : ContDiffAt ℝ 2 (fun q ↦ h * ψ q + 0) z :=
    ((contDiff_const.mul hψc).add contDiff_const).contDiffAt
  have h1 := hu.2 z hz (fun q ↦ φ q + (h * ψ q + 0)) (hφ.add hψh) (by
    rw [← he]
    simp only [hg] at h0
    simp only [hψ, expandingBarrier, max_eq_left h0.le]
    ring) (by
    filter_upwards [hle, hgc.continuousAt.eventually (lt_mem_nhds h0)] with y hy hy0 hyt
    have := hy hyt
    simp only [hg] at hy0
    simp only [expandingBarrier, max_eq_left hy0.le] at this
    simp only [hψ]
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
  set k := (8 * lam + 4 * (d * Lam) + 2 * σ) ^ 2 / (32 * lam * r₀ ^ 2) with hk
  have hsub : Ioc 0 T ×ˢ ball (0 : 𝔼 d) 1 ⊆ Icc 0 T ×ˢ closedBall 0 1 :=
    Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall
  have hw := sub_spread hl hlL hr₀ hσ hk hh (hu.super.mono hsub) fun z hz ↦ hz.1.1.le
  have hr1 : r₀ ^ 2 ≤ 1 := by nlinarith [mul_nonneg hσ hT]
  have key := habp 0 T _ f hw (hu.super.1.sub
    (continuous_const.mul (continuous_expandingBarrier r₀ σ k)).continuousOn)
    hu.continuousOn_rhs (fun y hy ↦ by
    simp only [expandingBarrier, mul_zero, Real.exp_zero, one_mul, add_zero, sub_nonneg]
    rcases le_or_gt ‖y‖ r₀ with h1 | h1
    · refine le_trans ?_ (hinit y (mem_closedBall_zero_iff.2 h1))
      have h2 : max (r₀ ^ 2 - ‖y‖ ^ 2) 0 ≤ 1 :=
        max_le (by linarith [sq_nonneg ‖y‖]) zero_le_one
      exact mul_le_of_le_one_right hh (pow_le_one₀ (le_max_right _ _) h2)
    · rw [max_eq_right (by nlinarith), zero_pow two_ne_zero, mul_zero]
      exact hu.nonneg _ ⟨⟨le_rfl, hT⟩, hy⟩) (fun s hs y hy ↦ by
    have h1 : σ * s ≤ σ * T := by gcongr; exact hs.2
    rw [expandingBarrier, mem_sphere_zero_iff_norm.1 hy, max_eq_right (by linarith),
      zero_pow two_ne_zero, mul_zero, mul_zero, sub_zero]
    exact hu.nonneg _ ⟨hs, sphere_subset_closedBall hy⟩) (t, y) ⟨ht, hy⟩
  have h1 : eLpNorm (fun q ↦ max (f q) 0) (d + 1 : ℕ) (volume.restrict
      (parabolicContact 0 T fun z ↦ u z - h * expandingBarrier r₀ σ k z)) ≤
      ENNReal.ofReal e := by
    set K := parabolicContact 0 T fun z ↦ u z - h * expandingBarrier r₀ σ k z
    have hK : K ⊆ Ioc 0 T ×ˢ ball (0 : 𝔼 d) 1 := fun z hz ↦ hz.1
    have hfm : AEStronglyMeasurable f (volume.restrict K) :=
      ((hu.continuousOn_rhs.mono hsub).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_ball)).mono_measure (Measure.restrict_mono_set _ hK)
    have hmax : Continuous fun y : ℝ ↦ max y 0 := continuous_id.max continuous_const
    refine (eLpNorm_mono (hmax.comp_aestronglyMeasurable hfm) fun q ↦ ?_).trans
      (hu.mono (hK.trans hsub)).norm_le
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (Real.le_norm_self _) (norm_nonneg _)
  have h2 := key.trans (mul_le_mul_right h1 _)
  rw [← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 := (le_max_left _ _).trans h2
  linarith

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
  set σ : ℝ := (ρ ^ 2 + 1) / τ with hσ
  have hσ0 : 0 < σ := by positivity
  have hστ : σ * τ = ρ ^ 2 + 1 := div_mul_cancel₀ _ hτ.ne'
  set R : ℝ := 1 + r₀ ^ 2 + σ * T with hR
  have hR1 : 1 ≤ R := by
    have : 0 ≤ r₀ ^ 2 + σ * T := by positivity
    linarith
  have hR0 : 0 < R := by linarith
  have hRR : R ≤ R ^ 2 := by nlinarith
  obtain ⟨k, hk, hspr⟩ := hspread (r₀ / R) σ (by positivity) hσ0.le
  have hT1 : (r₀ / R) ^ 2 + σ * (T / R ^ 2) ≤ 1 := by
    rw [div_pow, ← mul_div_assoc, ← add_div, div_le_one (by positivity)]
    linarith
  have hθ1 : Real.exp (-k * (T / R ^ 2)) ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ k * (T / R ^ 2) := by positivity
    linarith
  refine ⟨Real.exp (-k * (T / R ^ 2)) * (1 / R ^ 2) ^ 2, R, C * R, by positivity, ?_, hR1,
    by positivity, fun W u f e h s t₀ x₀ he hh hs hs1 hu hinit t ht hW y hy ↦ ?_⟩
  · have h1 : (1 / R ^ 2) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hθ1 h1 (by positivity) zero_le_one
      _ = 1 := mul_one 1
  have hRs : 0 < R * s := by positivity
  set F := parabolicMap (t₀, x₀) (R * s) with hF
  have hsub : Icc 0 ((t - t₀) / (R * s) ^ 2) ×ˢ closedBall (0 : 𝔼 d) 1 ⊆ F ⁻¹' W :=
      fun q hq ↦ hW (by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := hq.1.1
      simp only [hF, parabolicMap]
      have : 0 ≤ (R * s) ^ 2 * q.1 := by positivity
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hq.1.2 (by positivity : 0 ≤ (R * s) ^ 2)
      rw [mul_div_cancel₀ _ (by positivity)] at h1
      simp only [hF, parabolicMap]
      linarith
    · simp only [hF, parabolicMap, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      rw [norm_smul, Real.norm_of_nonneg hRs.le]
      exact mul_le_of_le_one_right hRs.le (mem_closedBall_zero_iff.1 hq.2))
  have hexp : (R * s) ^ (d / (d + 1) : ℝ) ≤ R := by
    rw [Real.mul_rpow hR0.le hs.le]
    have h1 : (d / (d + 1) : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc R ^ (d / (d + 1) : ℝ) * s ^ (d / (d + 1) : ℝ) ≤ R ^ (1 : ℝ) * 1 := by
          refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hR1 h1)
            (Real.rpow_le_one hs.le hs1 (by positivity)) (by positivity) (by positivity)
      _ = R := by rw [Real.rpow_one, mul_one]
  have hv := ((hu.rescale (t₀, x₀) hRs one_pos).mono hsub).mono_bound
    (e' := R * e) (by rw [inv_one, one_mul]; gcongr)
  simp only [inv_one, one_mul] at hv
  have hback : ∀ (t : ℝ) (y : 𝔼 d),
      F ((t - t₀) / (R * s) ^ 2, (R * s)⁻¹ • (y - x₀)) = (t, y) := fun t y ↦ by
    simp only [hF, parabolicMap]
    ext1
    · simp only
      field_simp
      ring
    · simp only [smul_smul, mul_inv_cancel₀ hRs.ne', one_smul]
      abel
  have hyn : ‖(R * s)⁻¹ • (y - x₀)‖ ≤ ρ / R := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hRs.le, inv_mul_le_iff₀ hRs, ← dist_eq_norm]
    refine (mem_closedBall.1 hy).trans_eq ?_
    field_simp
  have hρ0 : 0 ≤ ρ := by
    have := dist_nonneg.trans (mem_closedBall.1 hy)
    exact nonneg_of_mul_nonneg_left this hs
  have hρR : ρ ≤ R := by nlinarith [mul_le_mul_of_nonneg_left hτT hσ0.le]
  have ht1 : τ / R ^ 2 ≤ (t - t₀) / (R * s) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : τ * s ^ 2 ≤ t - t₀ := by linarith [ht.1]
    calc τ * (R * s) ^ 2 = τ * s ^ 2 * R ^ 2 := by ring
      _ ≤ _ := by gcongr
  have ht2 : (t - t₀) / (R * s) ^ 2 ≤ T / R ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : t - t₀ ≤ T * s ^ 2 := by linarith [ht.2]
    calc (t - t₀) * R ^ 2 ≤ T * s ^ 2 * R ^ 2 := by gcongr
      _ = _ := by ring
  have h1 := hspr _ _ _ (R * e) h (le_trans (by positivity) ht1)
    (le_trans (by gcongr) hT1) (by positivity) hh hv (fun q hq ↦ by
    have h2 : F (0, q) = (t₀, x₀ + (R * s) • q) := by simp [hF, parabolicMap]
    change h ≤ u (F (0, q))
    rw [h2]
    refine hinit _ ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hRs.le]
    calc R * s * ‖q‖ ≤ R * s * (r₀ / R) := by
          gcongr
          exact mem_closedBall_zero_iff.1 hq
      _ = r₀ * s := by field_simp) ((t - t₀) / (R * s) ^ 2)
    ⟨le_trans (by positivity) ht1, le_rfl⟩ ((R * s)⁻¹ • (y - x₀))
    (mem_closedBall_zero_iff.2 (hyn.trans (div_le_one_of_le₀ hρR hR0.le)))
  change _ ≤ u (F _) at h1
  rw [hback] at h1
  refine le_trans ?_ h1
  have h2 : 1 / R ^ 2 ≤ (r₀ / R) ^ 2 + σ * ((t - t₀) / (R * s) ^ 2) -
      ‖(R * s)⁻¹ • (y - x₀)‖ ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left ht1 hσ0.le
    have h4 := pow_le_pow_left₀ (norm_nonneg _) hyn 2
    have h5 : σ * (τ / R ^ 2) = (ρ / R) ^ 2 + 1 / R ^ 2 := by
      rw [← mul_div_assoc, hστ, div_pow, add_div]
    nlinarith [sq_nonneg (r₀ / R)]
  have h3 : Real.exp (-k * (T / R ^ 2)) ≤ Real.exp (-k * ((t - t₀) / (R * s) ^ 2)) := by
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
    gcongr
  have h4 : Real.exp (-k * (T / R ^ 2)) * (1 / R ^ 2) ^ 2 * h ≤
      h * expandingBarrier (r₀ / R) σ k ((t - t₀) / (R * s) ^ 2, (R * s)⁻¹ • (y - x₀)) := by
    rw [mul_comm, expandingBarrier]
    gcongr
    exact h2.trans (le_max_left _ _)
  linarith

/-! ### The estimate after a cylinder -/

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
  obtain ⟨c, ε₁, hc, hε₁, hmeas⟩ := exists_le_of_measure_le (d := d) hd hl hlL
  refine ⟨c / 2 ^ (d + 2), by positivity, fun ρ T hT ↦ ?_⟩
  obtain ⟨θ, R, C, hθ, hθ1, hR, hC, hprop⟩ := exists_le_of_le_ball (d := d) hd hl hlL
    (r₀ := 1 / 4) (ρ := ρ) (τ := 3 / 4) (T := T + 3 / 4) (by norm_num) (by norm_num) (by linarith)
  have hM : 8 ≤ 8 / θ := by rw [le_div_iff₀ hθ]; linarith
  refine ⟨8 / θ, min ε₁ (1 / C), R, by linarith, by positivity, hR,
    fun W u f e h s t₀ x₀ he hh hs hs1 heh hu hmeas' t ht hW y hy ↦ ?_⟩
  have hs2 : 0 < s / 2 := by positivity
  have hs2' : 0 < s ^ 2 := by positivity
  set L : ℝ := 8 / θ * h / 4 with hL
  have hL0 : 0 < L := by positivity
  have hLh : h ≤ L := by
    have := mul_le_mul_of_nonneg_right hM hh.le
    rw [hL]
    linarith
  set F := parabolicMap (t₀ - s ^ 2, x₀) (s / 2) with hF
  have hFW : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : 𝔼 d) 1, F q ∈
      Icc (t₀ - s ^ 2) (t₀ - 3 / 4 * s ^ 2) ×ˢ closedBall x₀ (s / 2) := fun q hq ↦ by
    have h1 : 0 ≤ (s / 2) ^ 2 * q.1 := mul_nonneg (by positivity) hq.1.1
    have h2 : (s / 2) ^ 2 * q.1 ≤ (s / 2) ^ 2 * 1 := by gcongr; exact hq.1.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [hF, parabolicMap]
      linarith
    · simp only [hF, parabolicMap]
      linarith
    · simp only [hF, parabolicMap, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      rw [norm_smul, Real.norm_of_nonneg hs2.le]
      exact mul_le_of_le_one_right hs2.le (mem_closedBall_zero_iff.1 hq.2)
  have hTs : 0 ≤ T * s ^ 2 := by positivity
  have hsub : Icc (0 : ℝ) 1 ×ˢ closedBall (0 : 𝔼 d) 1 ⊆ F ⁻¹' W := fun q hq ↦ hW <| by
    refine Set.prod_mono (Icc_subset_Icc le_rfl (by linarith [ht.1]))
      (closedBall_subset_closedBall ?_)
      (hFW q hq)
    nlinarith
  -- the lower bound on a small ball at the time `t₀ − 3s²/4`
  have hv := ((hu.rescale (t₀ - s ^ 2, x₀) hs2 hL0).mono hsub).mono_bound (e' := ε₁) (by
    have h1 : (s / 2) ^ (d / (d + 1) : ℝ) ≤ 1 :=
      Real.rpow_le_one hs2.le (by linarith) (by positivity)
    rw [inv_mul_le_iff₀ hL0]
    calc (s / 2) ^ (d / (d + 1) : ℝ) * e ≤ 1 * (ε₁ * h) := by
          gcongr
          exact heh.trans (by gcongr; exact min_le_left _ _)
      _ ≤ L * ε₁ := by nlinarith)
  have h1 := hmeas _ _ hv (by
    have h2 : {z | z ∈ Ioc (0 : ℝ) 1 ×ˢ ball (0 : 𝔼 d) 1 ∧ L⁻¹ * u (F z) ≤ 4} ⊆
        F ⁻¹' {z | z ∈ Ioc (t₀ - s ^ 2) t₀ ×ˢ ball x₀ (s / 2) ∧ u z ≤ 8 / θ * h} := by
      rintro q ⟨⟨hq1, hq2⟩, hq3⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [hF, parabolicMap]
        have := mul_pos (by positivity : 0 < (s / 2) ^ 2) hq1.1
        linarith
      · have := (hFW q ⟨⟨hq1.1.le, hq1.2⟩, ball_subset_closedBall hq2⟩).1.2
        linarith
      · simp only [hF, parabolicMap, mem_ball, dist_eq_norm, add_sub_cancel_left]
        rw [norm_smul, Real.norm_of_nonneg hs2.le]
        exact mul_lt_of_lt_one_right hs2 (mem_ball_zero_iff.1 hq2)
      · rw [inv_mul_le_iff₀ hL0] at hq3
        rw [hL] at hq3
        linarith
    refine (measure_mono h2).trans ?_
    rw [volume_preimage_parabolicMap _ hs2]
    refine (mul_le_mul_right hmeas' _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h3 : (s / 2) ^ (-(d + 2 : ℝ)) = ((s / 2) ^ (d + 2))⁻¹ := by
      rw [Real.rpow_neg hs2.le]
      congr 1
      exact_mod_cast Real.rpow_natCast (s / 2) (d + 2)
    rw [h3, div_pow]
    field_simp)
  have h2 : ∀ q ∈ closedBall x₀ (1 / 4 * s), L ≤ u (t₀ - 3 / 4 * s ^ 2, q) := fun q hq ↦ by
    have h3 := h1 ((s / 2)⁻¹ • (q - x₀)) (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs2.le,
        inv_mul_le_iff₀ hs2, ← dist_eq_norm]
      refine (mem_closedBall.1 hq).trans_eq ?_
      ring)
    have h4 : F (1, (s / 2)⁻¹ • (q - x₀)) = (t₀ - 3 / 4 * s ^ 2, q) := by
      simp only [hF, parabolicMap]
      ext1
      · simp only
        ring
      · simp [smul_smul, hs.ne']
    change 1 ≤ L⁻¹ * u (F _) at h3
    rwa [h4, le_inv_mul_iff₀ hL0, mul_one] at h3
  -- expansion
  have h3 := hprop W u f e L s (t₀ - 3 / 4 * s ^ 2) x₀ he hL0.le hs hs1 hu h2 t
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
    (fun q hq ↦ hW ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩) y hy
  have h4 : θ * L = 2 * h := by rw [hL]; field_simp; norm_num
  have h5 : C * e ≤ h := by
    calc C * e ≤ C * (1 / C * h) := by
          gcongr
          exact heh.trans (by gcongr; exact min_le_right _ _)
      _ = h := by field_simp
  linarith

end EllipticRegularity.Parabolic
