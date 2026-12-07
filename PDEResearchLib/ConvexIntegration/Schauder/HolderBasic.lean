import PDEResearchLib.ConvexIntegration.Schauder.Basic

/-!
# Schauder theory on the torus, II: Hölder seminorms of periodic functions

For periodic functions on `Fin d → ℝ` (sup metric) and `α ∈ (0, 1]`:
* `IsPeriodic.memHolder`: `C¹` periodic functions are `α`-Hölder;
* `eHolderNorm_le_interp`: `[f]_α ≤ (2‖f‖₀)^{1−α} ‖Df‖₀^α` (the basic interpolation);
* `ofReal_abs_le_eHolderNorm_of_eq_zero`, `ofReal_abs_le_eHolderNorm_of_integral_eq_zero`: a
  periodic function vanishing somewhere (e.g. with zero mean) is bounded by its Hölder seminorm;
* `eHolderNorm_mul_le`: `[fg]_α ≤ ‖f‖₀ [g]_α + [f]_α ‖g‖₀`;
* invariance under translations and integer dilations.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal NNReal ContDiff

namespace Schauder

variable {d : ℕ} {α : ℝ≥0} {f g : (Fin d → ℝ) → ℝ}

section aux

variable {X : Type*} [MetricSpace X]

/-- A real-valued Hölder bound gives a bound on `eHolderNorm`. -/
theorem eHolderNorm_le_ofReal_of_forall {φ : X → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x y, |φ x - φ y| ≤ K * dist x y ^ (α : ℝ)) : eHolderNorm α φ ≤ ENNReal.ofReal K := by
  have hH : HolderWith K.toNNReal α φ := by
    intro x y
    rw [edist_dist, edist_dist, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
    change ENNReal.ofReal _ ≤ ENNReal.ofReal K * _
    rw [← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (h x y)
  exact hH.eHolderNorm_le

/-- The real form of the Hölder bound with the optimal constant `nnHolderNorm`. -/
theorem abs_sub_le_of_memHolder {φ : X → ℝ} (hφ : MemHolder α φ) (x y : X) :
    |φ x - φ y| ≤ (nnHolderNorm α φ : ℝ) * dist x y ^ (α : ℝ) := by
  rw [← Real.dist_eq]
  exact hφ.holderWith.dist_le x y

/-- If `0 ≤ t ≤ a` and `t ≤ b`, then `t ≤ a^{1-θ} b^θ` for `θ ∈ [0,1]`. -/
theorem le_rpow_mul_rpow_of_le {t a b θ : ℝ} (ht : 0 ≤ t) (hta : t ≤ a) (htb : t ≤ b)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : t ≤ a ^ (1 - θ) * b ^ θ := by
  have e : t = t ^ (1 - θ) * t ^ θ := by
    rw [← Real.rpow_add' ht (by norm_num)]; simp
  calc t = t ^ (1 - θ) * t ^ θ := e
    _ ≤ a ^ (1 - θ) * b ^ θ :=
      mul_le_mul (Real.rpow_le_rpow ht hta (by linarith)) (Real.rpow_le_rpow ht htb hθ0)
        (Real.rpow_nonneg ht _) (Real.rpow_nonneg (ht.trans hta) _)

end aux

/-- `[f]_α ≤ (2‖f‖₀)^{1−α} ‖Df‖₀^α` for periodic `C¹` functions. -/
theorem eHolderNorm_le_interp (hf : IsPeriodic f) (hc : ContDiff ℝ 1 f) (hα : α ≤ 1) :
    eHolderNorm α f
      ≤ ENNReal.ofReal ((2 * supNorm f) ^ (1 - (α : ℝ)) * supNorm (fderiv ℝ f) ^ (α : ℝ)) := by
  set M := supNorm f
  set L := supNorm (fderiv ℝ f)
  have hM : 0 ≤ M := supNorm_nonneg _
  have hL : 0 ≤ L := supNorm_nonneg _
  have hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ L := hf.fderiv.norm_le_supNorm (hc.continuous_fderiv one_ne_zero)
  have hfb : ∀ x, ‖f x‖ ≤ M := hf.norm_le_supNorm hc.continuous
  have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  apply eHolderNorm_le_ofReal_of_forall (by positivity)
  intro x y
  have h1 : |f x - f y| ≤ 2 * M := by
    have hx := hfb x
    have hy := hfb y
    rw [Real.norm_eq_abs] at hx hy
    calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ 2 * M := by linarith
  have h2 : |f x - f y| ≤ L * dist x y := by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun z _ => (hc.differentiable one_ne_zero).differentiableAt) (fun z _ => hfd z)
      convex_univ (mem_univ y) (mem_univ x)
    rwa [Real.norm_eq_abs, ← dist_eq_norm] at this
  calc |f x - f y| ≤ (2 * M) ^ (1 - (α : ℝ)) * (L * dist x y) ^ (α : ℝ) :=
        le_rpow_mul_rpow_of_le (abs_nonneg _) h1 h2 α.2 hα'
    _ = (2 * M) ^ (1 - (α : ℝ)) * L ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
        rw [Real.mul_rpow hL dist_nonneg]; ring

/-- A continuously differentiable periodic function is Hölder continuous in the indicated exponent
range. -/
theorem IsPeriodic.memHolder (hf : IsPeriodic f) (hc : ContDiff ℝ 1 f) (hα : α ≤ 1) :
    MemHolder α f :=
  eHolderNorm_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eHolderNorm_le_interp hf hc hα))

/-- For a periodic `f`, `|f x - f y| ≤ [f]_α` for all `x, y` (every point has an integer
translate at sup-distance `≤ 1`). -/
theorem ofReal_abs_sub_le_eHolderNorm (hf : IsPeriodic f) (x y : Fin d → ℝ) :
    ENNReal.ofReal |f x - f y| ≤ eHolderNorm α f := by
  set y' := y + latticePt (floor (x - y))
  have hy' : f y' = f y := hf _ y
  have hxy : x - y' = fract (x - y) := by
    have := sub_fract (x - y)
    rw [show x - y' = (x - y) - latticePt (floor (x - y)) by simp only [y']; abel, ← this,
      sub_sub_cancel]
  have hd : edist x y' ≤ 1 := by
    rw [edist_dist, dist_eq_norm, hxy, ENNReal.ofReal_le_one]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    change ‖Int.fract ((x - y) i)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  refine le_iInf₂ fun C hC => ?_
  calc ENNReal.ofReal |f x - f y| = edist (f x) (f y') := by rw [hy', edist_dist, Real.dist_eq]
    _ ≤ C * edist x y' ^ (α : ℝ) := hC x y'
    _ ≤ C * 1 := by gcongr; exact ENNReal.rpow_le_one hd (by positivity)
    _ = C := mul_one _

/-- A periodic function vanishing at a point is bounded by its Hölder seminorm (the cube has
diameter `1` in the sup metric). -/
theorem ofReal_abs_le_eHolderNorm_of_eq_zero (hf : IsPeriodic f) {x₀ : Fin d → ℝ}
    (h0 : f x₀ = 0) (x : Fin d → ℝ) : ENNReal.ofReal |f x| ≤ eHolderNorm α f := by
  simpa [h0] using ofReal_abs_sub_le_eHolderNorm (α := α) hf x x₀

/-- A continuous periodic function with zero mean is bounded by its Hölder seminorm. -/
theorem ofReal_abs_le_eHolderNorm_of_integral_eq_zero {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : IsPeriodic f) (hc : Continuous f) (h0 : ∫ x, f x ∂(vol (Fin (n + 1))) = 0)
    (x : Fin (n + 1) → ℝ) : ENNReal.ofReal |f x| ≤ eHolderNorm α f := by
  have hint : Integrable f (vol (Fin (n + 1))) := integrable_vol_of_continuous hc
  have hint' : Integrable (fun x => -f x) (vol (Fin (n + 1))) := hint.neg
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, f y₁ ≤ 0 := by
    by_contra h
    push Not at h
    have hpos : 0 < ∫ x, f x ∂(vol (Fin (n + 1))) := by
      rw [integral_pos_iff_support_of_nonneg (fun x => (h x).le) hint,
        show Function.support f = univ from eq_univ_of_forall fun x => (h x).ne']
      simp
    linarith
  obtain ⟨y₂, hy₂⟩ : ∃ y₂, 0 ≤ f y₂ := by
    by_contra h
    push Not at h
    have hpos : 0 < ∫ x, -f x ∂(vol (Fin (n + 1))) := by
      rw [integral_pos_iff_support_of_nonneg (fun x => (neg_pos.2 (h x)).le) hint',
        show Function.support (fun x => -f x) = univ from
          eq_univ_of_forall fun x => (neg_pos.2 (h x)).ne']
      simp
    rw [integral_neg] at hpos
    linarith
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ = 0 := intermediate_value_univ y₁ y₂ hc ⟨hy₁, hy₂⟩
  exact ofReal_abs_le_eHolderNorm_of_eq_zero hf hx₀ x

/-- Assume `f` is periodic, `f` is continuous, and `∫ x, f x ∂(vol (Fin (n + 1))) = 0`. Then the
nonnegative extended-real value of `supNorm f` is bounded above by `eHolderNorm α f`. -/
theorem ofReal_supNorm_le_eHolderNorm_of_integral_eq_zero {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : IsPeriodic f) (hc : Continuous f) (h0 : ∫ x, f x ∂(vol (Fin (n + 1))) = 0) :
    ENNReal.ofReal (supNorm f) ≤ eHolderNorm α f := by
  by_cases htop : eHolderNorm α f = ⊤
  · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  refine supNorm_le ENNReal.toReal_nonneg fun x => ?_
  rw [Real.norm_eq_abs, ← ENNReal.ofReal_le_iff_le_toReal htop]
  exact ofReal_abs_le_eHolderNorm_of_integral_eq_zero hf hc h0 x

/-- `[fg]_α ≤ ‖f‖₀ [g]_α + [f]_α ‖g‖₀` for continuous periodic `f, g`. -/
theorem eHolderNorm_mul_le (hf : IsPeriodic f) (hfc : Continuous f) (hg : IsPeriodic g)
    (hgc : Continuous g) :
    eHolderNorm α (fun x => f x * g x)
      ≤ ENNReal.ofReal (supNorm f) * eHolderNorm α g + eHolderNorm α f * ENNReal.ofReal (supNorm g) := by
  have hfb : ∀ x, |f x| ≤ supNorm f := fun x => by
    simpa [Real.norm_eq_abs] using hf.norm_le_supNorm hfc x
  have hgb : ∀ x, |g x| ≤ supNorm g := fun x => by
    simpa [Real.norm_eq_abs] using hg.norm_le_supNorm hgc x
  have hzero : ∀ φ ψ : (Fin d → ℝ) → ℝ, supNorm φ = 0 → (∀ x, |φ x| ≤ supNorm φ) →
      eHolderNorm α (fun x => φ x * ψ x) = 0 := by
    intro φ ψ h0 hb
    have : (fun x => φ x * ψ x) = 0 := by
      funext x
      have := hb x
      rw [h0] at this
      simp [abs_nonpos_iff.1 this]
    rw [this]; exact eHolderNorm_zero _ _
  have hne : ∀ φ : (Fin d → ℝ) → ℝ, supNorm φ ≠ 0 → ENNReal.ofReal (supNorm φ) ≠ 0 := fun φ h =>
    (ENNReal.ofReal_pos.2 (lt_of_le_of_ne (supNorm_nonneg _) (Ne.symm h))).ne'
  by_cases hF : MemHolder α f
  · by_cases hG : MemHolder α g
    · rw [← hF.coe_nnHolderNorm_eq_eHolderNorm, ← hG.coe_nnHolderNorm_eq_eHolderNorm,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (supNorm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (supNorm_nonneg _) (by positivity))
          (mul_nonneg (by positivity) (supNorm_nonneg _))]
      refine eHolderNorm_le_ofReal_of_forall
        (add_nonneg (mul_nonneg (supNorm_nonneg _) (by positivity))
          (mul_nonneg (by positivity) (supNorm_nonneg _))) fun x y => ?_
      have h1 := abs_sub_le_of_memHolder hF x y
      have h2 := abs_sub_le_of_memHolder hG x y
      have e : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
      have hD : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
      rw [e]
      calc |f x * (g x - g y) + (f x - f y) * g y|
          ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
        _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
        _ ≤ supNorm f * ((nnHolderNorm α g : ℝ) * dist x y ^ (α : ℝ))
            + ((nnHolderNorm α f : ℝ) * dist x y ^ (α : ℝ)) * supNorm g := by
          gcongr
          · exact supNorm_nonneg _
          · exact hfb x
          · exact hgb y
        _ = _ := by ring
    · rw [← eHolderNorm_ne_top, not_not] at hG
      by_cases h0 : supNorm f = 0
      · rw [hzero f g h0 hfb]; exact bot_le
      · rw [hG, ENNReal.mul_top (hne f h0)]; simp
  · rw [← eHolderNorm_ne_top, not_not] at hF
    by_cases h0 : supNorm g = 0
    · have : (fun x => f x * g x) = fun x => g x * f x := by funext x; ring
      rw [this, hzero g f h0 hgb]; exact bot_le
    · rw [hF, ENNReal.top_mul (hne g h0)]; simp

/-- `eHolderNorm α (fun x => f (x + x₀))` equals `eHolderNorm α f`. -/
theorem eHolderNorm_comp_add (f : (Fin d → ℝ) → ℝ) (x₀ : Fin d → ℝ) :
    eHolderNorm α (fun x => f (x + x₀)) = eHolderNorm α f := by
  have key : ∀ C, HolderWith C α (fun x => f (x + x₀)) ↔ HolderWith C α f := by
    intro C
    constructor
    · intro h x y
      have := h (x - x₀) (y - x₀)
      simpa [edist_sub_right] using this
    · intro h x y
      have := h (x + x₀) (y + x₀)
      simpa [edist_add_right] using this
  simp only [eHolderNorm, key]

end Schauder
