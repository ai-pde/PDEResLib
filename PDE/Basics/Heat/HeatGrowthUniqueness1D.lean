import PDE.Basics.Heat.HeatComparisonLiminf

/-!
# Uniqueness of heat solutions on the line in exponential-growth classes

Classical solutions of `u_t = u_xx` on `ℝ × (0,T]`, continuous down to `t = 0`
(`IsHeatSolution1DOn T u`), are unique among functions with **exponential growth**
`|u(x,t)| ≤ A e^{a|x|}`: if the difference `w` of two such solutions vanishes at `t = 0` and
`|w| ≤ A e^{a|x|}`, then `w ≡ 0` (`eq_zero_of_exp_growth`, `eq_of_exp_growth`). In particular
solutions with **linear growth** `|u| ≤ A + C|x|` are unique (`eq_zero_of_linear_growth`,
`eq_of_linear_growth`).

The proof compares `w` with an exact solution `ε·barrier` of the heat equation: `ε·barrier − w` is
a heat solution which is `≥ 0` at `t = 0` and `≥ 0` for `|x|` large, so the whole-space
comparison principle with a `liminf` condition (`nonneg_of_supersolution_liminf`, i.e. the
maximum principle on the cylinders `[-R,R] × [0,T]` followed by `R → ∞`, transferred to one
dimension in `nonneg_of_supersolution_liminf_1D`) gives `w ≤ ε·barrier`; let `ε → 0` and repeat
with `−w`. For exponential growth `A e^{a|x|}` the barrier is
`e^{2ax + 4a²t} + e^{-2ax + 4a²t}` (`expBarrier`); for linear growth `A + C|x|` it is the
textbook polynomial barrier `x² + 2t + 1` (`polyBarrier`), exactly as in the standard
qualifying-exam argument.
-/

open Set Filter Topology

namespace Heat

/-! ### Transfer of the whole-space comparison principle to one dimension -/

lemma norm_E1_eq_abs (p : E 1) : ‖p‖ = |p 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- **Whole-line comparison with a `liminf` condition**: `u_xx − u_t ≤ 0` on `ℝ × (0,T]`,
`u(·,0) ≥ 0`, and `∀ ε > 0, ∃ R, ∀ x t, R ≤ |x| → t ∈ [0,T] → −ε ≤ u x t` ⇒ `u ≥ 0`. -/
theorem nonneg_of_supersolution_liminf_1D {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (univ ×ˢ Icc 0 T))
    (hspace : ∀ x t, t ∈ Ioc 0 T → ContDiffAt ℝ 2 (fun y => u y t) x)
    (htime : ∀ x t, t ∈ Ioc 0 T → ∃ d, HasDerivAt (u x) d t ∧
      deriv (fun y => deriv (fun y' => u y' t) y) x - d ≤ 0)
    (h0 : ∀ x, 0 ≤ u x 0)
    (hinf : ∀ ε > 0, ∃ R, ∀ x t, R ≤ |x| → t ∈ Icc 0 T → -ε ≤ u x t) :
    ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ u x t := by
  have hcoord : ContDiff ℝ 2 (fun x' : E 1 ↦ x' 0) := by fun_prop
  have hmain := nonneg_of_supersolution_liminf (n := 1) (by norm_num) hT
    (u := fun p τ => u (p 0) τ)
    (hcont := by
      show ContinuousOn ((fun p : ℝ × ℝ => u p.1 p.2) ∘
        (fun p : E 1 × ℝ => (p.1 (0 : Fin 1), p.2))) (univ ×ˢ Icc 0 T)
      exact hcont.comp
        ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 1 => ℝ) 0 |>.comp
          continuous_fst).prodMk continuous_snd).continuousOn
        (fun ⟨_, τ⟩ ⟨_, hτ⟩ => ⟨trivial, hτ⟩))
    (hspace := fun p τ hτ => by
      show ContDiffAt ℝ 2 ((fun y : ℝ => u y τ) ∘ (fun x' : E 1 => x' (0 : Fin 1))) p
      exact (hspace (p 0) τ hτ).comp p hcoord.contDiffAt)
    (htime := fun p τ hτ => by
      obtain ⟨d, hd, hle⟩ := htime (p 0) τ hτ
      refine ⟨d, hd, ?_⟩
      rwa [laplacian_comp_coord (hspace (p 0) τ hτ)])
    (h0 := fun p => h0 (p 0))
    (hinf := fun ε hε => by
      obtain ⟨R, hR⟩ := hinf ε hε
      exact ⟨R, fun p t hp ht => hR (p 0) t (by rwa [norm_E1_eq_abs] at hp) ht⟩)
  intro x t ht
  exact hmain (WithLp.toLp 2 (fun _ : Fin 1 => x)) t ht

/-! ### Classical heat solutions on a time slab -/

/-- **Classical solution** of `u_t = u_xx` on `ℝ × (0,T]`, continuous on `ℝ × [0,T]`. -/
structure IsHeatSolution1DOn (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (univ ×ˢ Icc 0 T)
  space : ∀ x t, t ∈ Ioc 0 T → ContDiffAt ℝ 2 (fun y => u y t) x
  time : ∀ x t, t ∈ Ioc 0 T →
    HasDerivAt (u x) (deriv (fun y => deriv (fun y' => u y' t) y) x) t

/-- If `f` is `C²` at `x`, then `f'` is differentiable at `x` with derivative `f''(x)`. -/
lemma hasDerivAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  obtain ⟨f', hf', hf'1⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hf
  have heq : deriv f =ᶠ[𝓝 x] fun y => f' y 1 := by
    obtain ⟨s, hs, hsf⟩ := hf'
    filter_upwards [hs] with y hy
    exact (hsf y hy).hasDerivAt.deriv
  have h1 : DifferentiableAt ℝ (fun y => f' y 1) x :=
    (hf'1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
  rw [heq.deriv_eq]
  exact h1.hasDerivAt.congr_of_eventuallyEq heq

/-- Second derivative of a difference of `C²` functions. -/
lemma deriv_deriv_sub {f g : ℝ → ℝ} {x : ℝ} (hf : ∀ y, ContDiffAt ℝ 2 f y)
    (hg : ∀ y, ContDiffAt ℝ 2 g y) :
    deriv (fun y => deriv (fun y' => f y' - g y') y) x =
      deriv (fun y => deriv f y) x - deriv (fun y => deriv g y) x := by
  have h1 : (fun y => deriv (fun y' => f y' - g y') y) = fun y => deriv f y - deriv g y := by
    funext y
    exact (((hf y).differentiableAt (by norm_num)).hasDerivAt.sub
      ((hg y).differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [h1]
  have h2 : HasDerivAt (fun y => deriv f y - deriv g y)
      (deriv (deriv f) x - deriv (deriv g) x) x :=
    (hasDerivAt_deriv_of_contDiffAt_two (hf x)).sub (hasDerivAt_deriv_of_contDiffAt_two (hg x))
  exact h2.deriv

theorem IsHeatSolution1DOn.neg {T : ℝ} {u : ℝ → ℝ → ℝ} (hu : IsHeatSolution1DOn T u) :
    IsHeatSolution1DOn T (fun x t => -u x t) where
  cont := hu.cont.neg
  space := fun x t ht => (hu.space x t ht).neg
  time := fun x t ht => by
    have h := (hu.time x t ht).neg
    have heq : deriv (fun y => deriv (fun y' => -u y' t) y) x =
        -deriv (fun y => deriv (fun y' => u y' t) y) x := by
      have h1 : (fun y => deriv (fun y' => -u y' t) y) = fun y => -deriv (fun y' => u y' t) y := by
        funext y; exact deriv.neg
      rw [h1]; exact deriv.neg
    rw [heq]; exact h

theorem IsHeatSolution1DOn.sub {T : ℝ} {u v : ℝ → ℝ → ℝ} (hu : IsHeatSolution1DOn T u)
    (hv : IsHeatSolution1DOn T v) : IsHeatSolution1DOn T (fun x t => u x t - v x t) where
  cont := hu.cont.sub hv.cont
  space := fun x t ht => (hu.space x t ht).sub (hv.space x t ht)
  time := fun x t ht => by
    have h := (hu.time x t ht).sub (hv.time x t ht)
    rw [deriv_deriv_sub (fun y => hu.space y t ht) (fun y => hv.space y t ht)]
    exact h

/-! ### The exponential barrier -/

/-- The exact heat solution `e^{2ax + 4a²t} + e^{-2ax + 4a²t}`. -/
noncomputable def expBarrier (a x t : ℝ) : ℝ :=
  Real.exp (2 * a * x + 4 * a ^ 2 * t) + Real.exp (-(2 * a * x) + 4 * a ^ 2 * t)

lemma expBarrier_pos (a x t : ℝ) : 0 < expBarrier a x t := by
  unfold expBarrier; positivity

lemma contDiff_expBarrier_x (a t : ℝ) : ContDiff ℝ 2 (fun x => expBarrier a x t) := by
  unfold expBarrier; fun_prop

lemma hasDerivAt_expBarrier_x (a t x : ℝ) :
    HasDerivAt (fun x => expBarrier a x t)
      (2 * a * Real.exp (2 * a * x + 4 * a ^ 2 * t) -
        2 * a * Real.exp (-(2 * a * x) + 4 * a ^ 2 * t)) x := by
  unfold expBarrier
  have h1 : HasDerivAt (fun x => Real.exp (2 * a * x + 4 * a ^ 2 * t))
      (Real.exp (2 * a * x + 4 * a ^ 2 * t) * (2 * a)) x :=
    (Real.hasDerivAt_exp _).comp x (((hasDerivAt_id x).const_mul (2 * a)).add_const _
      |>.congr_deriv (by simp))
  have h2 : HasDerivAt (fun x => Real.exp (-(2 * a * x) + 4 * a ^ 2 * t))
      (Real.exp (-(2 * a * x) + 4 * a ^ 2 * t) * (-(2 * a))) x :=
    (Real.hasDerivAt_exp _).comp x ((((hasDerivAt_id x).const_mul (2 * a)).neg).add_const _
      |>.congr_deriv (by simp))
  have h : HasDerivAt (fun x => Real.exp (2 * a * x + 4 * a ^ 2 * t) +
      Real.exp (-(2 * a * x) + 4 * a ^ 2 * t))
      (Real.exp (2 * a * x + 4 * a ^ 2 * t) * (2 * a) +
        Real.exp (-(2 * a * x) + 4 * a ^ 2 * t) * (-(2 * a))) x := h1.add h2
  exact h.congr_deriv (by ring)

lemma deriv_deriv_expBarrier_x (a t x : ℝ) :
    deriv (fun y => deriv (fun y' => expBarrier a y' t) y) x = 4 * a ^ 2 * expBarrier a x t := by
  have h1 : (fun y => deriv (fun y' => expBarrier a y' t) y) = fun y =>
      2 * a * Real.exp (2 * a * y + 4 * a ^ 2 * t) -
        2 * a * Real.exp (-(2 * a * y) + 4 * a ^ 2 * t) :=
    funext fun y => (hasDerivAt_expBarrier_x a t y).deriv
  rw [h1]
  have h2 : HasDerivAt (fun y => Real.exp (2 * a * y + 4 * a ^ 2 * t))
      (Real.exp (2 * a * x + 4 * a ^ 2 * t) * (2 * a)) x :=
    (Real.hasDerivAt_exp _).comp x (((hasDerivAt_id x).const_mul (2 * a)).add_const _
      |>.congr_deriv (by simp))
  have h3 : HasDerivAt (fun y => Real.exp (-(2 * a * y) + 4 * a ^ 2 * t))
      (Real.exp (-(2 * a * x) + 4 * a ^ 2 * t) * (-(2 * a))) x :=
    (Real.hasDerivAt_exp _).comp x ((((hasDerivAt_id x).const_mul (2 * a)).neg).add_const _
      |>.congr_deriv (by simp))
  have h : HasDerivAt (fun y => 2 * a * Real.exp (2 * a * y + 4 * a ^ 2 * t) -
      2 * a * Real.exp (-(2 * a * y) + 4 * a ^ 2 * t))
      (2 * a * (Real.exp (2 * a * x + 4 * a ^ 2 * t) * (2 * a)) -
        2 * a * (Real.exp (-(2 * a * x) + 4 * a ^ 2 * t) * (-(2 * a)))) x :=
    (h2.const_mul (2 * a)).sub (h3.const_mul (2 * a))
  rw [h.deriv]; unfold expBarrier; ring

lemma hasDerivAt_expBarrier_t (a x t : ℝ) :
    HasDerivAt (fun t => expBarrier a x t) (4 * a ^ 2 * expBarrier a x t) t := by
  unfold expBarrier
  have h1 : HasDerivAt (fun t => Real.exp (2 * a * x + 4 * a ^ 2 * t))
      (Real.exp (2 * a * x + 4 * a ^ 2 * t) * (4 * a ^ 2)) t :=
    (Real.hasDerivAt_exp _).comp t (((hasDerivAt_id t).const_mul (4 * a ^ 2)).const_add _
      |>.congr_deriv (by simp))
  have h2 : HasDerivAt (fun t => Real.exp (-(2 * a * x) + 4 * a ^ 2 * t))
      (Real.exp (-(2 * a * x) + 4 * a ^ 2 * t) * (4 * a ^ 2)) t :=
    (Real.hasDerivAt_exp _).comp t (((hasDerivAt_id t).const_mul (4 * a ^ 2)).const_add _
      |>.congr_deriv (by simp))
  have h : HasDerivAt (fun t => Real.exp (2 * a * x + 4 * a ^ 2 * t) +
      Real.exp (-(2 * a * x) + 4 * a ^ 2 * t))
      (Real.exp (2 * a * x + 4 * a ^ 2 * t) * (4 * a ^ 2) +
        Real.exp (-(2 * a * x) + 4 * a ^ 2 * t) * (4 * a ^ 2)) t := h1.add h2
  exact h.congr_deriv (by ring)

/-- `e^{2a|x|} ≤ expBarrier a x t` for `t ≥ 0`. -/
lemma exp_le_expBarrier {a x t : ℝ} (_ha : 0 ≤ a) (ht : 0 ≤ t) :
    Real.exp (2 * a * |x|) ≤ expBarrier a x t := by
  unfold expBarrier
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have : Real.exp (2 * a * x) ≤ Real.exp (2 * a * x + 4 * a ^ 2 * t) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg a])
    linarith [Real.exp_pos (-(2 * a * x) + 4 * a ^ 2 * t)]
  · rw [abs_of_neg hx]
    have : Real.exp (2 * a * -x) ≤ Real.exp (-(2 * a * x) + 4 * a ^ 2 * t) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg a])
    linarith [Real.exp_pos (2 * a * x + 4 * a ^ 2 * t)]

/-! ### Uniqueness in the exponential growth class -/

/-- Half of the comparison argument: `w ≤ 0`. -/
theorem le_zero_of_exp_growth {T : ℝ} (hT : 0 < T) {w : ℝ → ℝ → ℝ}
    (hw : IsHeatSolution1DOn T w) (h0 : ∀ x, w x 0 = 0) {A a : ℝ} (ha : 0 < a)
    (hA : ∀ x t, t ∈ Icc 0 T → |w x t| ≤ A * Real.exp (a * |x|)) :
    ∀ x, ∀ t ∈ Icc 0 T, w x t ≤ 0 := by
  intro x t ht
  have key : ∀ ε > 0, w x t ≤ ε * expBarrier a x t := by
    intro ε hε
    have hU := nonneg_of_supersolution_liminf_1D hT
      (u := fun y s => ε * expBarrier a y s - w y s)
      (hcont := by
        apply ContinuousOn.sub _ hw.cont
        apply Continuous.continuousOn
        unfold expBarrier; fun_prop)
      (hspace := fun y s hs =>
        ((contDiff_expBarrier_x a s).contDiffAt.const_smul ε).sub (hw.space y s hs))
      (htime := fun y s hs => by
        refine ⟨ε * (4 * a ^ 2 * expBarrier a y s) -
          deriv (fun z => deriv (fun z' => w z' s) z) y, ?_, ?_⟩
        · exact ((hasDerivAt_expBarrier_t a y s).const_mul ε).sub (hw.time y s hs)
        · have hf : ∀ z, ContDiffAt ℝ 2 (fun z' => ε * expBarrier a z' s) z := fun z =>
            (contDiff_expBarrier_x a s).contDiffAt.const_smul ε
          rw [deriv_deriv_sub hf (fun z => hw.space z s hs)]
          have h2 : deriv (fun z => deriv (fun z' => ε * expBarrier a z' s) z) y =
              ε * (4 * a ^ 2 * expBarrier a y s) := by
            have h1 : (fun z => deriv (fun z' => ε * expBarrier a z' s) z) =
                fun z => ε * deriv (fun z' => expBarrier a z' s) z :=
              funext fun z => deriv_const_mul_field ε
            rw [h1, deriv_const_mul_field, deriv_deriv_expBarrier_x]
          rw [h2]
          exact le_of_eq (by ring))
      (h0 := fun y => by
        simp only [h0, sub_zero]
        exact (mul_pos hε (expBarrier_pos a y 0)).le)
      (hinf := fun ε' hε' => by
        refine ⟨Real.log (max (A / ε) 1) / a, fun y s hy hs => ?_⟩
        have hmax : 0 < max (A / ε) 1 := lt_max_of_lt_right one_pos
        have hexp : max (A / ε) 1 ≤ Real.exp (a * |y|) := by
          rw [← Real.exp_log hmax]
          apply Real.exp_le_exp.mpr
          have := (div_le_iff₀ ha).mp hy
          linarith
        have hA' : A ≤ ε * Real.exp (a * |y|) := by
          have h1 : A / ε ≤ Real.exp (a * |y|) := (le_max_left _ _).trans hexp
          rwa [div_le_iff₀ hε, mul_comm] at h1
        have hone : 1 ≤ Real.exp (a * |y|) := Real.one_le_exp (by positivity)
        have hsq : Real.exp (a * |y|) ≤ Real.exp (2 * a * |y|) := by
          rw [show 2 * a * |y| = a * |y| + a * |y| by ring, Real.exp_add]
          exact le_mul_of_one_le_left (Real.exp_pos _).le hone
        have hbar := exp_le_expBarrier ha.le hs.1 (x := y)
        have hw' := (abs_le.mp (hA y s hs)).2
        have hpos : 0 < Real.exp (a * |y|) := Real.exp_pos _
        have : w y s ≤ ε * expBarrier a y s := by
          calc w y s ≤ A * Real.exp (a * |y|) := hw'
            _ ≤ ε * Real.exp (a * |y|) * Real.exp (a * |y|) :=
                mul_le_mul_of_nonneg_right hA' hpos.le
            _ = ε * Real.exp (2 * a * |y|) := by
                rw [show 2 * a * |y| = a * |y| + a * |y| by ring, Real.exp_add]; ring
            _ ≤ ε * expBarrier a y s := mul_le_mul_of_nonneg_left hbar hε.le
        linarith)
    have := hU x t ht
    linarith
  by_contra hpos
  rw [not_le] at hpos
  have hB : 0 < expBarrier a x t := expBarrier_pos a x t
  have h := key (w x t / (2 * expBarrier a x t)) (by positivity)
  have heq : w x t / (2 * expBarrier a x t) * expBarrier a x t = w x t / 2 := by
    field_simp
  rw [heq] at h
  linarith

/-- **Uniqueness in the exponential growth class**: a heat solution on `ℝ × [0,T]` vanishing at
`t = 0` with `|w(x,t)| ≤ A e^{a|x|}` is identically zero. -/
theorem eq_zero_of_exp_growth {T : ℝ} (hT : 0 < T) {w : ℝ → ℝ → ℝ}
    (hw : IsHeatSolution1DOn T w) (h0 : ∀ x, w x 0 = 0) {A a : ℝ} (ha : 0 < a)
    (hA : ∀ x t, t ∈ Icc 0 T → |w x t| ≤ A * Real.exp (a * |x|)) :
    ∀ x, ∀ t ∈ Icc 0 T, w x t = 0 := by
  intro x t ht
  have h1 := le_zero_of_exp_growth hT hw h0 ha hA x t ht
  have h2 := le_zero_of_exp_growth hT hw.neg (fun y => by simp [h0]) ha
    (fun y s hs => by rw [abs_neg]; exact hA y s hs) x t ht
  linarith

/-- Two heat solutions on `ℝ × [0,T]` with the same initial data whose difference has exponential
growth coincide. -/
theorem eq_of_exp_growth {T : ℝ} (hT : 0 < T) {u v : ℝ → ℝ → ℝ}
    (hu : IsHeatSolution1DOn T u) (hv : IsHeatSolution1DOn T v) (h0 : ∀ x, u x 0 = v x 0)
    {A a : ℝ} (ha : 0 < a)
    (hA : ∀ x t, t ∈ Icc 0 T → |u x t - v x t| ≤ A * Real.exp (a * |x|)) :
    ∀ x, ∀ t ∈ Icc 0 T, u x t = v x t := by
  intro x t ht
  have := eq_zero_of_exp_growth hT (hu.sub hv) (fun y => by simp [h0]) ha hA x t ht
  linarith

/-! ### The polynomial barrier `x² + 2t + 1` and uniqueness in the linear growth class -/

/-- The exact heat solution `x² + 2t + 1` (the source's polynomial barrier). -/
noncomputable def polyBarrier (x t : ℝ) : ℝ := x ^ 2 + 2 * t + 1

lemma polyBarrier_pos {x t : ℝ} (ht : 0 ≤ t) : 0 < polyBarrier x t := by
  unfold polyBarrier; positivity

lemma contDiff_polyBarrier_x (t : ℝ) : ContDiff ℝ 2 (fun x => polyBarrier x t) := by
  unfold polyBarrier; fun_prop

lemma hasDerivAt_polyBarrier_x (t x : ℝ) :
    HasDerivAt (fun x => polyBarrier x t) (2 * x) x := by
  unfold polyBarrier
  have h := (((hasDerivAt_id x).pow 2).add_const (2 * t)).add_const 1
  refine h.congr_deriv ?_
  simp

lemma deriv_deriv_polyBarrier_x (t x : ℝ) :
    deriv (fun y => deriv (fun y' => polyBarrier y' t) y) x = 2 := by
  have h1 : (fun y => deriv (fun y' => polyBarrier y' t) y) = fun y => 2 * y :=
    funext fun y => (hasDerivAt_polyBarrier_x t y).deriv
  rw [h1]
  have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  exact h2.deriv

lemma hasDerivAt_polyBarrier_t (x t : ℝ) :
    HasDerivAt (fun t => polyBarrier x t) 2 t := by
  unfold polyBarrier
  have h := (((hasDerivAt_id t).const_mul 2).const_add (x ^ 2)).add_const 1
  refine h.congr_deriv ?_
  simp

/-- `A + C|x| ≤ ε (x² + 2t + 1)` once `|x| ≥ max 1 ((|A| + |C|)/ε)` and `t ≥ 0`. -/
lemma linear_le_polyBarrier {A C ε x t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (hx : max 1 ((|A| + |C|) / ε) ≤ |x|) : A + C * |x| ≤ ε * polyBarrier x t := by
  unfold polyBarrier
  have h1 : 1 ≤ |x| := (le_max_left _ _).trans hx
  have h2 : |A| + |C| ≤ ε * |x| := by
    have := (le_max_right _ _).trans hx
    rwa [div_le_iff₀ hε, mul_comm] at this
  have hA := le_abs_self A
  have hC := le_abs_self C
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [mul_le_mul_of_nonneg_right h2 hx0, abs_nonneg C, abs_nonneg A]

/-- Half of the source's comparison argument with the barrier `ε(x² + 2t + 1)`: `w ≤ 0`. -/
theorem le_zero_of_linear_growth {T : ℝ} (hT : 0 < T) {w : ℝ → ℝ → ℝ}
    (hw : IsHeatSolution1DOn T w) (h0 : ∀ x, w x 0 = 0) {A C : ℝ}
    (hA : ∀ x t, t ∈ Icc 0 T → |w x t| ≤ A + C * |x|) :
    ∀ x, ∀ t ∈ Icc 0 T, w x t ≤ 0 := by
  intro x t ht
  have key : ∀ ε > 0, w x t ≤ ε * polyBarrier x t := by
    intro ε hε
    have hU := nonneg_of_supersolution_liminf_1D hT
      (u := fun y s => ε * polyBarrier y s - w y s)
      (hcont := by
        apply ContinuousOn.sub _ hw.cont
        apply Continuous.continuousOn
        unfold polyBarrier; fun_prop)
      (hspace := fun y s hs =>
        ((contDiff_polyBarrier_x s).contDiffAt.const_smul ε).sub (hw.space y s hs))
      (htime := fun y s hs => by
        refine ⟨ε * 2 - deriv (fun z => deriv (fun z' => w z' s) z) y, ?_, ?_⟩
        · exact ((hasDerivAt_polyBarrier_t y s).const_mul ε).sub (hw.time y s hs)
        · have hf : ∀ z, ContDiffAt ℝ 2 (fun z' => ε * polyBarrier z' s) z := fun z =>
            (contDiff_polyBarrier_x s).contDiffAt.const_smul ε
          rw [deriv_deriv_sub hf (fun z => hw.space z s hs)]
          have h2 : deriv (fun z => deriv (fun z' => ε * polyBarrier z' s) z) y = ε * 2 := by
            have h1 : (fun z => deriv (fun z' => ε * polyBarrier z' s) z) =
                fun z => ε * deriv (fun z' => polyBarrier z' s) z :=
              funext fun z => deriv_const_mul_field ε
            rw [h1, deriv_const_mul_field, deriv_deriv_polyBarrier_x]
          rw [h2]
          exact le_of_eq (by ring))
      (h0 := fun y => by
        simp only [h0, sub_zero]
        exact (mul_pos hε (polyBarrier_pos le_rfl)).le)
      (hinf := fun ε' hε' => by
        refine ⟨max 1 ((|A| + |C|) / ε), fun y s hy hs => ?_⟩
        have hw' := (abs_le.mp (hA y s hs)).2
        have := linear_le_polyBarrier hε hs.1 hy
        linarith)
    have := hU x t ht
    linarith
  by_contra hpos
  rw [not_le] at hpos
  have hB : 0 < polyBarrier x t := polyBarrier_pos ht.1
  have h := key (w x t / (2 * polyBarrier x t)) (by positivity)
  have heq : w x t / (2 * polyBarrier x t) * polyBarrier x t = w x t / 2 := by
    field_simp
  rw [heq] at h
  linarith

/-- **Uniqueness in the linear growth class (zero data)**: a heat solution on `ℝ × [0,T]`
vanishing at `t = 0` with `|w(x,t)| ≤ A + C|x|` is identically zero (maximum principle with the
barrier `ε(x² + 2t + 1)`, `R → ∞`, `ε ↓ 0`, applied to `w` and `−w`). -/
theorem eq_zero_of_linear_growth {T : ℝ} (hT : 0 < T) {w : ℝ → ℝ → ℝ}
    (hw : IsHeatSolution1DOn T w) (h0 : ∀ x, w x 0 = 0) {A C : ℝ}
    (hA : ∀ x t, t ∈ Icc 0 T → |w x t| ≤ A + C * |x|) :
    ∀ x, ∀ t ∈ Icc 0 T, w x t = 0 := by
  intro x t ht
  have h1 := le_zero_of_linear_growth hT hw h0 hA x t ht
  have h2 := le_zero_of_linear_growth hT hw.neg (fun y => by simp [h0])
    (fun y s hs => by rw [abs_neg]; exact hA y s hs) x t ht
  linarith

/-- `A + C|x| ≤ (|A| + |C|) e^{|x|}`. -/
lemma linear_le_exp (A C x : ℝ) : A + C * |x| ≤ (|A| + |C|) * Real.exp (|x|) := by
  have h1 : |x| + 1 ≤ Real.exp (|x|) := Real.add_one_le_exp _
  have h2 : 0 ≤ |x| := abs_nonneg x
  nlinarith [le_abs_self A, le_abs_self C, abs_nonneg A, abs_nonneg C]

/-- **Uniqueness in the linear growth class**: two heat solutions on `ℝ × [0,T]` with the same
initial data and `|u|, |v| ≤ A + C|x|` coincide (via the polynomial barrier `ε(x² + 2t + 1)`). -/
theorem eq_of_linear_growth {T : ℝ} (hT : 0 < T) {u v : ℝ → ℝ → ℝ}
    (hu : IsHeatSolution1DOn T u) (hv : IsHeatSolution1DOn T v) (h0 : ∀ x, u x 0 = v x 0)
    {A₁ C₁ A₂ C₂ : ℝ} (hu' : ∀ x t, t ∈ Icc 0 T → |u x t| ≤ A₁ + C₁ * |x|)
    (hv' : ∀ x t, t ∈ Icc 0 T → |v x t| ≤ A₂ + C₂ * |x|) :
    ∀ x, ∀ t ∈ Icc 0 T, u x t = v x t := by
  intro x t ht
  have := eq_zero_of_linear_growth hT (hu.sub hv) (fun y => by simp [h0])
    (A := A₁ + A₂) (C := C₁ + C₂) (fun y s hs => by
      calc |u y s - v y s| ≤ |u y s| + |v y s| := abs_sub _ _
        _ ≤ (A₁ + A₂) + (C₁ + C₂) * |y| := by linarith [hu' y s hs, hv' y s hs]) x t ht
  linarith

end Heat
