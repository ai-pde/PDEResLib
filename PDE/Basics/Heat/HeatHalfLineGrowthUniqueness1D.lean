import PDE.Basics.Heat.HeatGrowthUniqueness1D
import PDE.Basics.Heat.HeatMaximumPrincipleInterior1D

/-!
# Uniqueness for the heat equation on the half-line in exponential-growth classes

Classical solutions of `u_t = u_xx` on the quarter-plane `(0,∞) × (0,T]`, continuous on
`[0,∞) × [0,T]` (`Heat.IsHeatSolutionHalfLineOn T u`), are determined by their initial values on
`[0,∞)` and boundary values at `x = 0` **within the class of exponential growth**
`|u(x,t)| ≤ A e^{a x}`: if `w` is such a solution with `w(·,0) = 0`, `w(0,·) = 0` and
`|w| ≤ A e^{ax}`, then `w ≡ 0` on `[0,∞) × [0,T]` (`Heat.eq_zero_of_exp_growth_halfLine`,
`Heat.eq_of_exp_growth_halfLine`). Solutions of at most quadratic growth `|u| ≤ A + C x²` are
therefore unique (`Heat.eq_of_quadratic_growth_halfLine`).

The proof is the barrier argument of the whole-line theorem `Heat.le_zero_of_exp_growth`, run on
the finite rectangles `[0,R] × [0,T]`: for `ε > 0` the function `w − ε·expBarrier` (with
`Heat.expBarrier a x t = e^{2ax+4a²t} + e^{−2ax+4a²t}`, an exact heat solution) is a heat solution
which is `≤ 0` on the bottom edge and on the left edge `x = 0`, and also `≤ 0` on the right edge
`x = R` once `ε e^{2aR} ≥ A e^{aR}`; the interval weak maximum principle with interior regularity
(`Heat.le_of_le_on_parabolicBoundary1D`) gives `w ≤ ε·expBarrier` on the rectangle, and `R → ∞`,
`ε → 0` finish. No regularity of `w` at `x = 0` beyond continuity is needed, which is why the
whole-line theorem (which would require an odd reflection to be `C²` across `x = 0`) is not
applied directly.

Without a growth condition uniqueness fails
(`Heat.halfLine_zeroData_not_unique`, `PDE/Basics/Heat/HeatHalfLineNonuniqueness.lean`).
-/

open Set Filter Topology

namespace Heat

/-- **Classical solution** of `u_t = u_xx` on the quarter-plane `(0,∞) × (0,T]`, continuous on
the closed quarter-plane `[0,∞) × [0,T]`. Partial derivatives are the slice derivatives; no
differentiability is required at `x = 0`. -/
structure IsHeatSolutionHalfLineOn (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Ici 0 ×ˢ Icc 0 T)
  space : ∀ x, 0 < x → ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x
  time : ∀ x, 0 < x → ∀ t ∈ Ioc 0 T,
    HasDerivAt (u x) (deriv (fun y => deriv (fun y' => u y' t) y) x) t

theorem IsHeatSolutionHalfLineOn.neg {T : ℝ} {u : ℝ → ℝ → ℝ} (hu : IsHeatSolutionHalfLineOn T u) :
    IsHeatSolutionHalfLineOn T (fun x t => -u x t) where
  cont := hu.cont.neg
  space := fun x hx t ht => (hu.space x hx t ht).neg
  time := fun x hx t ht => by
    have h := (hu.time x hx t ht).neg
    have heq : deriv (fun y => deriv (fun y' => -u y' t) y) x =
        -deriv (fun y => deriv (fun y' => u y' t) y) x := by
      have h1 : (fun y => deriv (fun y' => -u y' t) y) = fun y => -deriv (fun y' => u y' t) y :=
        funext fun y => deriv.fun_neg
      rw [h1, deriv.fun_neg]
    rw [heq]
    exact h

theorem IsHeatSolutionHalfLineOn.sub {T : ℝ} {u v : ℝ → ℝ → ℝ} (hu : IsHeatSolutionHalfLineOn T u)
    (hv : IsHeatSolutionHalfLineOn T v) : IsHeatSolutionHalfLineOn T (fun x t => u x t - v x t) where
  cont := hu.cont.sub hv.cont
  space := fun x hx t ht => (hu.space x hx t ht).sub (hv.space x hx t ht)
  time := fun x hx t ht => by
    have h := (hu.time x hx t ht).sub (hv.time x hx t ht)
    have heq : deriv (fun y => deriv (fun y' => u y' t - v y' t) y) x =
        deriv (fun y => deriv (fun y' => u y' t) y) x -
          deriv (fun y => deriv (fun y' => v y' t) y) x :=
      deriv_deriv_sub_of_contDiffAt (hu.space x hx t ht) (hv.space x hx t ht)
    rw [heq]
    exact h

/-! ### The barrier argument on finite rectangles -/

/-- Half of the comparison argument on the half-line: `w ≤ 0`. -/
theorem le_zero_of_exp_growth_halfLine {T : ℝ} (hT : 0 < T) {w : ℝ → ℝ → ℝ}
    (hw : IsHeatSolutionHalfLineOn T w) (h0 : ∀ x, 0 ≤ x → w x 0 = 0)
    (hb : ∀ t ∈ Icc 0 T, w 0 t = 0) {A a : ℝ} (ha : 0 < a)
    (hA : ∀ x, 0 ≤ x → ∀ t ∈ Icc 0 T, |w x t| ≤ A * Real.exp (a * x)) :
    ∀ x, 0 ≤ x → ∀ t ∈ Icc 0 T, w x t ≤ 0 := by
  intro x hx t ht
  have key : ∀ ε > 0, w x t ≤ ε * expBarrier a x t := by
    intro ε hε
    -- the right edge `x = R`
    set R : ℝ := max (x + 1) (Real.log (max (A / ε) 1) / a) with hR_def
    have hxR : x + 1 ≤ R := le_max_left _ _
    have hR : 0 < R := by linarith
    have hlogR : Real.log (max (A / ε) 1) / a ≤ R := le_max_right _ _
    have hmax : 0 < max (A / ε) 1 := lt_max_of_lt_right one_pos
    have hexpR : max (A / ε) 1 ≤ Real.exp (a * R) := by
      rw [← Real.exp_log hmax]
      apply Real.exp_le_exp.mpr
      have := (div_le_iff₀ ha).mp hlogR
      linarith
    have hA' : A ≤ ε * Real.exp (a * R) := by
      have h1 : A / ε ≤ Real.exp (a * R) := (le_max_left _ _).trans hexpR
      rwa [div_le_iff₀ hε, mul_comm] at h1
    -- the perturbed function `v = w − ε·expBarrier`
    have hmain := le_of_le_on_parabolicBoundary1D (a := 0) (b := R) (T := T) hR hT
      (u := fun y s => w y s - ε * expBarrier a y s) (g := fun _ => 1)
      (hcont := by
        apply ContinuousOn.sub (hw.cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
        apply Continuous.continuousOn
        unfold expBarrier; fun_prop)
      (hg := fun _ _ => one_pos)
      (hspace := fun y hy s hs =>
        (hw.space y hy.1 s ⟨hs.1, hs.2.le⟩).sub
          ((contDiff_expBarrier_x a s).contDiffAt.const_smul ε))
      (htime := fun y hy s hs => by
        have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le⟩
        refine ⟨deriv (fun z => deriv (fun z' => w z' s) z) y -
          ε * (4 * a ^ 2 * expBarrier a y s), ?_, ?_⟩
        · have h : HasDerivAt (fun τ => w y τ - ε * expBarrier a y τ)
              (deriv (fun z => deriv (fun z' => w z' s) z) y -
                ε * (4 * a ^ 2 * expBarrier a y s)) s :=
            (hw.time y hy.1 s hs').sub ((hasDerivAt_expBarrier_t a y s).const_mul ε)
          exact h
        · have hV : ContDiffAt ℝ 2 (fun z' => ε * expBarrier a z' s) y :=
            (contDiff_expBarrier_x a s).contDiffAt.const_smul ε
          have hsub : deriv (deriv (fun z' => w z' s - ε * expBarrier a z' s)) y =
              deriv (deriv (fun z' => w z' s)) y -
                deriv (deriv (fun z' => ε * expBarrier a z' s)) y :=
            deriv_deriv_sub_of_contDiffAt (hw.space y hy.1 s hs') hV
          have h2 : deriv (deriv (fun z' => ε * expBarrier a z' s)) y =
              ε * (4 * a ^ 2 * expBarrier a y s) := by
            have h1 : deriv (fun z' => ε * expBarrier a z' s) =
                fun z => ε * deriv (fun z' => expBarrier a z' s) z :=
              funext fun z => deriv_const_mul_field ε
            rw [h1, deriv_const_mul_field]
            have h3 := deriv_deriv_expBarrier_x a s y
            rw [h3]
          rw [one_mul, hsub, h2])
      (M := 0)
      (hM := by
        rintro ⟨y, s⟩ hp
        rcases mem_parabolicBoundary1D.mp hp with ⟨hy, hs⟩ | ⟨hy, hs⟩ | ⟨hy, hs⟩
        · simp only [hs, h0 y hy.1]
          linarith [mul_pos hε (expBarrier_pos a y 0)]
        · simp only [← hy, hb s hs]
          linarith [mul_pos hε (expBarrier_pos a 0 s)]
        · simp only [← hy]
          have hone : 1 ≤ Real.exp (a * R) := Real.one_le_exp (by positivity)
          have hpos : 0 < Real.exp (a * R) := Real.exp_pos _
          have hbar := exp_le_expBarrier ha.le hs.1 (x := R)
          rw [abs_of_pos hR] at hbar
          have hw' := (abs_le.mp (hA R hR.le s hs)).2
          have : w R s ≤ ε * expBarrier a R s := by
            calc w R s ≤ A * Real.exp (a * R) := hw'
              _ ≤ ε * Real.exp (a * R) * Real.exp (a * R) :=
                  mul_le_mul_of_nonneg_right hA' hpos.le
              _ = ε * Real.exp (2 * a * R) := by
                  rw [show 2 * a * R = a * R + a * R by ring, Real.exp_add]; ring
              _ ≤ ε * expBarrier a R s := mul_le_mul_of_nonneg_left hbar hε.le
          linarith)
    have := hmain x ⟨hx, by linarith⟩ t ht
    linarith
  by_contra hpos
  rw [not_le] at hpos
  have hB : 0 < expBarrier a x t := expBarrier_pos a x t
  have h := key (w x t / (2 * expBarrier a x t)) (by positivity)
  have heq : w x t / (2 * expBarrier a x t) * expBarrier a x t = w x t / 2 := by
    field_simp
  rw [heq] at h
  linarith

/-- **Uniqueness in the exponential growth class on the half-line**: a heat solution on
`[0,∞) × [0,T]` vanishing at `t = 0` and at `x = 0` with `|w(x,t)| ≤ A e^{a x}` is identically
zero. -/
theorem eq_zero_of_exp_growth_halfLine {T : ℝ} (hT : 0 < T) {w : ℝ → ℝ → ℝ}
    (hw : IsHeatSolutionHalfLineOn T w) (h0 : ∀ x, 0 ≤ x → w x 0 = 0)
    (hb : ∀ t ∈ Icc 0 T, w 0 t = 0) {A a : ℝ} (ha : 0 < a)
    (hA : ∀ x, 0 ≤ x → ∀ t ∈ Icc 0 T, |w x t| ≤ A * Real.exp (a * x)) :
    ∀ x, 0 ≤ x → ∀ t ∈ Icc 0 T, w x t = 0 := by
  intro x hx t ht
  have h1 := le_zero_of_exp_growth_halfLine hT hw h0 hb ha hA x hx t ht
  have h2 := le_zero_of_exp_growth_halfLine hT hw.neg (fun y hy => by simp [h0 y hy])
    (fun s hs => by simp [hb s hs]) ha
    (fun y hy s hs => by rw [abs_neg]; exact hA y hy s hs) x hx t ht
  linarith

/-- Two half-line heat solutions with the same initial and boundary data whose difference has
exponential growth coincide on `[0,∞) × [0,T]`. -/
theorem eq_of_exp_growth_halfLine {T : ℝ} (hT : 0 < T) {u v : ℝ → ℝ → ℝ}
    (hu : IsHeatSolutionHalfLineOn T u) (hv : IsHeatSolutionHalfLineOn T v)
    (h0 : ∀ x, 0 ≤ x → u x 0 = v x 0) (hb : ∀ t ∈ Icc 0 T, u 0 t = v 0 t)
    {A a : ℝ} (ha : 0 < a)
    (hA : ∀ x, 0 ≤ x → ∀ t ∈ Icc 0 T, |u x t - v x t| ≤ A * Real.exp (a * x)) :
    ∀ x, 0 ≤ x → ∀ t ∈ Icc 0 T, u x t = v x t := by
  intro x hx t ht
  have := eq_zero_of_exp_growth_halfLine hT (hu.sub hv) (fun y hy => by simp [h0 y hy])
    (fun s hs => by simp [hb s hs]) ha hA x hx t ht
  linarith

/-- `A + C x² ≤ (|A| + 2|C|) e^{x}` for `x ≥ 0`. -/
lemma quadratic_le_exp (A C : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    A + C * x ^ 2 ≤ (|A| + 2 * |C|) * Real.exp x := by
  have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := Real.quadratic_le_exp_of_nonneg hx
  have h2 : x ^ 2 ≤ 2 * Real.exp x := by nlinarith
  have h3 : 1 ≤ Real.exp x := Real.one_le_exp hx
  nlinarith [le_abs_self A, le_abs_self C, abs_nonneg A, abs_nonneg C, sq_nonneg x,
    mul_le_mul_of_nonneg_left h2 (abs_nonneg C)]

/-- **Uniqueness in the quadratic growth class on the half-line**: two half-line heat solutions
with the same initial and boundary data and `|u|, |v| ≤ A + C x²` coincide. -/
theorem eq_of_quadratic_growth_halfLine {T : ℝ} (hT : 0 < T) {u v : ℝ → ℝ → ℝ}
    (hu : IsHeatSolutionHalfLineOn T u) (hv : IsHeatSolutionHalfLineOn T v)
    (h0 : ∀ x, 0 ≤ x → u x 0 = v x 0) (hb : ∀ t ∈ Icc 0 T, u 0 t = v 0 t)
    {A₁ C₁ A₂ C₂ : ℝ} (hu' : ∀ x, 0 ≤ x → ∀ t ∈ Icc 0 T, |u x t| ≤ A₁ + C₁ * x ^ 2)
    (hv' : ∀ x, 0 ≤ x → ∀ t ∈ Icc 0 T, |v x t| ≤ A₂ + C₂ * x ^ 2) :
    ∀ x, 0 ≤ x → ∀ t ∈ Icc 0 T, u x t = v x t := by
  apply eq_of_exp_growth_halfLine hT hu hv h0 hb (A := |A₁ + A₂| + 2 * |C₁ + C₂|) (a := 1) one_pos
  intro x hx t ht
  calc |u x t - v x t| ≤ |u x t| + |v x t| := abs_sub _ _
    _ ≤ (A₁ + A₂) + (C₁ + C₂) * x ^ 2 := by linarith [hu' x hx t ht, hv' x hx t ht]
    _ ≤ (|A₁ + A₂| + 2 * |C₁ + C₂|) * Real.exp (1 * x) := by
        rw [one_mul]; exact quadratic_le_exp _ _ hx

end Heat
