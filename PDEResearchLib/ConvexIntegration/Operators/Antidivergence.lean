import PDEResearchLib.ConvexIntegration.Torus.Primitive

/-!
# An antidivergence operator on the torus `𝕋^d`

For a smooth periodic `h : ℝ^d → ℝ` we build a smooth periodic vector field `antidiv h` with

  `div (antidiv h) = h − ⨍ h`

(`div_antidiv`), by iterating the one-dimensional antiderivative over the coordinates: with
`A_k h` the average of `h` over the first `k` coordinates (`avgUpTo k h`), the `j`-th component is

  `(antidiv h)ⱼ = prim j (A_j h − A_{j+1} h)`,

so that `∂ⱼ (antidiv h)ⱼ = A_j h − A_{j+1} h` telescopes to `A_0 h − A_d h = h − ⨍ h`. Each
`A_j h − A_{j+1} h` has zero `j`-average, which makes the primitive periodic.

This elementary construction replaces the Green's-function antidivergence `∇Δ⁻¹` of
Modena–Székelyhidi (§2.2): it satisfies the same bounds they use,

* `eLpNorm_antidiv_apply_le`: `‖(antidiv h)ⱼ‖_{L^p} ≤ 2 ‖h‖_{L^p}`,
* `eLpNorm_pd_antidiv_apply_le`: `‖∂ᵢ (antidiv h)ⱼ‖_{L^p} ≤ 2 (‖h‖_{L^p} + ‖∂ᵢ h‖_{L^p})`,

and the scaling identity `antidiv (h(n ·)) = n⁻¹ (antidiv h)(n ·)` for `n ∈ ℕ`
(`antidiv_comp_nsmul`), which is all that Lemmas 2.2–2.3 of the paper need (the Calderón–Zygmund
estimate (23) is never used).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Torus

variable {d : ℕ}

/-! ### Iterated averages over the first `k` coordinates -/

/-- The average of `h` over the coordinates `0, …, k-1`. -/
noncomputable def avgUpTo : ℕ → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)
  | 0, h => h
  | k + 1, h => if hk : k < d then avg (⟨k, hk⟩ : Fin d) (avgUpTo k h) else avgUpTo k h

/-- `avgUpTo 0 h` equals `h`. -/
@[simp] lemma avgUpTo_zero (h : (Fin d → ℝ) → ℝ) : avgUpTo 0 h = h := rfl

/-- If `k < d`, then `avgUpTo (k + 1) h` equals `avg (⟨k, hk⟩ : Fin d) (avgUpTo k h)`. -/
lemma avgUpTo_succ_of_lt {k : ℕ} (hk : k < d) (h : (Fin d → ℝ) → ℝ) :
    avgUpTo (k + 1) h = avg (⟨k, hk⟩ : Fin d) (avgUpTo k h) := by
  simp [avgUpTo, hk]

/-- If `d ≤ k`, then `avgUpTo (k + 1) h` equals `avgUpTo k h`. -/
lemma avgUpTo_succ_of_le {k : ℕ} (hk : d ≤ k) (h : (Fin d → ℝ) → ℝ) :
    avgUpTo (k + 1) h = avgUpTo k h := by
  simp [avgUpTo, not_lt.2 hk]

/-- `avgUpTo (j + 1) h` equals `avg j (avgUpTo j h)`. -/
lemma avgUpTo_fin_succ (j : Fin d) (h : (Fin d → ℝ) → ℝ) :
    avgUpTo (j + 1) h = avg j (avgUpTo j h) := by
  rw [avgUpTo_succ_of_lt j.2]

section avgUpTo

variable {h : (Fin d → ℝ) → ℝ}

/-- If `h` is periodic, then `Torus.avgUpTo k h` is periodic. -/
theorem IsPeriodic.avgUpTo (hh : IsPeriodic h) (k : ℕ) : IsPeriodic (Torus.avgUpTo k h) := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    by_cases hk : k < d
    · rw [avgUpTo_succ_of_lt hk]; exact ih.avg _
    · rw [avgUpTo_succ_of_le (not_lt.1 hk)]; exact ih

/-- If `h` is continuous, then `avgUpTo k h` is continuous. -/
theorem continuous_avgUpTo (hc : Continuous h) (k : ℕ) : Continuous (avgUpTo k h) := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    by_cases hk : k < d
    · rw [avgUpTo_succ_of_lt hk]; exact continuous_avg ih _
    · rw [avgUpTo_succ_of_le (not_lt.1 hk)]; exact ih

/-- If `h` is of differentiability order `n`, then `avgUpTo k h` is of differentiability order
`n`. -/
theorem contDiff_avgUpTo {n : ℕ} (hc : ContDiff ℝ n h) (k : ℕ) : ContDiff ℝ n (avgUpTo k h) := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    by_cases hk : k < d
    · rw [avgUpTo_succ_of_lt hk]; exact contDiff_avg ih _
    · rw [avgUpTo_succ_of_le (not_lt.1 hk)]; exact ih

/-- If `h` is smooth, then `avgUpTo k h` is smooth. -/
theorem contDiff_avgUpTo_smooth (hc : ContDiff ℝ ∞ h) (k : ℕ) : ContDiff ℝ ∞ (avgUpTo k h) :=
  contDiff_infty.2 fun n => contDiff_avgUpTo (hc.of_le (by exact_mod_cast le_top)) k

/-- Iterated averages commute with partial derivatives. -/
theorem pd_avgUpTo (hc : ContDiff ℝ 1 h) (i : Fin d) (k : ℕ) :
    pd i (avgUpTo k h) = avgUpTo k (pd i h) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < d
    · rw [avgUpTo_succ_of_lt hk, avgUpTo_succ_of_lt hk, pd_avg (contDiff_avgUpTo hc k), ih]
    · rw [avgUpTo_succ_of_le (not_lt.1 hk), avgUpTo_succ_of_le (not_lt.1 hk), ih]

/-- Assume `h` is periodic, `h` is continuous, `1 ≤ p`, and `p ≠ ⊤`. Then the $L^{p}$ seminorm of
`avgUpTo k h` for `vol (Fin d)` is bounded above by the $L^{p}$ seminorm of `h` for `vol (Fin d)`.
-/
theorem eLpNorm_avgUpTo_le (hh : IsPeriodic h) (hc : Continuous h) {p : ENNReal} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (k : ℕ) :
    eLpNorm (avgUpTo k h) p (vol (Fin d)) ≤ eLpNorm h p (vol (Fin d)) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    by_cases hk : k < d
    · rw [avgUpTo_succ_of_lt hk]
      exact (eLpNorm_avg_le (hh.avgUpTo k) (continuous_avgUpTo hc k) hp hp' _).trans ih
    · rw [avgUpTo_succ_of_le (not_lt.1 hk)]; exact ih

/-- If `h` is periodic and `h` is continuous, then `∫ x, avgUpTo k h x ∂(vol (Fin d))` is the
integral `∫ x, h x ∂(vol (Fin d))`. -/
theorem integral_avgUpTo (hh : IsPeriodic h) (hc : Continuous h) (k : ℕ) :
    ∫ x, avgUpTo k h x ∂(vol (Fin d)) = ∫ x, h x ∂(vol (Fin d)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < d
    · rw [avgUpTo_succ_of_lt hk, integral_avg (hh.avgUpTo k) (continuous_avgUpTo hc k), ih]
    · rw [avgUpTo_succ_of_le (not_lt.1 hk)]; exact ih

/-- `avgUpTo k h` does not depend on the coordinates `i < k`. -/
theorem avgUpTo_add_smul_unitVec (hh : IsPeriodic h) {k : ℕ} {i : Fin d} (hi : i.val < k)
    (x : Fin d → ℝ) (s : ℝ) : avgUpTo k h (x + s • unitVec i) = avgUpTo k h x := by
  induction k generalizing x with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    by_cases hk : k < d
    · rw [avgUpTo_succ_of_lt hk]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hik | hik
      · unfold avg
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only
        rw [add_right_comm, ih hik]
      · have : i = ⟨k, hk⟩ := Fin.ext hik
        subst this
        exact avg_add_smul_unitVec (hh.avgUpTo k) x s
    · rw [avgUpTo_succ_of_le (not_lt.1 hk)]
      exact ih (lt_of_lt_of_le i.2 (not_lt.1 hk)) x

/-- A function invariant under all coordinate translations is constant. -/
lemma apply_eq_apply_zero_of_forall_add_smul_unitVec {g : (Fin d → ℝ) → ℝ}
    (hg : ∀ (i : Fin d) (y : Fin d → ℝ) (s : ℝ), g (y + s • unitVec i) = g y) (x : Fin d → ℝ) :
    g x = g 0 := by
  have key : ∀ (s : Finset (Fin d)) (y : Fin d → ℝ),
      g (y + ∑ i ∈ s, x i • unitVec i) = g y := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro y; simp
    | insert a s ha ih =>
      intro y
      rw [Finset.sum_insert ha, add_comm (x a • unitVec a), ← add_assoc, hg, ih]
  have hx : ∑ i, x i • unitVec i = x := by
    ext k; simp [unitVec_apply, Finset.sum_ite_eq']
  have := key Finset.univ 0
  rwa [hx, zero_add] at this

/-- The full average is the mean of `h` over the torus. -/
theorem avgUpTo_eq_integral (hh : IsPeriodic h) (hc : Continuous h) (x : Fin d → ℝ) :
    avgUpTo d h x = ∫ y, h y ∂(vol (Fin d)) := by
  have hconst : ∀ y, avgUpTo d h y = avgUpTo d h 0 := fun y =>
    apply_eq_apply_zero_of_forall_add_smul_unitVec
      (fun i y s => avgUpTo_add_smul_unitVec hh i.2 y s) y
  have hint := integral_avgUpTo hh hc d
  rw [hconst x, ← hint, integral_congr_ae (Eventually.of_forall hconst), integral_const]
  simp [measureReal_def, vol]

end avgUpTo

/-! ### The antidivergence -/

/-- The `j`-th coefficient `A_j h − A_{j+1} h` (zero `j`-average). -/
noncomputable def antidivCoeff (h : (Fin d → ℝ) → ℝ) (j : Fin d) : (Fin d → ℝ) → ℝ :=
  avgUpTo j h - avgUpTo (j + 1) h

/-- The antidivergence `antidiv h`, with `(antidiv h)ⱼ = prim j (A_j h − A_{j+1} h)`. -/
noncomputable def antidiv (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j => prim j (antidivCoeff h j) x

section antidiv

variable {h : (Fin d → ℝ) → ℝ}

/-- If `h` is periodic, then `Torus.antidivCoeff h j` is periodic. -/
theorem IsPeriodic.antidivCoeff (hh : IsPeriodic h) (j : Fin d) :
    IsPeriodic (Torus.antidivCoeff h j) :=
  (hh.avgUpTo _).sub (hh.avgUpTo _)

/-- If `h` is continuous, then `antidivCoeff h j` is continuous. -/
theorem continuous_antidivCoeff (hc : Continuous h) (j : Fin d) :
    Continuous (antidivCoeff h j) :=
  (continuous_avgUpTo hc _).sub (continuous_avgUpTo hc _)

/-- If `h` is of differentiability order `n`, then `antidivCoeff h j` is of differentiability
order `n`. -/
theorem contDiff_antidivCoeff {n : ℕ} (hc : ContDiff ℝ n h) (j : Fin d) :
    ContDiff ℝ n (antidivCoeff h j) :=
  (contDiff_avgUpTo hc _).sub (contDiff_avgUpTo hc _)

/-- The coefficients have zero `j`-average. -/
theorem avg_antidivCoeff (hh : IsPeriodic h) (hc : Continuous h) (j : Fin d) (x : Fin d → ℝ) :
    avg j (antidivCoeff h j) x = 0 := by
  unfold antidivCoeff
  rw [avgUpTo_fin_succ, avg_sub (continuous_avgUpTo hc _) (continuous_avg (continuous_avgUpTo hc _) _),
    avg_avg (hh.avgUpTo _)]
  simp

/-- If `h` is continuously differentiable, then the partial derivative of `antidivCoeff h j` in
direction `i` equals `antidivCoeff (pd i h) j`. -/
theorem pd_antidivCoeff (hc : ContDiff ℝ 1 h) (i j : Fin d) :
    pd i (antidivCoeff h j) = antidivCoeff (pd i h) j := by
  unfold antidivCoeff
  rw [pd_sub ((contDiff_avgUpTo hc _).differentiable one_ne_zero)
    ((contDiff_avgUpTo hc _).differentiable one_ne_zero), pd_avgUpTo hc, pd_avgUpTo hc]

/-- Assume `h` is periodic, `h` is continuous, `1 ≤ p`, and `p ≠ ⊤`. Then the $L^{p}$ seminorm of
`antidivCoeff h j` for `vol (Fin d)` is bounded above by `2 * eLpNorm h p (vol (Fin d))`. -/
theorem eLpNorm_antidivCoeff_le (hh : IsPeriodic h) (hc : Continuous h) {p : ENNReal} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (j : Fin d) :
    eLpNorm (antidivCoeff h j) p (vol (Fin d)) ≤ 2 * eLpNorm h p (vol (Fin d)) := by
  unfold antidivCoeff
  calc eLpNorm (avgUpTo j h - avgUpTo (j + 1) h) p (vol (Fin d))
      ≤ eLpNorm (avgUpTo j h) p (vol (Fin d)) + eLpNorm (avgUpTo (j + 1) h) p (vol (Fin d)) :=
        eLpNorm_sub_le (continuous_avgUpTo hc _).aestronglyMeasurable
          (continuous_avgUpTo hc _).aestronglyMeasurable hp
    _ ≤ eLpNorm h p (vol (Fin d)) + eLpNorm h p (vol (Fin d)) :=
        add_le_add (eLpNorm_avgUpTo_le hh hc hp hp' _) (eLpNorm_avgUpTo_le hh hc hp hp' _)
    _ = 2 * eLpNorm h p (vol (Fin d)) := (two_mul _).symm

/-- If `h` is periodic and `h` is continuous, then `Torus.antidiv h` is periodic. -/
theorem IsPeriodic.antidiv (hh : IsPeriodic h) (hc : Continuous h) :
    IsPeriodic (Torus.antidiv h) :=
  IsPeriodic.pi fun j =>
    (hh.antidivCoeff j).prim (continuous_antidivCoeff hc j) (avg_antidivCoeff hh hc j)

/-- If `h` is continuous, then `antidiv h` is continuous. -/
theorem continuous_antidiv (hc : Continuous h) : Continuous (antidiv h) :=
  continuous_pi fun j => continuous_prim (continuous_antidivCoeff hc j) j

/-- If `h` is of differentiability order `n`, then `antidiv h` is of differentiability order `n`.
-/
theorem contDiff_antidiv {n : ℕ} (hc : ContDiff ℝ n h) : ContDiff ℝ n (antidiv h) :=
  contDiff_pi.2 fun j => contDiff_prim (contDiff_antidivCoeff hc j) j

/-- If `h` is smooth, then `antidiv h` is smooth. -/
theorem contDiff_antidiv_smooth (hc : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (antidiv h) :=
  contDiff_infty.2 fun n => contDiff_antidiv (hc.of_le (by exact_mod_cast le_top))

/-- Telescoping sum. -/
lemma sum_range_sub_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f k - f (k + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **The antidivergence equation**: `div (antidiv h) = h − ⨍ h`. -/
theorem div_antidiv (hh : IsPeriodic h) (hc : ContDiff ℝ 1 h) :
    div (antidiv h) = h - fun _ => ∫ y, h y ∂(vol (Fin d)) := by
  funext x
  unfold div
  have hcomp : ∀ j : Fin d, (fun y => antidiv h y j) = prim j (antidivCoeff h j) := fun j => rfl
  simp_rw [hcomp]
  have : ∀ j : Fin d, pd j (prim j (antidivCoeff h j)) x = antidivCoeff h j x := fun j => by
    rw [pd_prim_self (contDiff_antidivCoeff hc j)]
  simp_rw [this]
  unfold antidivCoeff
  simp only [Pi.sub_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => avgUpTo k h x - avgUpTo (k + 1) h x) d,
    sum_range_sub_succ, avgUpTo_zero, avgUpTo_eq_integral hh hc.continuous]

/-- For mean-zero `h`, `div (antidiv h) = h`. -/
theorem div_antidiv_of_integral_eq_zero (hh : IsPeriodic h) (hc : ContDiff ℝ 1 h)
    (h0 : ∫ y, h y ∂(vol (Fin d)) = 0) : div (antidiv h) = h := by
  rw [div_antidiv hh hc, h0]; ext x; simp

/-- `L^p` bound: `‖(antidiv h)ⱼ‖_{L^p} ≤ 2 ‖h‖_{L^p}`. -/
theorem eLpNorm_antidiv_apply_le (hh : IsPeriodic h) (hc : Continuous h) {p : ENNReal} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (j : Fin d) :
    eLpNorm (fun x => antidiv h x j) p (vol (Fin d)) ≤ 2 * eLpNorm h p (vol (Fin d)) :=
  (eLpNorm_prim_le (hh.antidivCoeff j) (continuous_antidivCoeff hc j) hp hp').trans
    (eLpNorm_antidivCoeff_le hh hc hp hp' j)

/-- `∂ᵢ (antidiv h)ⱼ` is the coefficient itself if `i = j`, and `(antidiv (∂ᵢ h))ⱼ` otherwise. -/
theorem pd_antidiv_apply (hc : ContDiff ℝ 1 h) (i j : Fin d) :
    pd i (fun x => antidiv h x j) =
      if i = j then antidivCoeff h j else fun x => antidiv (pd i h) x j := by
  have hcomp : (fun y => antidiv h y j) = prim j (antidivCoeff h j) := rfl
  rw [hcomp]
  split_ifs with hij
  · subst hij; exact pd_prim_self (contDiff_antidivCoeff hc i)
  · rw [pd_prim_of_ne (contDiff_antidivCoeff hc j) hij, pd_antidivCoeff hc]
    rfl

/-- Derivative bound: `‖∂ᵢ (antidiv h)ⱼ‖_{L^p} ≤ 2 (‖h‖_{L^p} + ‖∂ᵢ h‖_{L^p})`. -/
theorem eLpNorm_pd_antidiv_apply_le (hh : IsPeriodic h) (hc : ContDiff ℝ 1 h) {p : ENNReal}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (i j : Fin d) :
    eLpNorm (pd i fun x => antidiv h x j) p (vol (Fin d))
      ≤ 2 * (eLpNorm h p (vol (Fin d)) + eLpNorm (pd i h) p (vol (Fin d))) := by
  rw [pd_antidiv_apply hc i j]
  split_ifs with hij
  · subst hij
    calc eLpNorm (antidivCoeff h i) p (vol (Fin d)) ≤ 2 * eLpNorm h p (vol (Fin d)) :=
          eLpNorm_antidivCoeff_le hh hc.continuous hp hp' i
      _ ≤ 2 * (eLpNorm h p (vol (Fin d)) + eLpNorm (pd i h) p (vol (Fin d))) := by
          gcongr; exact le_self_add
  · calc eLpNorm (fun x => antidiv (pd i h) x j) p (vol (Fin d))
        ≤ 2 * eLpNorm (pd i h) p (vol (Fin d)) :=
          eLpNorm_antidiv_apply_le (hh.pd i) (continuous_pd hc le_rfl i) hp hp' j
      _ ≤ 2 * (eLpNorm h p (vol (Fin d)) + eLpNorm (pd i h) p (vol (Fin d))) := by
          gcongr; exact le_add_self

/-- The partial averages of the zero function vanish. -/
theorem avgUpTo_zero_fun (k : ℕ) : avgUpTo k (fun _ : Fin d → ℝ => (0 : ℝ)) = fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < d
    · rw [avgUpTo_succ_of_lt hk, ih]; exact avg_const 0 _
    · rw [avgUpTo_succ_of_le (not_lt.1 hk)]; exact ih

/-- `antidiv (fun _ : Fin d → ℝ => (0 : ℝ))` is given pointwise by `fun _ => 0`. -/
theorem antidiv_zero_fun : antidiv (fun _ : Fin d → ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext x j
  simp [antidiv, antidivCoeff, avgUpTo_zero_fun, prim]

/-- `antidiv (0 : (Fin d → ℝ) → ℝ)` vanishes. -/
theorem antidiv_zero : antidiv (0 : (Fin d → ℝ) → ℝ) = 0 := antidiv_zero_fun

end antidiv

/-! ### Scaling under dilations `x ↦ n x` -/

section scaling

variable {h : (Fin d → ℝ) → ℝ}

/-- `avg j (h(n ·)) = (avg j h)(n ·)` for `n ∈ ℕ`, `n ≠ 0`. -/
theorem avg_comp_nsmul (hh : IsPeriodic h) (hc : Continuous h) {n : ℕ} (hn : n ≠ 0) (j : Fin d) :
    avg j (fun x => h ((n : ℝ) • x)) = fun x => avg j h ((n : ℝ) • x) := by
  funext x
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold avg
  rw [setIntegral_Icc_eq_intervalIntegral, setIntegral_Icc_eq_intervalIntegral]
  have hg : Continuous fun t : ℝ => h ((n : ℝ) • x + t • unitVec j) :=
    hc.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hper : Function.Periodic (fun t : ℝ => h ((n : ℝ) • x + t • unitVec j)) 1 :=
    periodic_line hh _ j
  have h1 : (fun t : ℝ => h ((n : ℝ) • (x + t • unitVec j)))
      = fun t => h ((n : ℝ) • x + ((n : ℝ) * t) • unitVec j) := by
    funext t; rw [smul_add, smul_smul]
  rw [h1, intervalIntegral.integral_comp_mul_left (fun t => h ((n : ℝ) • x + t • unitVec j)) hn']
  have h2 := hper.intervalIntegral_add_zsmul_eq (n : ℤ) 0 (fun t₁ t₂ => hg.intervalIntegrable t₁ t₂)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at h2
  rw [mul_zero, mul_one, h2, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]

/-- Assume `h` is periodic, `h` is continuous, and `n ≠ 0`. Then `avgUpTo k (fun x => h ((n : ℝ) •
x))` is given pointwise by `fun x => avgUpTo k h ((n : ℝ) • x)`. -/
theorem avgUpTo_comp_nsmul (hh : IsPeriodic h) (hc : Continuous h) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    avgUpTo k (fun x => h ((n : ℝ) • x)) = fun x => avgUpTo k h ((n : ℝ) • x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < d
    · rw [avgUpTo_succ_of_lt hk, avgUpTo_succ_of_lt hk, ih,
        avg_comp_nsmul (hh.avgUpTo k) (continuous_avgUpTo hc k) hn]
    · rw [avgUpTo_succ_of_le (not_lt.1 hk), avgUpTo_succ_of_le (not_lt.1 hk), ih]

/-- `n • Function.update x j τ` equals `Function.update (n • x) j (n * τ)`. -/
lemma nsmul_update (n : ℝ) (x : Fin d → ℝ) (j : Fin d) (τ : ℝ) :
    n • Function.update x j τ = Function.update (n • x) j (n * τ) := by
  ext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [Function.update_of_ne hi]

/-- `prim j (g(n ·)) = n⁻¹ (prim j g)(n ·)` for `n ≠ 0`. -/
theorem prim_comp_nsmul {g : (Fin d → ℝ) → ℝ} {n : ℕ} (hn : n ≠ 0) (j : Fin d) (x : Fin d → ℝ) :
    prim j (fun y => g ((n : ℝ) • y)) x = (n : ℝ)⁻¹ * prim j g ((n : ℝ) • x) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold prim
  simp_rw [nsmul_update]
  rw [intervalIntegral.integral_comp_mul_left (fun τ => g (Function.update ((n : ℝ) • x) j τ)) hn']
  simp [smul_eq_mul]

/-- Assume `h` is periodic, `h` is continuous, and `n ≠ 0`. Then `antidivCoeff (fun x => h ((n :
ℝ) • x)) j` is given pointwise by `fun x => antidivCoeff h j ((n : ℝ) • x)`. -/
theorem antidivCoeff_comp_nsmul (hh : IsPeriodic h) (hc : Continuous h) {n : ℕ} (hn : n ≠ 0)
    (j : Fin d) :
    antidivCoeff (fun x => h ((n : ℝ) • x)) j = fun x => antidivCoeff h j ((n : ℝ) • x) := by
  unfold antidivCoeff
  rw [avgUpTo_comp_nsmul hh hc hn, avgUpTo_comp_nsmul hh hc hn]
  rfl

/-- **Scaling of the antidivergence**: `antidiv (h(n ·)) = n⁻¹ (antidiv h)(n ·)`. -/
theorem antidiv_comp_nsmul (hh : IsPeriodic h) (hc : Continuous h) {n : ℕ} (hn : n ≠ 0) :
    antidiv (fun x => h ((n : ℝ) • x)) = fun x => (n : ℝ)⁻¹ • antidiv h ((n : ℝ) • x) := by
  funext x j
  simp only [antidiv, Pi.smul_apply, smul_eq_mul]
  rw [antidivCoeff_comp_nsmul hh hc hn, prim_comp_nsmul hn]

end scaling

end Torus
