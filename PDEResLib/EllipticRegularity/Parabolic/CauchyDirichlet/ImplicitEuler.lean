import PDEResLib.EllipticRegularity.Elliptic.ClassicalDirichlet.LipschitzEstimate

/-!
# The implicit Euler scheme for the heat equation

For a step `h > 0`, the scheme for `∂ₜu = Δu − u + f` with zero boundary values and data which
vanish up to the time zero determines `u(t)` for every time `t` by the Dirichlet problem

`u(t) − Δu(t) + (u(t) − u(t − h))/h = f(t)`.

By the maximum principle the solution is bounded by the maximum of `|f|`, uniformly in `h`. The
scheme is linear and commutes with translations in time. Hence the same bound applies to differences
and to Taylor remainders, and gives all estimates which are needed for the limit `h → 0`.

## Main definitions

* `IsResolvent α Ω μ g w`: the solution `w ∈ C^{2,α}(Ω)` of `μ w − Δw = g` with zero boundary
  values.
* `IsEuler α Ω h f u`: the solutions of the scheme.

## Main results

* `exists_isEuler`: existence of the solutions.
* `IsEuler.abs_le`: the bound by the maximum of `|f|`.
* `IsEuler.abs_sub_le_of_steps`: the difference of the solutions for two steps.

## References

* E. Rothe, *Zweidimensionale parabolische Randwertaufgaben als Grenzfall eindimensionaler
  Randwertaufgaben*, Mathematische Annalen 102 (1930), 650–670.
-/

open Metric Set Filter Bornology TopologicalSpace
open scoped Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+} {α : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {Ω : Opens (𝔼 d)}

/-! ### The resolvent of the Laplace operator -/

/-- The function `w ∈ C^{2,α}(Ω)` solves `μ w − Δw = g` in `Ω` with zero boundary values. -/
structure IsResolvent (α : ℝ) (Ω : Opens (𝔼 d)) (μ : ℝ) (g w : (𝔼 d) → ℝ) : Prop where
  /-- The equation. -/
  isClassicalSolution : EllipticRegularity.IsClassicalSolution Ω
    (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 (fun _ ↦ -μ) (fun x ↦ -g x) w
  /-- The regularity up to the boundary. -/
  exists_bound : ∃ K, HolderTwoBound α K w Ω
  /-- The boundary values. -/
  tendsto_zero : ∀ x ∈ frontier (Ω : Set (𝔼 d)), Tendsto w (𝓝[Ω] x) (𝓝 0)

namespace IsResolvent

variable {μ ν S k : ℝ} {g g' w w' : (𝔼 d) → ℝ}

/-- The equation in terms of the elliptic operator. -/
theorem operator_eq (h : IsResolvent α Ω μ g w) {x : 𝔼 d} (hx : x ∈ Ω) :
    ellipticOperator (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 (fun _ ↦ -μ) w x = -g x :=
  h.isClassicalSolution.equation x hx

/-- Only the values in `Ω` are relevant. -/
theorem congr (h : IsResolvent α Ω μ g w) (hg : EqOn g' g Ω) (hw : EqOn w' w Ω) :
    IsResolvent α Ω μ g' w' := by
  have h1 : EqOn (fderiv ℝ w') (fderiv ℝ w) Ω := fun x hx ↦
    (hw.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx)).fderiv_eq
  have h2 : EqOn (fderiv ℝ (fderiv ℝ w')) (fderiv ℝ (fderiv ℝ w)) Ω := fun x hx ↦
    (h1.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx)).fderiv_eq
  refine ⟨⟨h.isClassicalSolution.contDiffOn.congr hw, fun x hx ↦ ?_⟩, ?_, fun x hx ↦ ?_⟩
  · rw [h2 hx, h1 hx, hw hx, hg hx]
    exact h.isClassicalSolution.equation x hx
  · obtain ⟨K, hK⟩ := h.exists_bound
    exact ⟨K, hK.congr Ω.isOpen hw⟩
  · exact (h.tendsto_zero x hx).congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ (hw hy).symm)

/-- Linear combinations. -/
theorem add_smul (h : IsResolvent α Ω μ g w) (h' : IsResolvent α Ω μ g' w') (k : ℝ) :
    IsResolvent α Ω μ (fun x ↦ g x + k • g' x) fun x ↦ w x + k • w' x := by
  obtain ⟨K, hK⟩ := h.exists_bound
  obtain ⟨K', hK'⟩ := h'.exists_bound
  have h1 : ContDiffOn ℝ 2 (fun x ↦ k • w' x) (Ω : Set (𝔼 d)) :=
    h'.isClassicalSolution.contDiffOn.const_smul k
  have h2 : HolderTwoBound α (K + |k| * K') (fun x ↦ w x + k • w' x) Ω :=
    hK.add Ω.isOpen h.isClassicalSolution.contDiffOn h1 (hK'.const_smul k)
  have h3 : ∀ x ∈ Ω, ellipticOperator (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 (fun _ ↦ -μ)
      (fun x ↦ w x + k • w' x) x = -(g x + k • g' x) := fun x hx ↦ by
    rw [ellipticOperator_add Ω.isOpen h.isClassicalSolution.contDiffOn h1 hx,
      ellipticOperator_smul, h.operator_eq hx, h'.operator_eq hx, smul_eq_mul, smul_eq_mul]
    ring
  have h4 : EllipticRegularity.IsClassicalSolution Ω (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0
      (fun _ ↦ -μ) (fun x ↦ -(g x + k • g' x)) fun x ↦ w x + k • w' x :=
    { contDiffOn := h.isClassicalSolution.contDiffOn.add h1
      equation := h3 }
  exact { isClassicalSolution := h4
          exists_bound := ⟨_, h2⟩
          tendsto_zero := fun x hx ↦ by
            simpa using (h.tendsto_zero x hx).add ((h'.tendsto_zero x hx).const_smul k) }

/-- A change of the parameter. -/
theorem change_parameter (h : IsResolvent α Ω μ g w) (ν : ℝ) :
    IsResolvent α Ω ν (fun x ↦ g x + (ν - μ) * w x) w := by
  refine ⟨⟨h.isClassicalSolution.contDiffOn, fun x hx ↦ ?_⟩, h.exists_bound, h.tendsto_zero⟩
  have h1 := h.isClassicalSolution.equation x hx
  linarith

/-- The one-sided bound. -/
private theorem le_div (hΩb : IsBounded (Ω : Set (𝔼 d))) (hμ : 0 < μ) (hS : 0 ≤ S)
    (h : IsResolvent α Ω μ g w) (hg : ∀ x ∈ Ω, g x ≤ S) {x : 𝔼 d} (hx : x ∈ Ω) :
    w x ≤ S / μ := by
  have : Nonempty (Fin d) := ⟨⟨0, d.pos⟩⟩
  obtain ⟨C, -, hmax⟩ := exists_le_of_neg_le_operator Ω.isOpen hΩb one_pos 0
  have e1 : ContDiffOn ℝ 2 (fun _ : 𝔼 d ↦ -(S / μ)) (Ω : Set (𝔼 d)) := contDiffOn_const
  have hop : ∀ y ∈ Ω, -(0 : ℝ) ≤ ellipticOperator (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0
      (fun _ ↦ -μ) (fun x ↦ w x + -(S / μ)) y := fun y hy ↦ by
    have h3 : ellipticOperator (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 (fun _ ↦ -μ)
        (fun _ ↦ -(S / μ)) y = S := by
      have h4 : fderiv ℝ (fun _ : 𝔼 d ↦ -(S / μ)) = 0 := funext fun x ↦ fderiv_const_apply _
      have h5 : fderiv ℝ (0 : (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) y = 0 := fderiv_const_apply _
      rw [ellipticOperator, h4, h5]
      simp only [hessianTrace, Pi.zero_apply, zero_apply, Finset.sum_const_zero, map_zero, add_zero,
        zero_add]
      field_simp
    rw [ellipticOperator_add Ω.isOpen h.isClassicalSolution.contDiffOn e1 hy, h.operator_eq hy, h3]
    linarith [hg y hy]
  have h1 := hmax (fun _ ↦ ContinuousLinearMap.id ℝ (𝔼 d)) 0 (fun _ ↦ -μ) _ 0 le_rfl
    (fun _ _ ξ ↦ by rw [one_mul]; exact (real_inner_self_eq_norm_sq ξ).ge) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by linarith) (h.isClassicalSolution.contDiffOn.add e1) hop (fun y hy ε hε ↦ by
      filter_upwards [(h.tendsto_zero y hy).eventually_lt_const hε] with z hz
      have : 0 ≤ S / μ := by positivity
      linarith) x hx
  linarith

/-- **The maximum principle**: `|w| ≤ max |g| / μ`. -/
theorem abs_le (hΩb : IsBounded (Ω : Set (𝔼 d))) (hμ : 0 < μ) (h : IsResolvent α Ω μ g w)
    (hg : ∀ x ∈ Ω, |g x| ≤ S) {x : 𝔼 d} (hx : x ∈ Ω) : |w x| ≤ S / μ := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (hg x hx)
  have h0 := (h.add_smul h (-1)).add_smul h (-1)
  have h1 := h0.le_div hΩb hμ hS (fun y hy ↦ by
    have := (_root_.abs_le.1 (hg y hy)).1
    simp only [smul_eq_mul]
    linarith) hx
  simp only [smul_eq_mul] at h1
  exact _root_.abs_le.2 ⟨by linarith,
    h.le_div hΩb hμ hS (fun y hy ↦ (le_abs_self _).trans (hg y hy)) hx⟩

end IsResolvent

section Estimates

/-- The identity is elliptic and symmetric. -/
private theorem id_bounds : (∀ ξ : 𝔼 d, 1 * ‖ξ‖ ^ 2 ≤
    inner ℝ (ContinuousLinearMap.id ℝ (𝔼 d) ξ) ξ) ∧ ∀ ξ η : 𝔼 d,
      inner ℝ (ContinuousLinearMap.id ℝ (𝔼 d) ξ) η = inner ℝ ξ (ContinuousLinearMap.id ℝ (𝔼 d) η) :=
  ⟨fun ξ ↦ by rw [one_mul]; exact (real_inner_self_eq_norm_sq ξ).ge, fun _ _ ↦ rfl⟩

/-- Constant functions as coefficients. -/
private theorem holderBound_const_of_le {G : Type*} [NormedAddCommGroup G] {v : G} {r : ℝ}
    (hv : ‖v‖ ≤ r) : HolderBound α r (fun _ : 𝔼 d ↦ v) (Ω : Set (𝔼 d)) :=
  (holderBound_const v).mono Subset.rfl hv

/-- **Existence for the resolvent equation.** -/
theorem exists_isResolvent (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α) (hα1 : α < 1)
    (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) {μ N : ℝ} (hμ : 0 ≤ μ) {g : (𝔼 d) → ℝ}
    (hg : HolderBound α N g Ω) : ∃ w, IsResolvent α Ω μ g w := by
  obtain ⟨w, h1, h2, h3⟩ := exists_isClassicalSolution_of_zero_boundary hΩb hα hα1 hbd one_pos
    (fun _ _ ↦ id_bounds.1) (fun _ _ ↦ id_bounds.2)
    (holderBound_const_of_le (r := 1 + μ)
      (ContinuousLinearMap.norm_id_le.trans (le_add_of_nonneg_right hμ)))
    (holderBound_const_of_le (v := (0 : 𝔼 d)) (by rw [norm_zero]; positivity))
    (holderBound_const_of_le (v := -μ) (by rw [norm_neg, Real.norm_of_nonneg hμ]; linarith))
    (fun _ _ ↦ neg_nonpos.2 hμ) hg.neg
  exact ⟨w, h1, h2, h3⟩

/-- **The bound in `C^{2,α}`** for the resolvent equation with `μ = 1`. -/
theorem exists_isResolvent_holderTwoBound (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α)
    (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) :
    ∃ C, 0 ≤ C ∧ ∀ (g w : (𝔼 d) → ℝ) (N : ℝ), IsResolvent α Ω 1 g w → HolderBound α N g Ω →
      HolderTwoBound α (C * N) w Ω := by
  obtain ⟨C, hC, h⟩ := exists_dirichlet_estimate hΩb hα hα1 hbd one_pos 1
  refine ⟨C, hC, fun g w N hw hg ↦ ?_⟩
  obtain ⟨K, hK⟩ := hw.exists_bound
  exact h _ _ _ _ w N K (fun _ _ ↦ id_bounds.1) (fun _ _ ↦ id_bounds.2)
    (holderBound_const_of_le ContinuousLinearMap.norm_id_le)
    (holderBound_const_of_le (v := (0 : 𝔼 d)) (by rw [norm_zero]; exact zero_le_one))
    (holderBound_const_of_le (v := (-1 : ℝ)) (by simp)) (fun _ _ ↦ by norm_num)
    hw.isClassicalSolution hK hw.tendsto_zero hg.neg

/-- **The Hölder bound for bounded data** for the resolvent equation with `μ = 1`. -/
theorem exists_isResolvent_holderBound (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α)
    (hα1 : α < 1) (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) :
    ∃ C, 0 ≤ C ∧ ∀ (g w : (𝔼 d) → ℝ) (S : ℝ), 0 ≤ S → IsResolvent α Ω 1 g w →
      (∀ x ∈ Ω, |g x| ≤ S) → HolderBound α (C * S) w Ω := by
  obtain ⟨C, hC, h⟩ := exists_lipschitz_bound hΩb hα hα1 hbd one_pos id_bounds.1 id_bounds.2
    (c₀ := -1) (by norm_num)
  obtain ⟨D, hD⟩ := hΩb.exists_norm_le
  set D' := 2 * |D| with hD'
  have hD0 : 0 ≤ D' := by positivity
  refine ⟨1 + C * D' ^ (1 - α), by positivity, fun g w S hS hw hg ↦ ⟨by positivity, fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_⟩⟩
  · have h1 := hw.abs_le hΩb one_pos hg hx
    rw [div_one] at h1
    refine h1.trans (le_mul_of_one_le_left hS (le_add_of_nonneg_right (by positivity)))
  · have h1 := h _ w S hS hw.isClassicalSolution (fun x hx ↦ by rw [abs_neg]; exact hg x hx)
      hw.tendsto_zero x hx y hy
    have h2 : dist x y ≤ D' := by
      rw [dist_eq_norm, hD']
      linarith [norm_sub_le x y, hD x hx, hD y hy, le_abs_self D]
    have h3 : dist x y ≤ D' ^ (1 - α) * dist x y ^ α := by
      rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h4 | h4
      · rw [← h4]
        positivity
      calc dist x y = dist x y ^ (1 - α) * dist x y ^ α := by
            rw [← Real.rpow_add h4, sub_add_cancel, Real.rpow_one]
        _ ≤ _ := by gcongr
    refine h1.trans ?_
    calc C * S * dist x y ≤ C * S * (D' ^ (1 - α) * dist x y ^ α) := by gcongr
      _ = C * D' ^ (1 - α) * S * dist x y ^ α := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left zero_le_one

end Estimates

/-! ### The scheme -/

/-- The functions `u(t)` solve the implicit Euler scheme with the step `h` for
`∂ₜu = Δu − u + f`, with zero boundary values, and vanish up to the time zero. -/
structure IsEuler (α : ℝ) (Ω : Opens (𝔼 d)) (h : ℝ) (f u : ℝ → (𝔼 d) → ℝ) : Prop where
  /-- The initial condition. -/
  eq_zero : ∀ t ≤ 0, ∀ x ∈ Ω, u t x = 0
  /-- The equation at every time. -/
  step : ∀ t, IsResolvent α Ω (1 + 1 / h) (fun x ↦ f t x + 1 / h * u (t - h) x) (u t)

namespace IsEuler

variable {h k S B s : ℝ} {f g u v : ℝ → (𝔼 d) → ℝ}

/-- **The bound of the scheme** by the maximum of `|f|`, uniform in the step and in time. -/
theorem abs_le (hΩb : IsBounded (Ω : Set (𝔼 d))) (hh : 0 < h) (hu : IsEuler α Ω h f u)
    (hf : ∀ t, ∀ x ∈ Ω, |f t x| ≤ S) (t : ℝ) {x : 𝔼 d} (hx : x ∈ Ω) : |u t x| ≤ S := by
  have key : ∀ n : ℕ, ∀ t ≤ n * h, ∀ x ∈ Ω, |u t x| ≤ S := by
    intro n
    induction n with
    | zero =>
      intro t ht x hx
      rw [hu.eq_zero t (by simpa using ht) x hx, abs_zero]
      exact (abs_nonneg _).trans (hf t x hx)
    | succ n ih =>
      intro t ht x hx
      have h1 := (hu.step t).abs_le (S := S + 1 / h * S) hΩb (by positivity) (fun y hy ↦ by
        refine (abs_add_le _ _).trans (add_le_add (hf t y hy) ?_)
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h)]
        gcongr
        exact ih (t - h) (by push_cast at ht; linarith) y hy) hx
      refine h1.trans_eq ?_
      field_simp
  obtain ⟨n, hn⟩ := exists_nat_ge (t / h)
  exact key n t ((div_le_iff₀ hh).1 hn) x hx

/-- Only the values in `Ω` are relevant. -/
theorem congr (hu : IsEuler α Ω h f u) (hg : ∀ t, EqOn (g t) (f t) Ω) : IsEuler α Ω h g u :=
  ⟨hu.eq_zero, fun t ↦ (hu.step t).congr (fun x hx ↦ by simp only [hg t hx]) fun _ _ ↦ rfl⟩

/-- Linear combinations. -/
theorem add_smul (hu : IsEuler α Ω h f u) (hv : IsEuler α Ω h g v) (c : ℝ) :
    IsEuler α Ω h (fun t x ↦ f t x + c • g t x) fun t x ↦ u t x + c • v t x := by
  refine ⟨fun t ht x hx ↦ by simp [hu.eq_zero t ht x hx, hv.eq_zero t ht x hx], fun t ↦ ?_⟩
  refine ((hu.step t).add_smul (hv.step t) c).congr (fun x _ ↦ ?_) fun _ _ ↦ rfl
  simp only [smul_eq_mul]
  ring

/-- Translations to later times. -/
theorem shift (hu : IsEuler α Ω h f u) (hs : 0 ≤ s) :
    IsEuler α Ω h (fun t ↦ f (t - s)) fun t ↦ u (t - s) := by
  refine ⟨fun t ht ↦ hu.eq_zero (t - s) (by linarith), fun t ↦ ?_⟩
  have h1 := hu.step (t - s)
  rwa [sub_right_comm] at h1

/-- The equation in the form `u(t) − Δu(t) = f(t) − (u(t) − u(t − h))/h`. -/
theorem isResolvent_one (hu : IsEuler α Ω h f u) (t : ℝ) :
    IsResolvent α Ω 1 (fun x ↦ f t x - 1 / h * (u t x - u (t - h) x)) (u t) :=
  ((hu.step t).change_parameter 1).congr (fun x _ ↦ by ring) fun _ _ ↦ rfl

/-- A solution of the scheme with the step `k` solves the scheme with the step `h` for the data
which are corrected by the difference of the difference quotients. -/
theorem change_step (hu : IsEuler α Ω k f u) (h : ℝ) :
    IsEuler α Ω h (fun t x ↦ f t x + (1 / h * (u t x - u (t - h) x) -
      1 / k * (u t x - u (t - k) x))) u :=
  ⟨hu.eq_zero, fun t ↦ ((hu.step t).change_parameter (1 + 1 / h)).congr (fun x _ ↦ by ring)
    fun _ _ ↦ rfl⟩

/-- **The Taylor remainder.** If `|f(t) − f(t − s) − s g(t)| ≤ B`, then the solutions `u` and `v`
for `f` and `g` satisfy the same inequality. -/
theorem abs_taylor_le (hΩb : IsBounded (Ω : Set (𝔼 d))) (hh : 0 < h) (hu : IsEuler α Ω h f u)
    (hv : IsEuler α Ω h g v) (hs : 0 ≤ s)
    (hf : ∀ t, ∀ x ∈ Ω, |f t x - f (t - s) x - s * g t x| ≤ B) (t : ℝ) {x : 𝔼 d} (hx : x ∈ Ω) :
    |u t x - u (t - s) x - s * v t x| ≤ B := by
  have h1 := (hu.add_smul (hu.shift hs) (-1)).add_smul hv (-s)
  have h2 := h1.abs_le (S := B) hΩb hh (fun t x hx ↦ by
    have := hf t x hx
    simp only [smul_eq_mul, neg_mul, one_mul]
    rwa [← sub_eq_add_neg, ← sub_eq_add_neg]) t hx
  simp only [smul_eq_mul, neg_mul, one_mul] at h2
  rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at h2

/-- **The increments in time.** If `|f(t) − f(t − s)| ≤ B`, then `|u(t) − u(t − s)| ≤ B`. -/
theorem abs_sub_shift_le (hΩb : IsBounded (Ω : Set (𝔼 d))) (hh : 0 < h) (hu : IsEuler α Ω h f u)
    (hs : 0 ≤ s) (hf : ∀ t, ∀ x ∈ Ω, |f t x - f (t - s) x| ≤ B) (t : ℝ) {x : 𝔼 d} (hx : x ∈ Ω) :
    |u t x - u (t - s) x| ≤ B := by
  have h2 := (hu.add_smul (hu.shift hs) (-1)).abs_le (S := B) hΩb hh (fun t x hx ↦ by
    have := hf t x hx
    simp only [smul_eq_mul, neg_mul, one_mul]
    rwa [← sub_eq_add_neg]) t hx
  simp only [smul_eq_mul, neg_mul, one_mul] at h2
  rwa [← sub_eq_add_neg] at h2

/-- The difference quotient with the step of the scheme is close to the solution for the time
derivative of the data. -/
theorem abs_diffQuot_sub_le (hΩb : IsBounded (Ω : Set (𝔼 d))) (hh : 0 < h)
    (hu : IsEuler α Ω h f u) (hv : IsEuler α Ω h g v) (hs : 0 < s)
    (hf : ∀ t, ∀ x ∈ Ω, |f t x - f (t - s) x - s * g t x| ≤ B * s ^ 2) (t : ℝ) {x : 𝔼 d}
    (hx : x ∈ Ω) : |1 / s * (u t x - u (t - s) x) - v t x| ≤ B * s := by
  have h1 := hu.abs_taylor_le hΩb hh hv hs.le hf t hx
  have h2 : 1 / s * (u t x - u (t - s) x) - v t x =
      1 / s * (u t x - u (t - s) x - s * v t x) := by field_simp
  rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 1 / s)]
  calc 1 / s * |u t x - u (t - s) x - s * v t x| ≤ 1 / s * (B * s ^ 2) := by gcongr
    _ = _ := by field_simp

/-- **Comparison of two steps.** The solutions for the steps `h` and `k` differ by at most
`B (h + k)`, where `B` bounds the Taylor remainder of the data divided by `s²`. -/
theorem abs_sub_le_of_steps (hΩb : IsBounded (Ω : Set (𝔼 d))) (hh : 0 < h) (hk : 0 < k)
    {u' : ℝ → (𝔼 d) → ℝ} (hu : IsEuler α Ω h f u) (hu' : IsEuler α Ω k f u')
    (hv : IsEuler α Ω k g v)
    (hf : ∀ s, 0 < s → ∀ t, ∀ x ∈ Ω, |f t x - f (t - s) x - s * g t x| ≤ B * s ^ 2) (t : ℝ)
    {x : 𝔼 d} (hx : x ∈ Ω) : |u t x - u' t x| ≤ B * (h + k) := by
  have h2 := (hu.add_smul (hu'.change_step h) (-1)).abs_le (S := B * (h + k)) hΩb hh
    (fun t x hx ↦ by
      have h3 := hu'.abs_diffQuot_sub_le hΩb hk hv hh (hf h hh) t hx
      have h4 := hu'.abs_diffQuot_sub_le hΩb hk hv hk (hf k hk) t hx
      set a := 1 / h * (u' t x - u' (t - h) x) with ha
      set b := 1 / k * (u' t x - u' (t - k) x) with hb
      have h5 : f t x + (-1 : ℝ) • (f t x + (a - b)) = (b - v t x) - (a - v t x) := by
        rw [smul_eq_mul]
        ring
      rw [h5]
      refine (abs_sub _ _).trans ?_
      linarith) t hx
  simp only [smul_eq_mul, neg_mul, one_mul] at h2
  rwa [← sub_eq_add_neg] at h2

end IsEuler

/-- **Existence for the implicit Euler scheme.** -/
theorem exists_isEuler (hΩb : IsBounded (Ω : Set (𝔼 d))) (hα : 0 < α) (hα1 : α < 1)
    (hbd : HasHolderBoundary 2 α (Ω : Set (𝔼 d))) {h : ℝ} (hh : 0 < h) {f : ℝ → (𝔼 d) → ℝ}
    (hf : ∀ t, ∃ N, HolderBound α N (f t) Ω) (hf0 : ∀ t ≤ 0, ∀ x ∈ Ω, f t x = 0) :
    ∃ u, IsEuler α Ω h f u := by
  have hres : ∀ g : (𝔼 d) → ℝ, ∃ w, (∃ N, HolderBound α N g Ω) →
      IsResolvent α Ω (1 + 1 / h) g w := fun g ↦ by
    by_cases hg : ∃ N, HolderBound α N g Ω
    · obtain ⟨N, hN⟩ := hg
      obtain ⟨w, hw⟩ := exists_isResolvent hΩb hα hα1 hbd (by positivity : 0 ≤ 1 + 1 / h) hN
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h ↦ (hg h).elim⟩
  choose R hR using hres
  -- the values after `n` steps
  let V : ℕ → ℝ → (𝔼 d) → ℝ := fun n ↦
    n.rec (fun _ _ ↦ 0) fun _ W t ↦ R fun x ↦ f t x + 1 / h * W (t - h) x
  have hV0 : ∀ t, V 0 t = fun _ ↦ 0 := fun _ ↦ rfl
  have hVs : ∀ n t, V (n + 1) t = R fun x ↦ f t x + 1 / h * V n (t - h) x := fun _ _ ↦ rfl
  have hVb : ∀ n t, ∃ N, HolderBound α N (V n t) Ω := by
    intro n
    induction n with
    | zero => exact fun t ↦ ⟨_, holderBound_const 0⟩
    | succ n ih =>
      intro t
      obtain ⟨N, hN⟩ := hf t
      obtain ⟨N', hN'⟩ := ih (t - h)
      obtain ⟨K, hK⟩ := (hR _ ⟨_, hN.add (hN'.const_smul (1 / h))⟩).exists_bound
      exact ⟨K, by rw [hVs]; exact hK.zero⟩
  refine ⟨fun t ↦ V ⌈t / h⌉₊ t, fun t ht x _ ↦ ?_, fun t ↦ ?_⟩
  · rw [Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg ht hh.le), hV0]
  have h1 : (t - h) / h = t / h - 1 := by field_simp
  have h2 : ⌈(t - h) / h⌉₊ = ⌈t / h⌉₊ - 1 := by rw [h1, Nat.ceil_sub_one]
  rcases le_or_gt t 0 with ht | ht
  · have h3 : ⌈t / h⌉₊ = 0 := Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg ht hh.le)
    have h4 : IsResolvent α Ω (1 + 1 / h) (fun _ ↦ 0) fun _ ↦ (0 : ℝ) := by
      have h5 := hR (fun _ ↦ 0) ⟨_, holderBound_const 0⟩
      exact (h5.add_smul h5 (-1)).congr (fun x _ ↦ by simp) fun x _ ↦ by simp
    refine h4.congr (fun x hx ↦ ?_) fun x _ ↦ ?_
    · simp only [h2, h3, Nat.zero_sub, hV0, hf0 t ht x hx, mul_zero, add_zero]
    · simp only [h3, hV0]
  · obtain ⟨n, hn⟩ : ∃ n, ⌈t / h⌉₊ = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (by positivity)).ne'
    simp only [h2, hn, Nat.add_sub_cancel, hVs]
    obtain ⟨N, hN⟩ := hf t
    obtain ⟨N', hN'⟩ := hVb n (t - h)
    exact hR _ ⟨_, hN.add (hN'.const_smul (1 / h))⟩

end EllipticRegularity.Parabolic
