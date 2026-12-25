import PDE.Equations.Parabolic.MaximumPrinciples.HeatPositivityPropagation

/-!
# The strong maximum principle for the heat equation

Let `Ω ⊆ ℝⁿ` (`n ≥ 1`) be open and connected.

* `Parabolic.HeatPositivity.IsNonnegSupersolution Ω v d`: `v ≥ 0` is a supersolution of the heat
  equation on `Ω × (0,∞)` (`v` continuous on `Ω × (0,∞)`, `C²` in `x`, `∂ₜv = d ≥ Δv`).
* `IsNonnegSupersolution.pos_of_pos` (**strong minimum principle / propagation of positivity**):
  if `v(x₁, t₁) > 0` for some `x₁ ∈ Ω`, `t₁ > 0`, then `v(x, t) > 0` for **all** `x ∈ Ω` and all
  `t > t₁`. Proof: the one-window propagation lemma `positivity_propagation`
  (`PDE/Equations/Parabolic/MaximumPrinciples/HeatPositivityPropagation.lean`) is iterated in
  time (`pos_on_closedBall_of_pos`: positivity at a point at time `t'` spreads to the ball
  `B̄(x, 2ρ)` for all later times, as long as `B̄(x, 4ρ) ⊆ Ω`), and the set of points of `Ω` at
  which `v` is positive for all `t > t₁` is then open and relatively closed, hence all of `Ω` by
  connectedness.
* `IsHeatSubsolution Ω f d` and `strong_maximum_principle_heat`: a subsolution `f` of the heat
  equation on `Ω × (0,∞)` (`∂ₜf = d ≤ Δf`) with `f ≤ M` that attains the value `M` at some
  `(x₀, t₀)`, `x₀ ∈ Ω`, `t₀ > 0`, is identically `M` on `Ω × (0, t₀]`. (Apply the previous result
  to `v = M − f`.)
-/

open MeasureTheory Set Filter Topology Metric

namespace Parabolic.HeatPositivity

open Heat

variable {n : ℕ}

/-- **Nonnegative supersolution of the heat equation** on `Ω × (0,∞)`: `v` is continuous on
`Ω × (0,∞)`, `C²` in `x`, differentiable in `t` with `∂ₜv = d`, and `Δv ≤ d`, `v ≥ 0`. -/
structure IsNonnegSupersolution (Ω : Set (E n)) (v d : E n → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : E n × ℝ => v p.1 p.2) (Ω ×ˢ Ioi 0)
  space : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → ContDiffAt ℝ 2 (fun y => v y t) x
  time : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → HasDerivAt (v x) (d x t) t
  super : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → laplacian (fun y => v y t) x ≤ d x t
  nonneg : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → 0 ≤ v x t

variable {Ω : Set (E n)} {v d : E n → ℝ → ℝ}

theorem IsNonnegSupersolution.continuousOn_slice (hv : IsNonnegSupersolution Ω v d) {t : ℝ}
    (ht : 0 < t) {S : Set (E n)} (hS : S ⊆ Ω) : ContinuousOn (fun y => v y t) S := by
  have := hv.cont.comp (f := fun y : E n => (y, t)) (Continuous.continuousOn (by fun_prop))
    (fun y hy => ⟨hS hy, ht⟩)
  exact this

theorem IsNonnegSupersolution.continuousAt_slice (hΩ : IsOpen Ω) (hv : IsNonnegSupersolution Ω v d)
    {x : E n} (hx : x ∈ Ω) {t : ℝ} (ht : 0 < t) : ContinuousAt (fun y => v y t) x :=
  (hv.continuousOn_slice ht (subset_refl Ω)).continuousAt (hΩ.mem_nhds hx)

theorem IsNonnegSupersolution.continuousAt_time (hΩ : IsOpen Ω) (hv : IsNonnegSupersolution Ω v d)
    {x : E n} (hx : x ∈ Ω) {t : ℝ} (ht : 0 < t) : ContinuousAt (v x) t := by
  have hmem : (x, t) ∈ Ω ×ˢ Ioi 0 := ⟨hx, ht⟩
  have h := hv.cont.continuousAt ((hΩ.prod isOpen_Ioi).mem_nhds hmem)
  have := h.comp (f := fun s : ℝ => (x, s)) (by fun_prop : Continuous fun s : ℝ => (x, s)).continuousAt
  exact this

/-- One-window propagation inside `Ω`. -/
theorem IsNonnegSupersolution.pos_of_ball (hn : 0 < n) (hv : IsNonnegSupersolution Ω v d)
    {x : E n} {r R : ℝ} (hr : 0 < r) (hrR : 2 * r < R) (hsub : closedBall x R ⊆ Ω)
    {t₁ T : ℝ} (ht₁ : 0 < t₁) (hT : 0 < T) (hTR : 2 * n * T ≤ (R - r) ^ 2)
    {η : ℝ} (hη : 0 < η) (hinit : ∀ y ∈ ball x r, η ≤ v y t₁) :
    ∀ y ∈ closedBall x (R - 2 * r), 0 < v y (t₁ + T) := by
  have hball : ball x R ⊆ Ω := ball_subset_closedBall.trans hsub
  refine positivity_propagation (d := d) hn hr hrR hT hTR ?_ ?_ ?_ ?_ ?_ hη hinit
  · exact hv.cont.mono fun p hp => ⟨hsub hp.1, lt_of_lt_of_le ht₁ hp.2.1⟩
  · exact fun y hy t ht => hv.space y (hball hy) t (by linarith [ht.1])
  · exact fun y hy t ht => hv.time y (hball hy) t (by linarith [ht.1])
  · exact fun y hy t ht => hv.super y (hball hy) t (by linarith [ht.1])
  · exact fun y hy t ht => hv.nonneg y (hsub hy) t (by linarith [ht.1])

/-- **Positivity spreads for all later times**: if `v(x, t') > 0` and `B̄(x, 4ρ) ⊆ Ω`, then
`v > 0` on `B̄(x, 2ρ) × (t', ∞)`. -/
theorem IsNonnegSupersolution.pos_on_closedBall_of_pos (hn : 0 < n) (hΩ : IsOpen Ω)
    (hv : IsNonnegSupersolution Ω v d) {x : E n} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : closedBall x (4 * ρ) ⊆ Ω) {t' : ℝ} (ht' : 0 < t') (hpos : 0 < v x t') :
    ∀ t, t' < t → ∀ y ∈ closedBall x (2 * ρ), 0 < v y t := by
  have hxΩ : x ∈ Ω := hsub (mem_closedBall_self (by positivity))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- (a) a small ball of positivity at time `t'`
  obtain ⟨r₀, hr₀, hr₀ρ, hinit⟩ :
      ∃ r₀, 0 < r₀ ∧ r₀ ≤ ρ ∧ ∀ y ∈ ball x r₀, v x t' / 2 ≤ v y t' := by
    have hc := hv.continuousAt_slice hΩ hxΩ ht'
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hc (v x t' / 2) (by positivity)
    refine ⟨min δ ρ, lt_min hδ hρ, min_le_right _ _, fun y hy => ?_⟩
    have h1 := hδ' (lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.1]
  set τ : ℝ := 9 * ρ ^ 2 / (2 * n) with hτ
  have hτpos : 0 < τ := by positivity
  have hτeq : 2 * (n : ℝ) * τ = 9 * ρ ^ 2 := by rw [hτ]; field_simp
  -- (b) the first window
  have hbase : ∀ T, 0 < T → T ≤ τ → ∀ y ∈ closedBall x (2 * ρ), 0 < v y (t' + T) := by
    intro T hT hTτ y hy
    have hTR : 2 * n * T ≤ (4 * ρ - r₀) ^ 2 := by
      have h1 : 2 * (n : ℝ) * T ≤ 9 * ρ ^ 2 := by
        rw [← hτeq]
        exact mul_le_mul_of_nonneg_left hTτ (by positivity)
      nlinarith
    have := hv.pos_of_ball hn hr₀ (by linarith) hsub ht' hT hTR (by positivity) hinit
    exact this y (closedBall_subset_closedBall (by linarith) hy)
  -- (c) induction over windows of length `τ/2`
  have hclaim : ∀ k : ℕ, ∀ t, t' < t → t ≤ t' + ((k : ℝ) + 1) * (τ / 2) →
      ∀ y ∈ closedBall x (2 * ρ), 0 < v y t := by
    intro k
    induction k with
    | zero =>
      intro t ht1 ht2 y hy
      have := hbase (t - t') (by linarith) (by push_cast at ht2; linarith) y hy
      rwa [add_sub_cancel] at this
    | succ k ih =>
      intro t ht1 ht2 y hy
      by_cases hle : t ≤ t' + ((k : ℝ) + 1) * (τ / 2)
      · exact ih t ht1 hle y hy
      have hle' : t' + ((k : ℝ) + 1) * (τ / 2) < t := lt_of_not_ge hle
      set t'' : ℝ := t' + ((k : ℝ) + 1) * (τ / 2) with ht''
      have hk1 : 0 < ((k : ℝ) + 1) * (τ / 2) := by positivity
      have ht''pos : 0 < t'' := by linarith
      have ht''gt : t' < t'' := by linarith
      have hpos'' : ∀ z ∈ closedBall x (2 * ρ), 0 < v z t'' := ih t'' ht''gt le_rfl
      obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_closedBall x ρ).exists_isMinOn
        (nonempty_closedBall.mpr hρ.le)
        (hv.continuousOn_slice ht''pos ((closedBall_subset_closedBall (by linarith)).trans hsub))
      have hη : 0 < v y₀ t'' := hpos'' y₀ (closedBall_subset_closedBall (by linarith) hy₀)
      have hinit' : ∀ z ∈ ball x ρ, v y₀ t'' ≤ v z t'' := fun z hz =>
        hmin (ball_subset_closedBall hz)
      have hT : 0 < t - t'' := by linarith
      have hTτ : t - t'' ≤ τ / 2 := by push_cast at ht2; linarith
      have hTR : 2 * n * (t - t'') ≤ (4 * ρ - ρ) ^ 2 := by nlinarith
      have := hv.pos_of_ball hn hρ (by linarith) hsub ht''pos hT hTR hη hinit' y
        (by rw [show 4 * ρ - 2 * ρ = 2 * ρ by ring]; exact hy)
      rwa [add_sub_cancel] at this
  -- (d) every later time lies in some window
  intro t ht y hy
  obtain ⟨k, hk⟩ := exists_nat_gt ((t - t') / (τ / 2))
  have hk' : t - t' < k * (τ / 2) := by rwa [div_lt_iff₀ (by positivity)] at hk
  exact hclaim k t ht (by nlinarith) y hy

/-- **Strong minimum principle (propagation of positivity)** for nonnegative supersolutions of
the heat equation on a connected open set `Ω ⊆ ℝⁿ`: if `v(x₁, t₁) > 0` for some `x₁ ∈ Ω`,
`t₁ > 0`, then `v(x, t) > 0` for all `x ∈ Ω` and all `t > t₁`. -/
theorem IsNonnegSupersolution.pos_of_pos (hn : 0 < n) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hv : IsNonnegSupersolution Ω v d) {x₁ : E n} {t₁ : ℝ} (hx₁ : x₁ ∈ Ω) (ht₁ : 0 < t₁)
    (hpos : 0 < v x₁ t₁) :
    ∀ x ∈ Ω, ∀ t, t₁ < t → 0 < v x t := by
  have hrad : ∀ x ∈ Ω, ∃ ρ > 0, closedBall x (4 * ρ) ⊆ Ω := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    exact ⟨ε / 8, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩
  set P : Set (E n) := {x | x ∈ Ω ∧ ∀ t, t₁ < t → 0 < v x t} with hP
  set Q : Set (E n) := {x | x ∈ Ω ∧ ¬ ∀ t, t₁ < t → 0 < v x t} with hQ
  have hPopen : IsOpen P := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨ρ, hρ, hsub⟩ := hrad x hx.1
    refine ⟨2 * ρ, by positivity, fun y hy => ⟨hsub (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall hy)), fun t ht => ?_⟩⟩
    have ht' : t₁ < (t₁ + t) / 2 := by linarith
    exact hv.pos_on_closedBall_of_pos hn hΩ hρ hsub (by linarith) (hx.2 _ ht') t (by linarith) y
      (ball_subset_closedBall hy)
  have hQopen : IsOpen Q := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨ρ, hρ, hsub⟩ := hrad x hx.1
    refine ⟨ρ, hρ, fun y hy => ⟨hsub (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall hy)), fun hyP => hx.2 fun t ht => ?_⟩⟩
    have hyx : dist y x < ρ := mem_ball.mp hy
    have hsub' : closedBall y (4 * (3 * ρ / 4)) ⊆ Ω := by
      refine (closedBall_subset_closedBall' ?_).trans hsub
      linarith
    have ht' : t₁ < (t₁ + t) / 2 := by linarith
    refine hv.pos_on_closedBall_of_pos hn hΩ (by positivity : 0 < 3 * ρ / 4) hsub' (by linarith)
      (hyP _ ht') t (by linarith) x ?_
    rw [mem_closedBall, dist_comm]
    linarith
  have hdisj : Disjoint P Q := by
    rw [Set.disjoint_left]
    intro x hxP hxQ
    exact hxQ.2 hxP.2
  have hcover : Ω ⊆ P ∪ Q := fun x hx => by
    by_cases h : ∀ t, t₁ < t → 0 < v x t
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hne : (Ω ∩ P).Nonempty := by
    obtain ⟨ρ, hρ, hsub⟩ := hrad x₁ hx₁
    refine ⟨x₁, hx₁, hx₁, fun t ht => ?_⟩
    exact hv.pos_on_closedBall_of_pos hn hΩ hρ hsub ht₁ hpos t ht x₁
      (mem_closedBall_self (by positivity))
  have hΩP : Ω ⊆ P := hconn.subset_left_of_subset_union hPopen hQopen hdisj hcover hne
  intro x hx t ht
  exact (hΩP hx).2 t ht

/-! ### The strong maximum principle for subsolutions -/

/-- **Subsolution of the heat equation** on `Ω × (0,∞)`: `f` continuous on `Ω × (0,∞)`, `C²` in
`x`, differentiable in `t` with `∂ₜf = d`, and `d ≤ Δf`. -/
structure IsHeatSubsolution (Ω : Set (E n)) (f d : E n → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : E n × ℝ => f p.1 p.2) (Ω ×ˢ Ioi 0)
  space : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → ContDiffAt ℝ 2 (fun y => f y t) x
  time : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → HasDerivAt (f x) (d x t) t
  sub : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → d x t ≤ laplacian (fun y => f y t) x

variable {f : E n → ℝ → ℝ}

/-- `M − f` is a nonnegative supersolution when `f ≤ M` is a subsolution. -/
theorem IsHeatSubsolution.isNonnegSupersolution_sub (hf : IsHeatSubsolution Ω f d) {M : ℝ}
    (hle : ∀ x ∈ Ω, ∀ t, 0 < t → f x t ≤ M) :
    IsNonnegSupersolution Ω (fun x t => M - f x t) (fun x t => -d x t) where
  cont := continuousOn_const.sub hf.cont
  space := fun x hx t ht => contDiffAt_const.sub (hf.space x hx t ht)
  time := fun x hx t ht => (hf.time x hx t ht).const_sub M
  super := fun x hx t ht => by
    have h : laplacian (fun y => M - f y t) x =
        laplacian (fun _ => M) x - laplacian (fun y => f y t) x :=
      laplacian_sub_of_contDiffAt contDiffAt_const (hf.space x hx t ht)
    rw [h, laplacian_const]
    linarith [hf.sub x hx t ht]
  nonneg := fun x hx t ht => sub_nonneg.mpr (hle x hx t ht)

/-- **Strong maximum principle for the heat equation** on a connected open set `Ω ⊆ ℝⁿ`: a
subsolution `f ≤ M` of the heat equation on `Ω × (0,∞)` which attains the value `M` at a point
`(x₀, t₀)`, `x₀ ∈ Ω`, `t₀ > 0`, equals `M` on `Ω × (0, t₀]`. -/
theorem strong_maximum_principle_heat (hn : 0 < n) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hf : IsHeatSubsolution Ω f d) {M : ℝ} (hle : ∀ x ∈ Ω, ∀ t, 0 < t → f x t ≤ M)
    {x₀ : E n} {t₀ : ℝ} (hx₀ : x₀ ∈ Ω) (ht₀ : 0 < t₀) (heq : f x₀ t₀ = M) :
    ∀ x ∈ Ω, ∀ t, 0 < t → t ≤ t₀ → f x t = M := by
  have hv := hf.isNonnegSupersolution_sub hle
  intro x hx t ht htt₀
  by_contra hne
  have hlt : f x t < M := lt_of_le_of_ne (hle x hx t ht) hne
  obtain ⟨t₁, ht₁, ht₁t₀, hlt₁⟩ : ∃ t₁, 0 < t₁ ∧ t₁ < t₀ ∧ 0 < M - f x t₁ := by
    rcases lt_or_eq_of_le htt₀ with h | h
    · exact ⟨t, ht, h, sub_pos.mpr hlt⟩
    · subst h
      have hc : ContinuousAt (fun s => M - f x s) t := hv.continuousAt_time hΩ hx ht
      have hev : ∀ᶠ s in 𝓝 t, 0 < M - f x s := hc.eventually (lt_mem_nhds (sub_pos.mpr hlt))
      have hev' : ∀ᶠ s in 𝓝[<] t, 0 < M - f x s ∧ 0 < s :=
        eventually_nhdsWithin_of_eventually_nhds (hev.and (Ioi_mem_nhds ht))
      obtain ⟨s, hs, hs'⟩ := (hev'.and self_mem_nhdsWithin).exists
      exact ⟨s, hs.2, hs', hs.1⟩
  have h := hv.pos_of_pos hn hΩ hconn hx ht₁ hlt₁ x₀ hx₀ t₀ ht₁t₀
  simp only [heq, sub_self] at h
  exact lt_irrefl _ h

end Parabolic.HeatPositivity
