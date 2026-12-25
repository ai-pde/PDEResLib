import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Dual

/-! # Coercivity from a compact error in a Hilbert space -/

open Filter Topology
open scoped InnerProductSpace

namespace PDEResLib

variable {H G Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A homogeneous nonnegative energy controls the norm on an orthogonally defined
subspace when it controls a bounded linear map and has a compact error. The bounded
map suffices to identify the weak limit of a sequence with vanishing energy. -/
theorem exists_mul_norm_sq_le_of_compact_error_of_homogeneous
    (D : H →L[ℝ] G) {K : H →L[ℝ] Y} (hK : IsCompactOperator K)
    (S dom : Set H) (Q : H → ℝ) {c M : ℝ} (hc : 0 < c)
    (hQ_nonneg : ∀ x ∈ dom, 0 ≤ Q x)
    (hscale : ∀ r : ℝ, 0 < r → ∀ x ∈ dom, r • x ∈ dom ∧ Q (r • x) = r ^ 2 * Q x)
    (hD : ∀ x ∈ dom, ‖D x‖ ^ 2 ≤ M * Q x)
    (hbound : ∀ x ∈ dom, c * ‖x‖ ^ 2 ≤ Q x + ‖K x‖ * ‖x‖)
    (hker : ∀ x, (∀ y ∈ S, ⟪x, y⟫_ℝ = 0) → D x = 0 → x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, (∀ y ∈ S, ⟪x, y⟫_ℝ = 0) → x ∈ dom → δ * ‖x‖ ^ 2 ≤ Q x := by
  by_contra! h
  have hseq (n : ℕ) : ∃ x : H, (∀ y ∈ S, ⟪x, y⟫_ℝ = 0) ∧
      x ∈ dom ∧ ‖x‖ = 1 ∧ Q x < 1 / ((n : ℝ) + 1) := by
    let r : ℝ := 1 / ((n : ℝ) + 1)
    obtain ⟨u, hu, hud, hlt⟩ := h r (by dsimp [r]; positivity)
    have hu₀ : u ≠ 0 := by
      intro hu₀
      have hz := hQ_nonneg u hud
      subst u
      simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hlt
      nlinarith
    have hp := norm_pos_iff.mpr hu₀
    obtain ⟨hsd, hsQ⟩ := hscale ‖u‖⁻¹ (inv_pos.mpr hp) u hud
    refine ⟨‖u‖⁻¹ • u, ?_, hsd, ?_, ?_⟩
    · intro y hy
      rw [real_inner_smul_left, hu y hy, mul_zero]
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    · rw [hsQ, inv_pow, inv_mul_eq_div, div_lt_iff₀ (sq_pos_of_pos hp)]
      exact hlt
  choose x hx using hseq
  obtain ⟨s, u, hs, hweak⟩ := bounded_seq_weak_subseq (x := x) (C := 1)
    (fun n => (hx n).2.2.1.le)
  have hzero (y : H) (hy : y ∈ S) : ⟪u, y⟫_ℝ = 0 := by
    apply tendsto_nhds_unique (hweak y)
    simpa only [funext fun n => (hx (s n)).1 y hy] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hQs : Tendsto (fun n => Q (x (s n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop)
      (fun n => hQ_nonneg _ (hx (s n)).2.1) (fun n => (hx (s n)).2.2.2.le)
  have hDs : Tendsto (fun n => ‖D (x (s n))‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hQs.const_mul M)
      (fun _ => sq_nonneg _) (fun n => hD _ (hx (s n)).2.1)
  have hDu : D u = 0 := by
    have hDweak (y : G) :
        Tendsto (fun n => ⟪D (x (s n)), y⟫_ℝ) atTop (𝓝 ⟪D u, y⟫_ℝ) := by
      simpa only [D.adjoint_inner_right] using hweak (D.adjoint y)
    have hnorm : Tendsto (fun n => ‖D (x (s n))‖) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hDs.sqrt
    have hDstrong : Tendsto (fun n => D (x (s n))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 hnorm
    have hDinner : Tendsto (fun n => ⟪D (x (s n)), D u⟫_ℝ) atTop (𝓝 0) := by
      have ht : Tendsto (fun n => ⟪D (x (s n)), D u⟫_ℝ) atTop (𝓝 ⟪(0 : G), D u⟫_ℝ) :=
        hDstrong.inner tendsto_const_nhds
      simpa using ht
    exact inner_self_eq_zero.mp (tendsto_nhds_unique (hDweak (D u)) hDinner)
  have hu := hker u hzero hDu
  have hKs := IsCompactOperator.tendsto_of_tendsto_inner hK hweak
  rw [hu, map_zero] at hKs
  have hsum : Tendsto (fun n => Q (x (s n)) + ‖K (x (s n))‖) atTop (𝓝 0) := by
    simpa only [norm_zero, add_zero] using hQs.add hKs.norm
  refine hc.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds hsum fun n => ?_)
  simpa only [(hx (s n)).2.2.1, one_pow, mul_one] using hbound (x (s n)) (hx (s n)).2.1

/-- If the squared norm of a map controls the Hilbert norm up to a compact error,
it controls the Hilbert norm on any orthogonally defined subspace on which the map is injective. -/
theorem exists_mul_norm_sq_le_of_compact_error
    (D : H →L[ℝ] G) {K : H →L[ℝ] Y} (hK : IsCompactOperator K)
    (S : Set H) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x, c * ‖x‖ ^ 2 ≤ ‖D x‖ ^ 2 + ‖K x‖ * ‖x‖)
    (hker : ∀ x, (∀ y ∈ S, ⟪x, y⟫_ℝ = 0) → D x = 0 → x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, (∀ y ∈ S, ⟪x, y⟫_ℝ = 0) → δ * ‖x‖ ^ 2 ≤ ‖D x‖ ^ 2 := by
  obtain ⟨δ, hδ, hb⟩ := exists_mul_norm_sq_le_of_compact_error_of_homogeneous
    D hK S Set.univ (fun x => ‖D x‖ ^ 2) (M := 1) hc
    (fun _ _ => sq_nonneg _)
    (fun r hr x _ => ⟨Set.mem_univ _, by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]⟩)
    (fun _ _ => by simp) (fun x _ => hbound x) hker
  exact ⟨δ, hδ, fun x hx => hb x hx (Set.mem_univ _)⟩

end PDEResLib
