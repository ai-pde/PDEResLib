import PDE.Basics.Heat.HeatComparisonLiminf

/-!
# Minimum principle for parabolic supersolutions with a bounded zeroth-order term

If `v` satisfies `v_t − Δv − c(x,t) v ≥ 0` in `Ω × (0,T]` with a bounded coefficient `|c| ≤ K`, and
`v ≥ 0` on the parabolic boundary, then `v ≥ 0`. Proof: `w = e^{−(K+1)t} v` satisfies
`w_t − Δw − (c − K − 1) w ≥ 0` with `c − K − 1 ≤ −1`; at a negative minimum of `w` one would have
`w_t ≤ 0`, `Δw ≥ 0` and `(c − K − 1) w > 0`, a contradiction (implemented through the library's
minimum principle for supersolutions on cylinders via a positivity bootstrap).

Applications: positivity preservation for `u_t = Δu + a(x)u` (bounded `a`), comparison for
semilinear equations `u_t − Δu = f(u)` with Lipschitz `f`, and exponential decay for
`u_t − Δu + c u = 0` with `c ≥ c₀ > 0`.
-/

open Set Filter Topology Heat Bornology

namespace Heat

variable {n : ℕ}

/-- Scalar-multiplication linearity of `laplacian` for `C²` functions on `E n`. -/
private lemma laplacian_const_mul_of_contDiffAt {c₀ : ℝ} {f : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) :
    laplacian (fun y => c₀ * f y) x = c₀ * laplacian f x := by
  unfold laplacian div_field
  have h_ev : (fun y => gradient (fun z => c₀ * f z) y) =ᶠ[𝓝 x]
      fun y => c₀ • gradient f y := by
    filter_upwards [hf.eventually (by decide)] with y hy
    exact gradient_const_mul_scalar n (hy.differentiableAt (by norm_num))
  rw [EventuallyEq.fderiv_eq h_ev]
  erw [fderiv_const_smul (differentiableAt_gradient_of_contDiffAt n f x hf) c₀]
  exact LinearMap.map_smul (LinearMap.trace ℝ (E n)) c₀ (fderiv ℝ (gradient f) x)

/-- **Minimum principle with bounded zeroth-order coefficient.** -/
theorem nonneg_of_supersolution_cylinder_zeroth_order (hn : 0 < n) {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) {T : ℝ} (hT : 0 < T) {v : E n → ℝ → ℝ} {c : E n → ℝ → ℝ} {K : ℝ}
    (hc : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, |c x t| ≤ K)
    (hcont : ContinuousOn (fun p : E n × ℝ => v p.1 p.2) (closure Ω ×ˢ Icc 0 T))
    (hspace : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => v y t) x)
    (htime : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, ∃ d, HasDerivAt (v x) d t ∧
      laplacian (fun y => v y t) x + c x t * v x t - d ≤ 0)
    (h0 : ∀ x ∈ closure Ω, 0 ≤ v x 0) (hside : ∀ x ∈ frontier Ω, ∀ t ∈ Icc 0 T, 0 ≤ v x t) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, 0 ≤ v x t := by
  -- Handle the vacuous empty Ω
  by_cases hΩ_ne : Ω.Nonempty; swap
  · simp only [not_nonempty_iff_eq_empty] at hΩ_ne; simp [hΩ_ne]
  -- By contradiction: suppose v is negative somewhere on the closed cylinder
  by_contra h_neg; push_neg at h_neg
  obtain ⟨x₁, hx₁_cl, t₁, ht₁, hv_neg⟩ := h_neg
  -- The exponential transformation parameter
  set L := K + 1 with hL_def
  -- The compact cylinder
  have hK_compact : IsCompact (closure Ω ×ˢ Icc 0 T) := hb.isCompact_closure.prod isCompact_Icc
  have hne : (closure Ω ×ˢ Icc 0 T).Nonempty := ⟨(x₁, t₁), hx₁_cl, ht₁⟩
  -- w(x,t) = exp(-L*t) * v(x,t) is continuous on the closed cylinder
  set w : E n × ℝ → ℝ := fun p => Real.exp (-(L * p.2)) * v p.1 p.2 with hw_def
  have hw_cont : ContinuousOn w (closure Ω ×ˢ Icc 0 T) := by
    apply ContinuousOn.mul _ hcont
    exact (Real.continuous_exp.comp ((continuous_const.mul continuous_snd).neg)).continuousOn
  -- w(x₁,t₁) < 0, so the minimum of w is negative
  have hw_neg : w (x₁, t₁) < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hv_neg
  -- w attains its minimum on the compact cylinder
  obtain ⟨⟨x₀, t₀⟩, hxt₀_mem, hxt₀_min⟩ := hK_compact.exists_isMinOn hne hw_cont
  have hw_min_neg : w (x₀, t₀) < 0 := lt_of_le_of_lt (hxt₀_min ⟨hx₁_cl, ht₁⟩) hw_neg
  -- Therefore v(x₀,t₀) < 0
  have hv₀_neg : v x₀ t₀ < 0 := by
    by_contra hge; push_neg at hge
    exact absurd (mul_nonneg (Real.exp_pos _).le hge) (not_le.mpr hw_min_neg)
  -- The minimum is not at t₀ = 0 (since v(·,0) ≥ 0 by h0)
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le hxt₀_mem.2.1 with rfl | h
    · exact absurd (h0 x₀ hxt₀_mem.1) (not_le.mpr hv₀_neg)
    · exact h
  -- t₀ ∈ Ioc 0 T
  have ht₀_Ioc : t₀ ∈ Ioc 0 T := ⟨ht₀_pos, hxt₀_mem.2.2⟩
  -- x₀ is not on the frontier (since v ≥ 0 on frontier by hside)
  have hx₀_not_fr : x₀ ∉ frontier Ω := by
    intro hfr; exact absurd (hside x₀ hfr t₀ hxt₀_mem.2) (not_le.mpr hv₀_neg)
  -- x₀ ∈ Ω (x₀ ∈ closure Ω \ frontier Ω = interior Ω = Ω since Ω is open)
  have hx₀_Ω : x₀ ∈ Ω := by
    by_contra h; apply hx₀_not_fr; rw [hΩ.frontier_eq]; exact ⟨hxt₀_mem.1, h⟩
  -- ---- Spatial analysis: Δv(·,t₀)(x₀) ≥ 0 ----
  have hv_cd : ContDiffAt ℝ 2 (fun y => v y t₀) x₀ := hspace x₀ hx₀_Ω t₀ ht₀_Ioc
  -- w(·,t₀) has a local spatial minimum at x₀ (x₀ ∈ Ω open ⊆ closure Ω)
  have hw_spatial_min : IsLocalMin (fun y => w (y, t₀)) x₀ :=
    eventually_of_mem (mem_of_superset (hΩ.mem_nhds hx₀_Ω) subset_closure)
      (fun y hy => hxt₀_min (show (y, t₀) ∈ closure Ω ×ˢ Icc 0 T from ⟨hy, hxt₀_mem.2⟩))
  -- Laplacian of -w(·,t₀) is ≤ 0 at the local max
  have h_neg_cd : ContDiffAt ℝ 2 (fun y => -(Real.exp (-(L * t₀)) * v y t₀)) x₀ :=
    (contDiffAt_const.mul hv_cd).neg
  have h_neg_max : IsLocalMax (fun y => -(Real.exp (-(L * t₀)) * v y t₀)) x₀ :=
    hw_spatial_min.neg
  have h_lapl_neg_le : laplacian (fun y => -(Real.exp (-(L * t₀)) * v y t₀)) x₀ ≤ 0 :=
    local_max_implies_laplacian_nonpos n h_neg_cd h_neg_max
  -- Rewrite: laplacian(-w) = -exp(-Lt₀) * laplacian(v)
  have h_lapl_eq : laplacian (fun y => -(Real.exp (-(L * t₀)) * v y t₀)) x₀ =
      -(Real.exp (-(L * t₀)) * laplacian (fun y => v y t₀) x₀) := by
    rw [laplacian_neg n, laplacian_const_mul_of_contDiffAt hv_cd]
  -- So laplacian(v)(x₀,t₀) ≥ 0
  have hv_lapl_nonneg : 0 ≤ laplacian (fun y => v y t₀) x₀ := by
    by_contra hlt; push_neg at hlt
    linarith [h_lapl_eq ▸ h_lapl_neg_le, mul_neg_of_pos_of_neg (Real.exp_pos (-(L * t₀))) hlt]
  -- ---- Time analysis: d ≤ (K+1) · v(x₀,t₀) ----
  obtain ⟨d, hd_deriv, hpde⟩ := htime x₀ hx₀_Ω t₀ ht₀_Ioc
  -- HasDerivAt for w(x₀,·) at t₀
  have hw_deriv : HasDerivAt (fun t => Real.exp (-(L * t)) * v x₀ t)
      (Real.exp (-(L * t₀)) * (d - L * v x₀ t₀)) t₀ := by
    have h_exp : HasDerivAt (fun t => Real.exp (-(L * t))) (-L * Real.exp (-(L * t₀))) t₀ := by
      have h1 : HasDerivAt (fun t => L * t) (L * 1) t₀ := (hasDerivAt_id t₀).const_mul L
      have h2 := (Real.hasDerivAt_exp (-(L * t₀))).comp t₀ h1.neg
      simp only [Function.comp_def, mul_one] at h2; rwa [mul_comm] at h2
    exact (h_exp.mul hd_deriv).congr_deriv (by ring)
  -- Time derivative of w at the minimum point is ≤ 0
  have hw_dt_le : Real.exp (-(L * t₀)) * (d - L * v x₀ t₀) ≤ 0 := by
    rcases eq_or_lt_of_le ht₀_Ioc.2 with ht₀_eq | ht₀_lt_T
    · -- Case t₀ = T: one-sided derivative from below
      have h_min_on : IsLocalMinOn (fun t => Real.exp (-(L * t)) * v x₀ t) (Iic t₀) t₀ :=
        eventually_of_mem (inter_mem_nhdsWithin _ (Ioi_mem_nhds ht₀_pos))
          fun s ⟨hs_le, hs_pos⟩ =>
            hxt₀_min (show (x₀, s) ∈ closure Ω ×ˢ Icc 0 T from
              ⟨hxt₀_mem.1, hs_pos.le, ht₀_eq ▸ hs_le⟩)
      have h_max_neg : IsLocalMaxOn (fun t => -(Real.exp (-(L * t)) * v x₀ t)) (Iic t₀) t₀ :=
        h_min_on.mono fun _ h => neg_le_neg h
      have h_ge := derivWithin_Iic_nonneg_of_isLocalMaxOn
        (hw_deriv.neg.hasDerivWithinAt.differentiableWithinAt) h_max_neg
      rw [hw_deriv.neg.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _)] at h_ge
      linarith
    · -- Case t₀ ∈ Ioo 0 T: interior minimum, derivative = 0
      have h_local_min : IsLocalMin (fun t => Real.exp (-(L * t)) * v x₀ t) t₀ :=
        eventually_of_mem (Icc_mem_nhds ht₀_pos ht₀_lt_T)
          fun s hs => hxt₀_min (show (x₀, s) ∈ closure Ω ×ˢ Icc 0 T from ⟨hxt₀_mem.1, hs⟩)
      linarith [h_local_min.hasDerivAt_eq_zero hw_deriv]
  -- From hw_dt_le and exp > 0: d ≤ L * v(x₀,t₀) = (K+1) * v(x₀,t₀)
  have hd_le : d ≤ L * v x₀ t₀ := by
    by_contra hgt; push_neg at hgt
    exact absurd (mul_pos (Real.exp_pos _) (by linarith)) (not_lt.mpr hw_dt_le)
  -- ---- Contradiction ----
  -- From PDE: laplacian v + c*v - d ≤ 0
  -- From above: 0 ≤ laplacian v, d ≤ (K+1)*v, c ≤ K, v < 0
  -- Hence 0 ≤ laplacian v ≤ d - c*v ≤ (K+1)*v - c*v = (K+1-c)*v ≤ v < 0
  have hc_le : c x₀ t₀ ≤ K := (abs_le.mp (hc x₀ hx₀_Ω t₀ ht₀_Ioc)).2
  -- Final contradiction: 0 ≤ Δv ≤ d − c·v ≤ (K+1−c)·v ≤ v < 0
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ K - c x₀ t₀ by linarith)
                        (show (0 : ℝ) ≤ -(v x₀ t₀) by linarith)]

/-!
### Consequences: exponential decay for `c ≥ γ > 0`, and semilinear comparison for Lipschitz `f`
-/

/-- **Exponential decay** for `u_t = Δu − c u` with `c ≥ γ > 0` bounded, zero lateral data:
`|u(x,t)| ≤ C e^{−γt}` where `C` bounds `|u(·,0)|`. Proof: `w = e^{γt}u` solves
`w_t = Δw − (c − γ)w`, and `C ∓ w` are supersolutions of the zeroth-order problem with coefficient
`γ − c`. -/
theorem abs_le_exp_neg_of_zeroth_order_coeff (hn : 0 < n) {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) {T : ℝ} (hT : 0 < T) {u c : E n → ℝ → ℝ} {γ K C : ℝ} (hγ : 0 < γ)
    (hcK : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, |c x t| ≤ K) (hcγ : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, γ ≤ c x t)
    (hcont : ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (closure Ω ×ˢ Icc 0 T))
    (hspace : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (htime : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      HasDerivAt (u x) (laplacian (fun y => u y t) x - c x t * u x t) t)
    (hside : ∀ x ∈ frontier Ω, ∀ t ∈ Icc 0 T, u x t = 0)
    (hC : ∀ x ∈ closure Ω, |u x 0| ≤ C) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, |u x t| ≤ C * Real.exp (-γ * t) := by
  -- Handle vacuous Ω = ∅
  by_cases hΩ_ne : Ω.Nonempty; swap
  · simp only [not_nonempty_iff_eq_empty] at hΩ_ne; simp [hΩ_ne]
  -- C ≥ 0 from |u x 0| ≤ C for some x ∈ closure Ω
  have hC_nn : 0 ≤ C := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne.closure
    exact le_trans (abs_nonneg _) (hC x₀ hx₀)
  -- exp derivative helper
  have h_exp_deriv : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (γ * s)) (γ * Real.exp (γ * t)) t := by
    intro t
    have := (Real.hasDerivAt_exp (γ * t)).comp t ((hasDerivAt_id t).const_mul γ)
    simp [Function.comp_def, mul_one] at this; rwa [mul_comm] at this
  -- Coefficient bound for |γ - c| ≤ γ + K
  have hc'K : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, |γ - c x t| ≤ γ + K := by
    intro x hx t ht
    have h1 := hcK x hx t ht
    have h2 := hcγ x hx t ht
    rw [abs_le] at h1 ⊢; constructor <;> linarith
  -- ---- v₁ = C - e^{γt} u ≥ 0 ----
  have hv₁ : ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, 0 ≤ C - Real.exp (γ * t) * u x t := by
    apply nonneg_of_supersolution_cylinder_zeroth_order hn hΩ hb hT hc'K
    -- ContinuousOn
    · exact continuousOn_const.sub
        ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul hcont)
    -- ContDiffAt in space
    · intro x hx t ht; exact contDiffAt_const.sub (contDiffAt_const.mul (hspace x hx t ht))
    -- PDE inequality
    · intro x hx t ht
      have hd_u := htime x hx t ht
      set d₁ := -(γ * Real.exp (γ * t) * u x t + Real.exp (γ * t) *
          (laplacian (fun y => u y t) x - c x t * u x t)) with hd₁_def
      refine ⟨d₁, ((h_exp_deriv t).mul hd_u).const_sub C, ?_⟩
      -- laplacian
      have h_lap : laplacian (fun y => C - Real.exp (γ * t) * u y t) x =
          -(Real.exp (γ * t) * laplacian (fun y => u y t) x) := by
        have h_eq : (fun y => C - Real.exp (γ * t) * u y t) =
            (fun y => C + (-Real.exp (γ * t)) * u y t) := by ext y; ring
        rw [h_eq, laplacian_add n _ _ _ contDiffAt_const
            (contDiffAt_const.mul (hspace x hx t ht)),
            laplacian_const_mul_of_contDiffAt (hspace x hx t ht)]
        unfold laplacian div_field gradient; simp [LinearIsometryEquiv.map_zero]
      rw [h_lap, hd₁_def]
      nlinarith [hcγ x hx t ht, Real.exp_pos (γ * t)]
    -- Initial: C - e^0 * u x 0 = C - u x 0 ≥ 0
    · intro x hx; simp [Real.exp_zero]; exact (abs_le.mp (hC x hx)).2
    -- Lateral: C - e^{γt} * 0 = C ≥ 0
    · intro x hx t ht; simp [hside x hx t ht]; exact hC_nn
  -- ---- v₂ = C + e^{γt} u ≥ 0 ----
  have hv₂ : ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, 0 ≤ C + Real.exp (γ * t) * u x t := by
    apply nonneg_of_supersolution_cylinder_zeroth_order hn hΩ hb hT hc'K
    -- ContinuousOn
    · exact continuousOn_const.add
        ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul hcont)
    -- ContDiffAt in space
    · intro x hx t ht; exact contDiffAt_const.add (contDiffAt_const.mul (hspace x hx t ht))
    -- PDE inequality
    · intro x hx t ht
      have hd_u := htime x hx t ht
      set d₂ := γ * Real.exp (γ * t) * u x t + Real.exp (γ * t) *
          (laplacian (fun y => u y t) x - c x t * u x t) with hd₂_def
      refine ⟨d₂, ((h_exp_deriv t).mul hd_u).const_add C, ?_⟩
      have h_lap : laplacian (fun y => C + Real.exp (γ * t) * u y t) x =
          Real.exp (γ * t) * laplacian (fun y => u y t) x := by
        rw [laplacian_add n _ _ _ contDiffAt_const
            (contDiffAt_const.mul (hspace x hx t ht)),
            laplacian_const_mul_of_contDiffAt (hspace x hx t ht)]
        unfold laplacian div_field gradient; simp [LinearIsometryEquiv.map_zero]
      rw [h_lap, hd₂_def]
      nlinarith [hcγ x hx t ht, Real.exp_pos (γ * t)]
    -- Initial: C + e^0 * u x 0 = C + u x 0 ≥ 0
    · intro x hx; simp [Real.exp_zero]; linarith [(abs_le.mp (hC x hx)).1]
    -- Lateral: C + e^{γt} * 0 = C ≥ 0
    · intro x hx t ht; simp [hside x hx t ht]; exact hC_nn
  -- ---- Conclude |u| ≤ C e^{-γt} ----
  intro x hx t ht
  have hexp_pos := Real.exp_pos (γ * t)
  have hexp_neg_pos := Real.exp_pos (-γ * t)
  have hexp_mul : Real.exp (γ * t) * Real.exp (-γ * t) = 1 := by
    rw [← Real.exp_add]; simp
  rw [abs_le]; constructor
  · nlinarith [hv₂ x hx t ht, mul_nonneg (hv₂ x hx t ht) hexp_neg_pos.le,
               mul_comm (Real.exp (γ * t)) (u x t)]
  · nlinarith [hv₁ x hx t ht, mul_nonneg (hv₁ x hx t ht) hexp_neg_pos.le,
               mul_comm (Real.exp (γ * t)) (u x t)]

/-- **Positivity for semilinear heat equations** `u_t = Δu + f(u)` with `|f(s)| ≤ K|s|`
(e.g. `f` Lipschitz with `f(0) = 0`): nonnegative initial and lateral data give `u ≥ 0`.
Proof: write `f(u) = c u` with `c = f(u)/u` (bounded by `K`). -/
theorem nonneg_of_semilinear_lipschitz (hn : 0 < n) {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) {T : ℝ} (hT : 0 < T) {u : E n → ℝ → ℝ} {f : ℝ → ℝ} {K : ℝ}
    (hf : ∀ s, |f s| ≤ K * |s|)
    (hcont : ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (closure Ω ×ˢ Icc 0 T))
    (hspace : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (htime : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      HasDerivAt (u x) (laplacian (fun y => u y t) x + f (u x t)) t)
    (h0 : ∀ x ∈ closure Ω, 0 ≤ u x 0) (hside : ∀ x ∈ frontier Ω, ∀ t ∈ Icc 0 T, 0 ≤ u x t) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, 0 ≤ u x t := by
  have hK : 0 ≤ K := by have h := hf 1; simp at h; linarith [abs_nonneg (f 1)]
  set c : E n → ℝ → ℝ := fun x t => if u x t = 0 then 0 else f (u x t) / u x t with hc_def
  have hcK : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, |c x t| ≤ K := by
    intro x _ t _; simp only [hc_def]
    split_ifs with h
    · simp; exact hK
    · rw [abs_div]; exact div_le_of_le_mul₀ (abs_nonneg _) hK (by linarith [hf (u x t)])
  have hcu : ∀ x t, c x t * u x t = f (u x t) := by
    intro x t; simp only [hc_def]
    split_ifs with h
    · rw [h]; simp; have := hf 0; simp at this; exact this.symm
    · exact div_mul_cancel₀ (f (u x t)) h
  exact nonneg_of_supersolution_cylinder_zeroth_order hn hΩ hb hT hcK hcont hspace
    (fun x hx t ht => ⟨laplacian (fun y => u y t) x + f (u x t), htime x hx t ht, by
      rw [hcu]; linarith⟩) h0 hside

/-- **Exponential growth bound for semilinear heat equations** `u_t = Δu + f(u)`, `|f(s)| ≤ K|s|`,
`K ≥ 0`: if `u(·,0) ≤ M` (`M ≥ 0`) and `u ≤ M e^{Kt}` on the lateral boundary, then
`u(x,t) ≤ M e^{Kt}`. Proof: `v = M e^{Kt} − u` satisfies `v_t − Δv − c v = M e^{Kt}(K − c) ≥ 0`
with `c = f(u)/u`, `|c| ≤ K`. -/
theorem le_exp_mul_of_semilinear_lipschitz (hn : 0 < n) {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) {T : ℝ} (hT : 0 < T) {u : E n → ℝ → ℝ} {f : ℝ → ℝ} {K M : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hf : ∀ s, |f s| ≤ K * |s|)
    (hcont : ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (closure Ω ×ˢ Icc 0 T))
    (hspace : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (htime : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      HasDerivAt (u x) (laplacian (fun y => u y t) x + f (u x t)) t)
    (h0 : ∀ x ∈ closure Ω, u x 0 ≤ M)
    (hside : ∀ x ∈ frontier Ω, ∀ t ∈ Icc 0 T, u x t ≤ M * Real.exp (K * t)) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, u x t ≤ M * Real.exp (K * t) := by
  -- Define c(x,t) = f(u)/u (or 0)
  set c : E n → ℝ → ℝ := fun x t => if u x t = 0 then 0 else f (u x t) / u x t with hc_def
  have hcK : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, |c x t| ≤ K := by
    intro x _ t _; simp only [hc_def]
    split_ifs with h
    · simp; exact hK
    · rw [abs_div]; exact div_le_of_le_mul₀ (abs_nonneg _) hK (by linarith [hf (u x t)])
  have hcu : ∀ x t, c x t * u x t = f (u x t) := by
    intro x t; simp only [hc_def]
    split_ifs with h
    · rw [h]; simp; have := hf 0; simp at this; exact this.symm
    · exact div_mul_cancel₀ (f (u x t)) h
  -- v = M * exp(K*t) - u  is a supersolution
  set v : E n → ℝ → ℝ := fun x t => M * Real.exp (K * t) - u x t with hv_def
  -- Show ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, 0 ≤ v x t
  suffices h : ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, 0 ≤ v x t by
    intro x hx t ht; linarith [h x hx t ht]
  apply nonneg_of_supersolution_cylinder_zeroth_order hn hΩ hb hT hcK
  -- ContinuousOn
  · exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_snd))).continuousOn).sub hcont
  -- ContDiffAt in space
  · intro x hx t ht; exact contDiffAt_const.sub (hspace x hx t ht)
  -- PDE inequality
  · intro x hx t ht
    have hd_u := htime x hx t ht
    -- HasDerivAt for v x
    have h_exp_deriv : HasDerivAt (fun s => Real.exp (K * s)) (K * Real.exp (K * t)) t := by
      have := (Real.hasDerivAt_exp (K * t)).comp t ((hasDerivAt_id t).const_mul K)
      simp [Function.comp_def, mul_one] at this; rwa [mul_comm] at this
    set d_v := M * K * Real.exp (K * t) -
        (laplacian (fun y => u y t) x + f (u x t)) with hd_v_def
    have h_v_deriv : HasDerivAt (v x) d_v t :=
      ((h_exp_deriv.const_mul M).sub hd_u).congr_deriv (by rw [hd_v_def]; ring)
    refine ⟨d_v, h_v_deriv, ?_⟩
    -- laplacian (v · t) x = -laplacian (u · t) x
    have h_lap : laplacian (fun y => v y t) x = -laplacian (fun y => u y t) x := by
      have : (fun y => v y t) = (fun y => M * Real.exp (K * t) + (-(u y t))) := by ext y; ring
      rw [this, laplacian_add n _ _ _ contDiffAt_const (hspace x hx t ht).neg, laplacian_neg]
      unfold laplacian div_field gradient; simp [LinearIsometryEquiv.map_zero]
    rw [h_lap, hd_v_def]
    -- Need: -Δu + c*(M*e^{Kt} - u) - (M*K*e^{Kt} - Δu - f(u)) ≤ 0
    have hc_le : c x t ≤ K := (abs_le.mp (hcK x hx t ht)).2
    nlinarith [hcu x t, Real.exp_pos (K * t), mul_nonneg hM (Real.exp_pos (K * t)).le]
  -- Initial data: M - u x 0 ≥ 0
  · intro x hx; simp only [hv_def]; simp; linarith [h0 x hx]
  -- Lateral data: M*exp(K*t) - u x t ≥ 0
  · intro x hx t ht; simp only [hv_def]; linarith [hside x hx t ht]

end Heat
