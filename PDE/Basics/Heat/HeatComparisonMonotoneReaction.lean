import PDE.Basics.Heat.HeatComparisonZerothOrder

/-!
# Comparison principle for `u_t − Δu + F(u)` with a monotone (non-Lipschitz) reaction term

The library's minimum principle with a bounded zeroth-order coefficient
(`Heat.nonneg_of_supersolution_cylinder_zeroth_order`) requires the supersolution inequality at
*every* point of the cylinder. Its proof, however, only uses the inequality at the negative minimum
of the weighted function `e^{−(K+1)t} v`. We record this sharper form:

* `Heat.nonneg_of_supersolution_cylinder_of_neg` — the inequality
  `Δv + c v − v_t ≤ 0` is required only at points where `v(x,t) < 0`.

As a consequence we obtain a comparison principle for semilinear equations with a **nondecreasing**
reaction term `F`, without any Lipschitz condition on `F` (e.g. `F(s) = √s`):

* `Heat.le_of_monotone_reaction` — if
  `u_t − Δu + F(u) ≤ v_t − Δv + F(v)` in `Ω × (0,T]` and `u ≤ v` on the parabolic boundary, then
  `u ≤ v` on `closure Ω × [0,T]`.

Proof: `w = v − u`; where `w < 0` we have `v < u`, so `F(v) ≤ F(u)` and
`Δw − w_t = (Δv − v_t) − (Δu − u_t) ≤ F(v) − F(u) ≤ 0`, i.e. `w` is a supersolution of the heat
equation exactly at its negative points, which is all the minimum principle needs.

Also `Heat.laplacian_const` (the Laplacian of a constant vanishes) and
`Heat.laplacian_sub_of_contDiffAt`.
-/

open Set Filter Topology Heat Bornology

namespace Heat

variable {n : ℕ}

/-- Scalar-multiplication linearity of `laplacian` for `C²` functions on `E n`. -/
private lemma laplacian_const_mul_of_contDiffAt' {c₀ : ℝ} {f : E n → ℝ} {x : E n}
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

/-- The Laplacian of a constant function vanishes. -/
theorem laplacian_const (k : ℝ) (x : E n) : laplacian (fun _ : E n => k) x = 0 := by
  unfold laplacian div_field gradient
  simp [LinearIsometryEquiv.map_zero]

/-- `Δ(f − g) = Δf − Δg` for `C²` functions. -/
theorem laplacian_sub_of_contDiffAt {f g : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y => f y - g y) x = laplacian f x - laplacian g x := by
  have h : (fun y => f y - g y) = fun y => f y + (fun z => -g z) y := by
    funext y; simp [sub_eq_add_neg]
  rw [h, laplacian_add n f (fun z => -g z) x hf hg.neg, laplacian_neg n g x]
  ring

/-- **Minimum principle with bounded zeroth-order coefficient, negative-point form.** The
supersolution inequality `Δv + c v − v_t ≤ 0` is only required at points where `v < 0`. -/
theorem nonneg_of_supersolution_cylinder_of_neg {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hb : IsBounded Ω) {T : ℝ} {v : E n → ℝ → ℝ} {c : E n → ℝ → ℝ} {K : ℝ}
    (hc : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, |c x t| ≤ K)
    (hcont : ContinuousOn (fun p : E n × ℝ => v p.1 p.2) (closure Ω ×ˢ Icc 0 T))
    (hspace : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => v y t) x)
    (htime : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, v x t < 0 → ∃ d, HasDerivAt (v x) d t ∧
      laplacian (fun y => v y t) x + c x t * v x t - d ≤ 0)
    (h0 : ∀ x ∈ closure Ω, 0 ≤ v x 0) (hside : ∀ x ∈ frontier Ω, ∀ t ∈ Icc 0 T, 0 ≤ v x t) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, 0 ≤ v x t := by
  by_cases hΩ_ne : Ω.Nonempty; swap
  · simp only [not_nonempty_iff_eq_empty] at hΩ_ne; simp [hΩ_ne]
  by_contra h_neg; push Not at h_neg
  obtain ⟨x₁, hx₁_cl, t₁, ht₁, hv_neg⟩ := h_neg
  set L := K + 1 with hL_def
  have hK_compact : IsCompact (closure Ω ×ˢ Icc 0 T) := hb.isCompact_closure.prod isCompact_Icc
  have hne : (closure Ω ×ˢ Icc 0 T).Nonempty := ⟨(x₁, t₁), hx₁_cl, ht₁⟩
  set w : E n × ℝ → ℝ := fun p => Real.exp (-(L * p.2)) * v p.1 p.2 with hw_def
  have hw_cont : ContinuousOn w (closure Ω ×ˢ Icc 0 T) := by
    apply ContinuousOn.mul _ hcont
    exact (Real.continuous_exp.comp ((continuous_const.mul continuous_snd).neg)).continuousOn
  have hw_neg : w (x₁, t₁) < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hv_neg
  obtain ⟨⟨x₀, t₀⟩, hxt₀_mem, hxt₀_min⟩ := hK_compact.exists_isMinOn hne hw_cont
  have hw_min_neg : w (x₀, t₀) < 0 := lt_of_le_of_lt (hxt₀_min ⟨hx₁_cl, ht₁⟩) hw_neg
  have hv₀_neg : v x₀ t₀ < 0 := by
    by_contra hge; push Not at hge
    exact absurd (mul_nonneg (Real.exp_pos _).le hge) (not_le.mpr hw_min_neg)
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le hxt₀_mem.2.1 with rfl | h
    · exact absurd (h0 x₀ hxt₀_mem.1) (not_le.mpr hv₀_neg)
    · exact h
  have ht₀_Ioc : t₀ ∈ Ioc 0 T := ⟨ht₀_pos, hxt₀_mem.2.2⟩
  have hx₀_not_fr : x₀ ∉ frontier Ω := by
    intro hfr; exact absurd (hside x₀ hfr t₀ hxt₀_mem.2) (not_le.mpr hv₀_neg)
  have hx₀_Ω : x₀ ∈ Ω := by
    by_contra h; apply hx₀_not_fr; rw [hΩ.frontier_eq]; exact ⟨hxt₀_mem.1, h⟩
  -- spatial analysis
  have hv_cd : ContDiffAt ℝ 2 (fun y => v y t₀) x₀ := hspace x₀ hx₀_Ω t₀ ht₀_Ioc
  have hw_spatial_min : IsLocalMin (fun y => w (y, t₀)) x₀ :=
    eventually_of_mem (mem_of_superset (hΩ.mem_nhds hx₀_Ω) subset_closure)
      (fun y hy => hxt₀_min (show (y, t₀) ∈ closure Ω ×ˢ Icc 0 T from ⟨hy, hxt₀_mem.2⟩))
  have h_neg_cd : ContDiffAt ℝ 2 (fun y => -(Real.exp (-(L * t₀)) * v y t₀)) x₀ :=
    (contDiffAt_const.mul hv_cd).neg
  have h_neg_max : IsLocalMax (fun y => -(Real.exp (-(L * t₀)) * v y t₀)) x₀ :=
    hw_spatial_min.neg
  have h_lapl_neg_le : laplacian (fun y => -(Real.exp (-(L * t₀)) * v y t₀)) x₀ ≤ 0 :=
    local_max_implies_laplacian_nonpos n h_neg_cd h_neg_max
  have h_lapl_eq : laplacian (fun y => -(Real.exp (-(L * t₀)) * v y t₀)) x₀ =
      -(Real.exp (-(L * t₀)) * laplacian (fun y => v y t₀) x₀) := by
    rw [laplacian_neg n, laplacian_const_mul_of_contDiffAt' hv_cd]
  have hv_lapl_nonneg : 0 ≤ laplacian (fun y => v y t₀) x₀ := by
    by_contra hlt; push Not at hlt
    linarith [h_lapl_eq ▸ h_lapl_neg_le, mul_neg_of_pos_of_neg (Real.exp_pos (-(L * t₀))) hlt]
  -- time analysis (the PDE inequality is only used here, where `v x₀ t₀ < 0`)
  obtain ⟨d, hd_deriv, hpde⟩ := htime x₀ hx₀_Ω t₀ ht₀_Ioc hv₀_neg
  have hw_deriv : HasDerivAt (fun t => Real.exp (-(L * t)) * v x₀ t)
      (Real.exp (-(L * t₀)) * (d - L * v x₀ t₀)) t₀ := by
    have h_exp : HasDerivAt (fun t => Real.exp (-(L * t))) (-L * Real.exp (-(L * t₀))) t₀ := by
      have h1 : HasDerivAt (fun t => L * t) (L * 1) t₀ := (hasDerivAt_id t₀).const_mul L
      have h2 := (Real.hasDerivAt_exp (-(L * t₀))).comp t₀ h1.neg
      simp only [Function.comp_def, mul_one] at h2; rwa [mul_comm] at h2
    exact (h_exp.mul hd_deriv).congr_deriv (by ring)
  have hw_dt_le : Real.exp (-(L * t₀)) * (d - L * v x₀ t₀) ≤ 0 := by
    rcases eq_or_lt_of_le ht₀_Ioc.2 with ht₀_eq | ht₀_lt_T
    · have h_min_on : IsLocalMinOn (fun t => Real.exp (-(L * t)) * v x₀ t) (Iic t₀) t₀ :=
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
    · have h_local_min : IsLocalMin (fun t => Real.exp (-(L * t)) * v x₀ t) t₀ :=
        eventually_of_mem (Icc_mem_nhds ht₀_pos ht₀_lt_T)
          fun s hs => hxt₀_min (show (x₀, s) ∈ closure Ω ×ˢ Icc 0 T from ⟨hxt₀_mem.1, hs⟩)
      linarith [h_local_min.hasDerivAt_eq_zero hw_deriv]
  have hd_le : d ≤ L * v x₀ t₀ := by
    by_contra hgt; push Not at hgt
    exact absurd (mul_pos (Real.exp_pos _) (by linarith)) (not_lt.mpr hw_dt_le)
  have hc_le : c x₀ t₀ ≤ K := (abs_le.mp (hc x₀ hx₀_Ω t₀ ht₀_Ioc)).2
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ K - c x₀ t₀ by linarith)
                        (show (0 : ℝ) ≤ -(v x₀ t₀) by linarith)]

/-- **Comparison principle for a nondecreasing reaction term** (no Lipschitz condition): if
`u_t − Δu + F(u) ≤ v_t − Δv + F(v)` in `Ω × (0,T]` and `u ≤ v` on the parabolic boundary, then
`u ≤ v` on `closure Ω × [0,T]`. -/
theorem le_of_monotone_reaction {Ω : Set (E n)} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {T : ℝ} {u v : E n → ℝ → ℝ} {F : ℝ → ℝ} (hF : Monotone F)
    (hu_cont : ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (closure Ω ×ˢ Icc 0 T))
    (hv_cont : ContinuousOn (fun p : E n × ℝ => v p.1 p.2) (closure Ω ×ˢ Icc 0 T))
    (hu_space : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => u y t) x)
    (hv_space : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, ContDiffAt ℝ 2 (fun y => v y t) x)
    (hineq : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, ∃ du dv, HasDerivAt (u x) du t ∧ HasDerivAt (v x) dv t ∧
      du - laplacian (fun y => u y t) x + F (u x t) ≤ dv - laplacian (fun y => v y t) x + F (v x t))
    (h0 : ∀ x ∈ closure Ω, u x 0 ≤ v x 0)
    (hside : ∀ x ∈ frontier Ω, ∀ t ∈ Icc 0 T, u x t ≤ v x t) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, u x t ≤ v x t := by
  have h := nonneg_of_supersolution_cylinder_of_neg hΩ hb (v := fun y s => v y s - u y s)
    (c := fun _ _ => 0) (K := 0) (fun _ _ _ _ => by simp)
    (hv_cont.sub hu_cont)
    (fun x hx t ht => (hv_space x hx t ht).sub (hu_space x hx t ht))
    (fun x hx t ht hneg => by
      obtain ⟨du, dv, hdu, hdv, hle⟩ := hineq x hx t ht
      refine ⟨dv - du, hdv.sub hdu, ?_⟩
      have hlap := laplacian_sub_of_contDiffAt (hv_space x hx t ht) (hu_space x hx t ht)
      rw [hlap]
      have hFle : F (v x t) ≤ F (u x t) := hF (by linarith)
      simp only [zero_mul, add_zero]
      linarith)
    (fun x hx => by linarith [h0 x hx])
    (fun x hx t ht => by linarith [hside x hx t ht])
  intro x hx t ht
  have := h x hx t ht
  linarith

end Heat
