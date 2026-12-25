import PDE.Basics.Heat.HeatMaximumPrincipleND

/-!
# Maximum principle for bounded heat solutions on the whole space

For a bounded continuous `u` on `ℝⁿ × [0,T]` solving `u_t = Δu` on `ℝⁿ × (0,T)`,
`u ≤ sup u(·,0)`. Proof (Evans §2.3, Thm 6 style): the barrier `q(x,t) = |x|² + (2n+1)t` has
`(∂_t − Δ)q = 1`, so `v_ε = u − εq` is a strict subsolution on every cylinder `B_R × (0,T']`;
the maximum principle on the ball puts its maximum on the parabolic boundary, where `v_ε ≤ M` for
`R` large (`v_ε → −∞` as `|x| → ∞`). Let `ε ↓ 0` and `T' ↑ T`.
-/

open Set Filter Topology Heat

namespace Heat

variable {n : ℕ}

/-- The barrier `q(x,t) = |x|² + (2n+1)t`. -/
noncomputable def barrier (n : ℕ) (x : E n) (t : ℝ) : ℝ := ‖x‖ ^ 2 + (2 * n + 1) * t

theorem laplacian_barrier (x : E n) (t : ℝ) :
    laplacian (fun y => barrier n y t) x = 2 * n := by
  unfold barrier
  have hf : ContDiffAt ℝ 2 (fun x' : E n => 1 * ‖x'‖ ^ 2) x :=
    contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id)
  have hg : ContDiffAt ℝ 2 (fun _ : E n => (2 * ↑n + 1) * t) x :=
    contDiffAt_const
  have h1 : (fun y : E n => ‖y‖ ^ 2 + (2 * ↑n + 1) * t) =
    fun y => 1 * ‖y‖ ^ 2 + (2 * ↑n + 1) * t := by simp
  rw [h1, laplacian_add n _ _ x hf hg, laplacian_norm_sq_smul]
  unfold laplacian div_field gradient
  simp [LinearIsometryEquiv.map_zero]

theorem hasDerivAt_barrier (x : E n) (t : ℝ) :
    HasDerivAt (barrier n x) (2 * n + 1) t := by
  show HasDerivAt (fun t' => ‖x‖ ^ 2 + (2 * ↑n + 1) * t') (2 * ↑n + 1 : ℝ) t
  have := (hasDerivAt_const t (‖x‖ ^ 2)).add
    ((hasDerivAt_id t).const_mul (2 * (n : ℝ) + 1))
  simp only [mul_one, zero_add] at this; exact this

private lemma laplacian_v_eq {u : E n → ℝ → ℝ} {ε : ℝ} {x : E n} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (fun y => u y t) x) :
    laplacian (fun y => u y t - ε * barrier n y t) x =
    laplacian (fun y => u y t) x - 2 * ↑n * ε := by
  have heq : (fun y : E n => u y t - ε * barrier n y t) =
      fun y => u y t + (-(ε * barrier n y t)) := by ext y; ring
  have hcd_barrier : ContDiffAt ℝ 2 (fun y : E n => barrier n y t) x := by
    show ContDiffAt ℝ 2 (fun y : E n => ‖y‖ ^ 2 + (2 * ↑n + 1) * t) x
    exact (ContDiffAt.norm_sq ℝ contDiffAt_id).add contDiffAt_const
  have hcd : ContDiffAt ℝ 2 (fun y : E n => -(ε * barrier n y t)) x :=
    (contDiffAt_const.mul hcd_barrier).neg
  have step1 := laplacian_add n (fun y => u y t) (fun y => -(ε * barrier n y t)) x hu hcd
  rw [heq, step1, laplacian_neg]
  have h_barrier_eq : (fun y : E n => ε * barrier n y t) =
      fun y => ε * ‖y‖ ^ 2 + ε * ((2 * ↑n + 1) * t) := by ext y; unfold barrier; ring
  have h1 : laplacian (fun y : E n => ε * barrier n y t) x =
      laplacian (fun y : E n => ε * ‖y‖ ^ 2) x +
        laplacian (fun _ : E n => ε * ((2 * ↑n + 1) * t)) x := by
    conv_lhs => rw [h_barrier_eq]
    exact laplacian_add n _ _ x
      (contDiffAt_const.mul (ContDiffAt.norm_sq ℝ contDiffAt_id)) contDiffAt_const
  have h2 : laplacian (fun y : E n => ε * ‖y‖ ^ 2) x = 2 * ↑n * ε :=
    laplacian_norm_sq_smul n x
  have h3 : laplacian (fun _ : E n => ε * ((2 * ↑n + 1) * t)) x = 0 := by
    unfold laplacian div_field gradient; simp [LinearIsometryEquiv.map_zero]
  linarith

private lemma contDiffAt_barrier (x : E n) (t : ℝ) :
    ContDiffAt ℝ 2 (fun y : E n => barrier n y t) x := by
  show ContDiffAt ℝ 2 (fun y : E n => ‖y‖ ^ 2 + (2 * ↑n + 1) * t) x
  exact (ContDiffAt.norm_sq ℝ contDiffAt_id).add contDiffAt_const

open Metric in
/-- **Whole-space maximum principle for bounded solutions**: if `u` is bounded and continuous on
`ℝⁿ × [0,T]`, `C²` in space and differentiable in time with `u_t = Δu` on `ℝⁿ × (0,T)`, and
`u(·,0) ≤ M`, then `u ≤ M` on `ℝⁿ × [0,T]`. -/
theorem le_of_bounded_heat_solution (hn : 0 < n) {T : ℝ} (hT : 0 < T) {u : E n → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (univ ×ˢ Icc 0 T))
    (hbdd : ∃ B : ℝ, ∀ x t, t ∈ Icc 0 T → |u x t| ≤ B)
    (hspace : ∀ x t, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun y => u y t) x)
    (htime : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (u x) (laplacian (fun y => u y t) x) t)
    {M : ℝ} (hM : ∀ y, u y 0 ≤ M) : ∀ x, ∀ t ∈ Icc 0 T, u x t ≤ M := by
  have h_open : ∀ x₀ : E n, ∀ t₀ ∈ Ioo 0 T, u x₀ t₀ ≤ M := by
    intro x₀ t₀ ht₀
    apply le_of_forall_pos_le_add; intro δ hδ
    have hn_cast : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hb_pos : (0 : ℝ) < barrier n x₀ t₀ + 1 := by
      unfold barrier; push_cast; nlinarith [sq_nonneg ‖x₀‖, ht₀.1]
    set ε := δ / (barrier n x₀ t₀ + 1)
    have hε : 0 < ε := div_pos hδ hb_pos
    obtain ⟨B, hB⟩ := hbdd
    set R := max (‖x₀‖ + 1) ((B - M) / ε + 1) with hR_def
    have hR_pos : (0 : ℝ) < R := lt_max_of_lt_left (by positivity)
    have hx₀_in : x₀ ∈ ball (0 : E n) R := by
      simp only [mem_ball, dist_zero_right]
      linarith [show ‖x₀‖ + 1 ≤ R from le_max_left _ _]
    have hεR2 : ε * R ^ 2 ≥ B - M := by
      have hR_ge : R ≥ (B - M) / ε + 1 := le_max_right _ _
      have hR_ge1 : R ≥ 1 := by
        linarith [le_max_left (‖x₀‖ + 1) ((B - M) / ε + 1), norm_nonneg x₀]
      have hεR : ε * R ≥ B - M + ε := by
        have h1 := mul_le_mul_of_nonneg_left hR_ge hε.le
        rw [mul_add, mul_one] at h1
        have h2 : ε * ((B - M) / ε) = B - M := by field_simp
        linarith
      nlinarith [sq_nonneg (R - 1)]
    -- Define v = u - ε * barrier
    set v : E n → ℝ → ℝ := fun x t => u x t - ε * barrier n x t
    set Ω := ball (0 : E n) R
    have hΩ_open : IsOpen Ω := isOpen_ball
    have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball
    have hΩ_ne : Ω.Nonempty := ⟨0, mem_ball_self hR_pos⟩
    have h_cl_sub : closure (Ω ×ˢ Ioc 0 t₀) ⊆ univ ×ˢ Icc 0 T := by
      rw [closure_prod_eq, closure_Ioc ht₀.1.ne, closure_ball (0 : E n) (ne_of_gt hR_pos)]
      exact prod_mono (subset_univ _) (Icc_subset_Icc le_rfl ht₀.2.le)
    have h_v_cont : ContinuousOn (fun p : E n × ℝ => v p.1 p.2)
        (closure (Ω ×ˢ Ioc 0 t₀)) :=
      (hcont.mono h_cl_sub).sub
        (show Continuous (fun p : E n × ℝ => ε * barrier n p.1 p.2) from by
          show Continuous (fun p : E n × ℝ => ε * (‖p.1‖ ^ 2 + (2 * ↑n + 1) * p.2))
          fun_prop).continuousOn
    have h_ioc_sub : ∀ t, t ∈ Ioc 0 t₀ → t ∈ Ioo 0 T :=
      fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 ht₀.2⟩
    have h_v_space : ∀ x t, (x, t) ∈ Ω ×ˢ Ioc 0 t₀ →
        ContDiffAt ℝ 2 (fun x' => v x' t) x := fun x t ⟨_, ht⟩ =>
      (hspace x t (h_ioc_sub t ht)).sub
        (contDiffAt_const.mul (contDiffAt_barrier x t))
    have h_v_time : ∀ x t, (x, t) ∈ Ω ×ˢ Ioc 0 t₀ →
        DifferentiableWithinAt ℝ (fun t' => v x t') (Iic t₀) t := fun x t ⟨_, ht⟩ =>
      ((htime x t (h_ioc_sub t ht)).sub
        ((hasDerivAt_barrier x t).const_mul ε)).differentiableAt.differentiableWithinAt
    have h_v_pde : ∀ x t, (x, t) ∈ Ω ×ˢ Ioc 0 t₀ →
        derivWithin (fun t' => v x t') (Iic t₀) t ≤
          1 * laplacian (fun x' => v x' t) x := by
      intro x t ⟨_, ht⟩
      have ht_ioo := h_ioc_sub t ht
      have hda : HasDerivAt (v x) (laplacian (fun y => u y t) x -
          ε * (2 * ↑n + 1)) t :=
        (htime x t ht_ioo).sub ((hasDerivAt_barrier x t).const_mul ε)
      have hudwa : UniqueDiffWithinAt ℝ (Iic t₀) t := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact uniqueDiffWithinAt_Iic _
        · exact uniqueDiffWithinAt_of_mem_nhds (Iic_mem_nhds hlt)
      rw [hda.hasDerivWithinAt.derivWithin hudwa, one_mul]
      have hv_lap : laplacian (fun x' => v x' t) x =
          laplacian (fun x' => u x' t) x - 2 * ↑n * ε :=
        laplacian_v_eq (hspace x t ht_ioo)
      rw [hv_lap]; linarith
    have h_max_eq := heat_equation_max_principle_of_slice_regularity hn hΩ_open hΩ_bdd
      hΩ_ne ht₀.1 (by linarith : (0 : ℝ) < 1) v h_v_cont h_v_space h_v_time h_v_pde
    have h_cl_eq : closure (Ω ×ˢ Ioc 0 t₀) = closure Ω ×ˢ Icc 0 t₀ := by
      rw [closure_prod_eq, closure_Ioc ht₀.1.ne]
    have h_cl_comp : IsCompact (closure (Ω ×ˢ Ioc 0 t₀)) := by
      rw [h_cl_eq]; exact hΩ_bdd.isCompact_closure.prod isCompact_Icc
    have h_bdry_le : ∀ p ∈ closure (Ω ×ˢ Ioc 0 t₀) \ (Ω ×ˢ Ioc 0 t₀),
        v p.1 p.2 ≤ M := by
      intro ⟨y, s⟩ ⟨h_in_cl, h_not_in⟩
      rw [h_cl_eq] at h_in_cl
      by_cases hs0 : s = 0
      · subst hs0; show u y 0 - ε * barrier n y 0 ≤ M
        have : barrier n y 0 = ‖y‖ ^ 2 := by unfold barrier; ring
        rw [this]; linarith [hM y, mul_nonneg hε.le (sq_nonneg ‖y‖)]
      · have h_not_ball : y ∉ ball (0 : E n) R := fun hy =>
          h_not_in ⟨hy, lt_of_le_of_ne h_in_cl.2.1 (Ne.symm hs0), h_in_cl.2.2⟩
        have h_norm_ge : R ≤ ‖y‖ := by
          simp only [mem_ball, dist_zero_right, not_lt] at h_not_ball; exact h_not_ball
        calc v y s = u y s - ε * barrier n y s := rfl
          _ ≤ B - ε * R ^ 2 := by
            have hu_le : u y s ≤ B :=
              le_of_abs_le (hB y s ⟨h_in_cl.2.1, le_trans h_in_cl.2.2 ht₀.2.le⟩)
            have hR2_le : R ^ 2 ≤ ‖y‖ ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg y]) h_norm_ge
            have hεb : ε * R ^ 2 ≤ ε * barrier n y s := by
              apply mul_le_mul_of_nonneg_left _ hε.le
              unfold barrier; push_cast; nlinarith [h_in_cl.2.1]
            linarith
          _ ≤ M := by linarith
    have h_bdry_ne : (closure (Ω ×ˢ Ioc 0 t₀) \ (Ω ×ˢ Ioc 0 t₀)).Nonempty := by
      refine ⟨(0, 0), ?_, fun h => lt_irrefl 0 h.2.1⟩
      rw [h_cl_eq]
      exact ⟨subset_closure (mem_ball_self hR_pos), le_rfl, ht₀.1.le⟩
    have hv_le_M : v x₀ t₀ ≤ M :=
      (le_csSup (h_cl_comp.image_of_continuousOn h_v_cont).bddAbove
        ⟨(x₀, t₀), subset_closure ⟨hx₀_in, ht₀.1, le_rfl⟩, rfl⟩).trans
      (h_max_eq ▸ csSup_le (h_bdry_ne.image _)
        (by rintro _ ⟨p, hp, rfl⟩; exact h_bdry_le p hp))
    have hεδ : ε * (barrier n x₀ t₀ + 1) = δ :=
      div_mul_cancel₀ δ (ne_of_gt hb_pos)
    have hu_eq : u x₀ t₀ = v x₀ t₀ + ε * barrier n x₀ t₀ := by
      show u x₀ t₀ = u x₀ t₀ - ε * barrier n x₀ t₀ + ε * barrier n x₀ t₀; ring
    nlinarith [hε.le]
  -- Extend from Ioo 0 T to Icc 0 T
  intro x₀ t₀ ht₀
  rcases eq_or_lt_of_le ht₀.1 with h0 | h_pos
  · rw [← h0]; exact hM x₀
  rcases eq_or_lt_of_le ht₀.2 with hT_eq | h_lt
  · -- t₀ = T: continuity argument
    rw [hT_eq]
    have h_pair : ContinuousWithinAt (fun t => (x₀, t)) (Icc 0 T) T :=
      (Continuous.prodMk_right x₀).continuousWithinAt
    have h_slice_cont : ContinuousWithinAt (fun t => u x₀ t) (Icc 0 T) T :=
      (hcont (x₀, T) ⟨trivial, hT.le, le_rfl⟩).comp h_pair
        (fun t ht => ⟨trivial, ht⟩)
    have hT_pos : 0 < T := hT_eq ▸ h_pos
    have h_cont_Iio : ContinuousWithinAt (fun t => u x₀ t) (Iio T) T := by
      apply h_slice_cont.mono_of_mem_nhdsWithin
      filter_upwards [inter_mem_nhdsWithin (Iio T) (Ici_mem_nhds hT_pos)]
      exact fun t ⟨h1, h2⟩ => ⟨h2, le_of_lt h1⟩
    exact le_of_tendsto h_cont_Iio (by
      filter_upwards [inter_mem_nhdsWithin (Iio T) (Ioi_mem_nhds hT_pos)]
      exact fun t ⟨ht_lt, ht_pos⟩ => h_open x₀ t ⟨ht_pos, ht_lt⟩)
  · exact h_open x₀ t₀ ⟨h_pos, h_lt⟩

/-- **`sup_{ℝⁿ×[0,T]} u = sup_{ℝⁿ} u(·,0)`** for bounded solutions. -/
theorem sSup_eq_sSup_initial (hn : 0 < n) {T : ℝ} (hT : 0 < T) {u : E n → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (univ ×ˢ Icc 0 T))
    (hbdd : ∃ B : ℝ, ∀ x t, t ∈ Icc 0 T → |u x t| ≤ B)
    (hspace : ∀ x t, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun y => u y t) x)
    (htime : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (u x) (laplacian (fun y => u y t) x) t) :
    sSup ((fun p : E n × ℝ => u p.1 p.2) '' (univ ×ˢ Icc 0 T)) =
      sSup (range fun y => u y 0) := by
  obtain ⟨B, hB⟩ := hbdd
  set S := (fun p : E n × ℝ => u p.1 p.2) '' (univ ×ˢ Icc 0 T)
  set I := range fun y : E n => u y 0
  have hI_bdd : BddAbove I :=
    ⟨B, fun _ ⟨y, hy⟩ => hy ▸ le_of_abs_le (hB y 0 ⟨le_rfl, hT.le⟩)⟩
  have hI_ne : I.Nonempty := ⟨u 0 0, 0, rfl⟩
  have hS_bdd : BddAbove S :=
    ⟨B, fun _ ⟨⟨x, t⟩, ⟨_, ht⟩, hxt⟩ => hxt ▸ le_of_abs_le (hB x t ht)⟩
  have hS_ne : S.Nonempty :=
    ⟨u 0 0, ⟨(0, 0), ⟨trivial, left_mem_Icc.mpr hT.le⟩, rfl⟩⟩
  apply le_antisymm
  · -- sSup S ≤ sSup I
    apply csSup_le hS_ne
    rintro _ ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
    exact le_of_bounded_heat_solution hn hT hcont ⟨B, hB⟩ hspace htime
      (fun y => le_csSup hI_bdd ⟨y, rfl⟩) x t ht
  · -- sSup I ≤ sSup S
    apply csSup_le hI_ne
    rintro _ ⟨y, rfl⟩
    exact le_csSup hS_bdd ⟨(y, 0), ⟨trivial, left_mem_Icc.mpr hT.le⟩, rfl⟩

end Heat
