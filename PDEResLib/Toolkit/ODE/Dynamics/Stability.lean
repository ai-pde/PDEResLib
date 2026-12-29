import PDEResLib.Toolkit.ODE.Inequalities.GronwallInequalities

/-!
# Lyapunov Stability of Equilibria for Autonomous ODEs

* `IsSolutionOn F γ` — `γ' = F(γ)` on `[0, ∞)`.
* `IsStable F p`, `IsAsymptoticallyStable F p` — Lyapunov stability / asymptotic stability of the
  equilibrium `p` of `x' = F(x)` (ε–δ over all forward solutions).
* `isAsymptoticallyStable_of_sign` — a scalar equilibrium `0` of `x' = F(x)` with `x F(x) < 0`
  for small `x ≠ 0` is asymptotically stable (Lyapunov function `V = x²`).
* `eq_zero_of_hasDerivAt_mul` — a solution of a linear scalar equation `x' = a(t) x` vanishing at
  `t = 0` vanishes identically (Grönwall); used to show invariance of coordinate axes.
* `coeff_eq_zero_of_isBigO_pow_four` — coefficient matching: `c₂ x² + c₃ x³ = O(x⁴)` forces
  `c₂ = c₃ = 0` (Taylor coefficients of invariant manifolds).
-/

open Set Filter Topology Asymptotics

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `γ` is a forward solution of the autonomous equation `γ' = F(γ)` on `[0, ∞)`. -/
def IsSolutionOn (F : E → E) (γ : ℝ → E) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt γ (F (γ t)) t

/-- **Lyapunov stability** of the equilibrium `p`: solutions starting close to `p` stay close. -/
def IsStable (F : E → E) (p : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ → E, IsSolutionOn F γ → ‖γ 0 - p‖ < δ → ∀ t, 0 ≤ t → ‖γ t - p‖ < ε

/-- **Asymptotic stability**: stable, and solutions starting close to `p` converge to `p`. -/
def IsAsymptoticallyStable (F : E → E) (p : E) : Prop :=
  IsStable F p ∧ ∃ δ > 0, ∀ γ : ℝ → E, IsSolutionOn F γ → ‖γ 0 - p‖ < δ → Tendsto γ atTop (𝓝 p)

/-- **Scalar sign criterion.** If `F` is continuous and `x F(x) < 0` for `0 < |x| < δ₀`, then the
equilibrium `0` of `x' = F(x)` is asymptotically stable (`V = x²` is a strict Lyapunov function). -/
theorem isAsymptoticallyStable_of_sign {F : ℝ → ℝ} (hF : Continuous F) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsign : ∀ x : ℝ, x ≠ 0 → |x| < δ₀ → x * F x < 0) : IsAsymptoticallyStable F 0 := by
  have hsign_le : ∀ x : ℝ, |x| < δ₀ → x * F x ≤ 0 := by
    intro x hx
    by_cases h : x = 0
    · subst h; simp
    · exact (hsign x h hx).le
  have hcont_sol : ∀ γ : ℝ → ℝ, IsSolutionOn F γ → ContinuousOn γ (Ici 0) :=
    fun γ hγ s hs ↦ (hγ s hs).continuousAt.continuousWithinAt
  have V_anti_Icc : ∀ γ : ℝ → ℝ, IsSolutionOn F γ → ∀ T : ℝ, 0 ≤ T →
      (∀ u ∈ Ioo 0 T, |γ u| < δ₀) → AntitoneOn (γ * γ) (Icc 0 T) := by
    intro γ hγ T hT hbd
    exact antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      ((hcont_sol γ hγ |>.mono Icc_subset_Ici_self).mul
        (hcont_sol γ hγ |>.mono Icc_subset_Ici_self))
      (fun u hu ↦ by rw [interior_Icc] at hu
                     exact ((hγ u hu.1.le).mul
                     (hγ u hu.1.le)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [interior_Icc] at hu; rw [((hγ u hu.1.le).mul (hγ u hu.1.le)).deriv]
                     nlinarith [hsign_le (γ u) (hbd u hu)])
  have trap : ∀ γ : ℝ → ℝ, IsSolutionOn F γ → |γ 0| < δ₀ → ∀ t, 0 ≤ t → |γ t| < δ₀ := by
    intro γ hγ hγ0 t ht; by_contra habs; push Not at habs
    set S := Icc 0 t ∩ (fun s ↦ |γ s|) ⁻¹' (Ici δ₀)
    obtain ⟨t₁, ht₁S, ht₁_min⟩ :=
      (isCompact_Icc.of_isClosed_subset
        (hcont_sol γ hγ |>.mono Icc_subset_Ici_self |>.abs.preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici)
        inter_subset_left).exists_isMinOn
        ⟨t, ⟨ht, le_rfl⟩, habs⟩ continuousOn_id
    have ht₁_pos : 0 < t₁ := by
      rcases ht₁S.1.1.lt_or_eq with h | h
      · exact h
      · exact absurd hγ0 (not_lt.mpr (show δ₀ ≤ |γ 0| from h ▸ ht₁S.2))
    have hV := (V_anti_Icc γ hγ t₁ ht₁_pos.le (fun u hu ↦ by
        by_contra h; push Not at h
        exact not_lt.mpr (ht₁_min ⟨⟨hu.1.le, hu.2.le.trans ht₁S.1.2⟩, h⟩) hu.2))
      (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos.le
    simp only [Pi.mul_apply] at hV
    linarith [mul_self_le_mul_self hδ₀.le ht₁S.2, mul_self_lt_mul_self (abs_nonneg (γ 0)) hγ0,
              abs_mul_abs_self (γ t₁), abs_mul_abs_self (γ 0)]
  have abs_le_init : ∀ γ : ℝ → ℝ, IsSolutionOn F γ → |γ 0| < δ₀ →
      ∀ t, 0 ≤ t → |γ t| ≤ |γ 0| := by
    intro γ hγ hγ0 t ht
    have hV := (V_anti_Icc γ hγ t ht (fun u hu ↦ trap γ hγ hγ0 u hu.1.le))
      (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    simp only [Pi.mul_apply] at hV
    nlinarith [abs_mul_abs_self (γ t), abs_mul_abs_self (γ 0),
               abs_nonneg (γ t), abs_nonneg (γ 0)]
  refine ⟨fun ε hε ↦ ⟨min ε (δ₀ / 2), by positivity, fun γ hγ hγ0 t ht ↦ ?_⟩, ?_⟩
  · simp only [sub_zero, Real.norm_eq_abs] at hγ0 ⊢
    exact lt_of_le_of_lt (abs_le_init γ hγ (by linarith [min_le_right ε (δ₀ / 2)]) t ht)
      (lt_of_lt_of_le hγ0 (min_le_left _ _))
  refine ⟨δ₀ / 2, by positivity, fun γ hγ hγ0 ↦ ?_⟩
  simp only [sub_zero, Real.norm_eq_abs] at hγ0
  have hγ0' : |γ 0| < δ₀ := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hγ0z : γ 0 = 0
  · exact ⟨0, fun t ht ↦ by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (abs_le_init γ hγ hγ0' t ht) (by rw [hγ0z, abs_zero]; exact hε)⟩
  by_contra h_neg; push Not at h_neg
  have h_lb : ∀ t, 0 ≤ t → ε ≤ |γ t| := by
    intro t ht
    obtain ⟨n, hnt, hn⟩ := h_neg t
    rw [Real.dist_eq, sub_zero] at hn
    have hV := (V_anti_Icc γ hγ n (ht.trans hnt) (fun u hu ↦ trap γ hγ hγ0' u hu.1.le))
      (⟨ht, hnt⟩ : t ∈ Icc 0 n) (right_mem_Icc.mpr (ht.trans hnt)) hnt
    simp only [Pi.mul_apply] at hV
    nlinarith [abs_mul_abs_self (γ t), abs_mul_abs_self (γ n), abs_nonneg (γ t)]
  set K := {x : ℝ | ε ≤ |x| ∧ |x| ≤ |γ 0|}
  have hK_compact : IsCompact K :=
    isCompact_Icc (a := -|γ 0|) (b := |γ 0|) |>.of_isClosed_subset
      ((isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const))
      (fun x ⟨_, hM⟩ ↦ abs_le.mp hM)
  obtain ⟨x₀, hx₀K, hx₀_max⟩ := hK_compact.exists_isMaxOn
    ⟨γ 0, h_lb 0 le_rfl, le_refl _⟩ ((continuous_id.mul hF).continuousOn)
  have hx₀_ne : x₀ ≠ 0 :=
    fun h ↦ by linarith [hx₀K.1, show |x₀| = 0 from by rw [h, abs_zero]]
  have hx₀_neg : x₀ * F x₀ < 0 :=
    hsign x₀ hx₀_ne (lt_of_le_of_lt hx₀K.2 hγ0')
  set c := -(x₀ * F x₀) with hc_def
  have hc : 0 < c := by linarith
  set T := (γ 0 * γ 0 + 1) / (2 * c) with hT_def
  have hT : 0 < T := div_pos (by nlinarith [mul_self_nonneg (γ 0)]) (by positivity)
  set lin : ℝ → ℝ := fun t ↦ 2 * c * t
  have hd_lin : ∀ u : ℝ, HasDerivAt lin (2 * c) u := by
    intro u; have := (hasDerivAt_id u).const_mul (2 * c); rwa [mul_one] at this
  have hW_anti : AntitoneOn (γ * γ + lin) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (((hcont_sol γ hγ |>.mono Icc_subset_Ici_self).mul
        (hcont_sol γ hγ |>.mono Icc_subset_Ici_self)).add
        ((continuous_const.mul continuous_id).continuousOn)) ?_ ?_
    · intro u hu; rw [interior_Icc] at hu
      exact ((hγ u hu.1.le).mul (hγ u hu.1.le) |>.add
      (hd_lin u)).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu
      rw [((hγ u hu.1.le).mul (hγ u hu.1.le) |>.add (hd_lin u)).deriv]
      have h_ub : γ u * F (γ u) ≤ x₀ * F x₀ :=
        hx₀_max ⟨h_lb u hu.1.le, abs_le_init γ hγ hγ0' u hu.1.le⟩
      nlinarith [mul_comm (F (γ u)) (γ u)]
  have hW := hW_anti (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le
  simp only [Pi.mul_apply, Pi.add_apply, lin, mul_zero, add_zero] at hW
  linarith [mul_self_nonneg (γ T), show 2 * c * T = γ 0 * γ 0 + 1 from
    by rw [hT_def]; field_simp [ne_of_gt hc]]

/-- A solution of the linear scalar equation `x' = a(t) x` (with `a` continuous on `[0,∞)`)
which vanishes at `t = 0` vanishes on `[0, ∞)` (Grönwall for `x²`). -/
theorem eq_zero_of_hasDerivAt_mul {x a : ℝ → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (a t * x t) t)
    (ha : ContinuousOn a (Ici 0)) (h0 : x 0 = 0) {t : ℝ} (ht : 0 ≤ t) : x t = 0 := by
  have ha' := ha.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr ht⟩ : (Icc 0 t).Nonempty) ha'
  have hx_cont : ContinuousOn x (Icc 0 t) :=
    fun s hs ↦ (hx s hs.1).continuousAt.continuousWithinAt
  have hV_cont : ContinuousOn (x * x) (Icc 0 t) := hx_cont.mul hx_cont
  have hV_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (x * x)
      (a s * x s * x s + x s * (a s * x s)) s :=
    fun s hs ↦ (hx s hs.1.le).mul (hx s hs.1.le)
  have hV_ineq : ∀ s ∈ Ioo 0 t,
      a s * x s * x s + x s * (a s * x s) ≤ (2 * a s₀) * ((x * x) s) := by
    intro s hs
    have has : a s ≤ a s₀ := hmax (Ioo_subset_Icc_self hs)
    change a s * x s * x s + x s * (a s * x s) ≤ 2 * a s₀ * (x s * x s)
    nlinarith [sq_nonneg (x s)]
  have hle := Gronwall.le_mul_exp_of_hasDerivAt_le_Icc hV_cont hV_deriv hV_ineq
    (right_mem_Icc.mpr ht)
  simp only [Pi.mul_apply, h0, mul_zero, zero_mul] at hle
  exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))

/-- **Coefficient matching.** If `c₂ x² + c₃ x³ = O(x⁴)` as `x → 0` then `c₂ = c₃ = 0`. -/
theorem coeff_eq_zero_of_isBigO_pow_four {c₂ c₃ : ℝ}
    (h : (fun x : ℝ ↦ c₂ * x ^ 2 + c₃ * x ^ 3) =O[𝓝 0] fun x ↦ x ^ 4) : c₂ = 0 ∧ c₃ = 0 := by
  obtain ⟨C, hC⟩ := h.bound
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ, hbound⟩ := hC
  have key : ∀ x : ℝ, 0 < x → x < δ → |c₂ + c₃ * x| ≤ C * x ^ 2 := by
    intro x hx hxδ
    have hb := hbound (y := x) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hx])
    simp only [Real.norm_eq_abs] at hb
    have hx2pos : (0 : ℝ) < x ^ 2 := by positivity
    rw [show c₂ * x ^ 2 + c₃ * x ^ 3 = x ^ 2 * (c₂ + c₃ * x) from by ring,
        abs_mul, abs_of_pos hx2pos,
        show x ^ 4 = x ^ 2 * x ^ 2 from by ring,
        abs_of_pos (by positivity : x ^ 2 * x ^ 2 > 0)] at hb
    exact le_of_mul_le_mul_left (by linarith) hx2pos
  set M := |C| + |c₃| + 1 with hM_def
  have hM : 0 < M := by positivity
  have hc₂ : c₂ = 0 := by
    rw [← abs_nonpos_iff]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set t := min (δ / 2) (min 1 (ε / M))
    have ht : 0 < t := by positivity
    have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have htM : t ≤ ε / M := (min_le_right _ _).trans (min_le_right _ _)
    have h1 := key t ht htδ
    have h_tri : |c₂| ≤ |c₂ + c₃ * t| + |c₃| * t := by
      have := abs_add_le (c₂ + c₃ * t) (-(c₃ * t))
      rw [show (c₂ + c₃ * t) + -(c₃ * t) = c₂ from by ring, abs_neg, abs_mul,
          abs_of_pos ht] at this
      exact this
    have h_Ct : C * t ^ 2 ≤ |C| * t := by
      have := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg t)
      have := mul_le_mul_of_nonneg_left (show t ^ 2 ≤ t from by nlinarith) (abs_nonneg C)
      linarith
    calc |c₂| ≤ |c₂ + c₃ * t| + |c₃| * t := h_tri
      _ ≤ C * t ^ 2 + |c₃| * t := by linarith
      _ ≤ |C| * t + |c₃| * t := by linarith
      _ = (|C| + |c₃|) * t := by ring
      _ ≤ (|C| + |c₃|) * (ε / M) := mul_le_mul_of_nonneg_left htM (by positivity)
      _ < M * (ε / M) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := by field_simp
      _ = 0 + ε := by ring
  have hc₃ : c₃ = 0 := by
    rw [← abs_nonpos_iff]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set t := min (δ / 2) (ε / (|C| + 1))
    have ht : 0 < t := by positivity
    have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have htC : t ≤ ε / (|C| + 1) := min_le_right _ _
    have h1 := key t ht htδ
    rw [hc₂, zero_add] at h1
    rw [abs_mul, abs_of_pos ht] at h1
    have h2 : |c₃| ≤ C * t := by nlinarith
    calc |c₃| ≤ C * t := h2
      _ ≤ |C| * t := by nlinarith [le_abs_self C]
      _ ≤ |C| * (ε / (|C| + 1)) := mul_le_mul_of_nonneg_left htC (abs_nonneg C)
      _ < (|C| + 1) * (ε / (|C| + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := by field_simp
      _ = 0 + ε := by ring
  exact ⟨hc₂, hc₃⟩

end ODE
