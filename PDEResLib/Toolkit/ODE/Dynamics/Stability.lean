import PDEResLib.Toolkit.ODE.Inequalities.ContinuityBootstrap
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
  have hle (x : ℝ) (hx : |x| < δ₀) : x * F x ≤ 0 := by
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · exact (hsign x h hx).le
  have hd {γ : ℝ → ℝ} (hγ : IsSolutionOn F γ) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun t ↦ γ t ^ 2) (2 * (γ t * F (γ t))) t := by
    simpa [mul_assoc] using (hγ t ht).fun_pow 2
  have hanti {γ : ℝ → ℝ} (hγ : IsSolutionOn F γ) {T : ℝ} (h : ∀ u ∈ Icc 0 T, |γ u| < δ₀) :
      AntitoneOn (fun t ↦ γ t ^ 2) (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun u hu ↦ (hd hγ u hu.1).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd hγ u (interior_subset hu).1).hasDerivWithinAt)
      fun u hu ↦ by linarith [hle _ (h u (interior_subset hu))]
  have hbd {γ : ℝ → ℝ} (hγ : IsSolutionOn F γ) (h0 : |γ 0| < δ₀) (t : ℝ) (ht : 0 ≤ t) :
      |γ t| ≤ |γ 0| := by
    obtain ⟨R, hR, hRδ⟩ := exists_between h0
    have := Bootstrap.forall_abs_sub_le_of_continuousOn (q := γ) (a := 0) (b := t) (c := 0) hR
      (fun s hs ↦ (hγ s hs.1).continuousAt.continuousWithinAt) (by simp) (fun s hs h ↦ by
        simpa using sq_le_sq.1 (hanti hγ
          (fun u hu ↦ (by simpa using h u hu : |γ u| ≤ R).trans_lt hRδ)
          (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1) hs.1)) t (right_mem_Icc.2 ht)
    simpa using this
  refine ⟨fun ε hε ↦ ⟨min ε δ₀, lt_min hε hδ₀, fun γ hγ h0 t ht ↦ ?_⟩, δ₀, hδ₀, fun γ hγ h0 ↦ ?_⟩
  · simp only [sub_zero, Real.norm_eq_abs, lt_min_iff] at h0 ⊢
    exact (hbd hγ h0.2 t ht).trans_lt h0.1
  simp only [sub_zero, Real.norm_eq_abs] at h0
  have hδ (t : ℝ) (ht : 0 ≤ t) : |γ t| < δ₀ := (hbd hγ h0 t ht).trans_lt h0
  by_contra hlim
  -- otherwise `|γ|` stays above some `ε > 0`
  obtain ⟨ε, hε, hlb⟩ : ∃ ε > 0, ∀ t, 0 ≤ t → ε ≤ |γ t| := by
    simp only [Metric.tendsto_atTop, dist_zero_right, Real.norm_eq_abs] at hlim
    push Not at hlim
    obtain ⟨ε, hε, h⟩ := hlim
    refine ⟨ε, hε, fun t ht ↦ ?_⟩
    obtain ⟨n, hn, hγn⟩ := h t
    exact hγn.trans (sq_le_sq.1 (hanti hγ (fun u hu ↦ hδ u hu.1) ⟨ht, hn⟩
      (right_mem_Icc.2 (ht.trans hn)) hn))
  -- and `(γ²)'` stays below some `-2c < 0`
  have hK : IsCompact {x : ℝ | ε ≤ |x| ∧ |x| ≤ |γ 0|} :=
    (isCompact_closedBall (0 : ℝ) |γ 0|).of_isClosed_subset
      ((isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)) fun x hx ↦ by simpa using hx.2
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨γ 0, hlb 0 le_rfl, le_rfl⟩
    (continuous_id.mul hF).continuousOn
  have hc : x * F x < 0 := hsign x (abs_pos.1 (hε.trans_le hx.1)) (hx.2.trans_lt h0)
  have hlin (t : ℝ) (ht : 0 ≤ t) : γ t ^ 2 - γ 0 ^ 2 ≤ 2 * (x * F x) * (t - 0) :=
    (convex_Ici 0).image_sub_le_mul_sub_of_deriv_le
      (fun u hu ↦ (hd hγ u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd hγ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hu := interior_subset hu
        rw [(hd hγ u hu).deriv]
        linarith [show γ u * F (γ u) ≤ x * F x from hmax ⟨hlb u hu, hbd hγ h0 u hu⟩])
      0 self_mem_Ici t ht ht
  generalize x * F x = c at hc hlin
  have := hlin ((γ 0 ^ 2 + 1) / (-(2 * c))) (div_nonneg (by positivity) (by linarith))
  rw [show 2 * c * ((γ 0 ^ 2 + 1) / (-(2 * c)) - 0) = -(γ 0 ^ 2 + 1) by field_simp [hc.ne]; ring]
    at this
  linarith [sq_nonneg (γ ((γ 0 ^ 2 + 1) / (-(2 * c))))]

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
  have key {k : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
      (h : (fun x ↦ f x * x ^ k) =O[𝓝 0] fun x ↦ x ^ 4) (hk : k < 4) : f 0 = 0 := by
    have h1 : (fun x ↦ f x * x ^ k) =o[𝓝[≠] 0] fun x ↦ x ^ k :=
      (h.trans_isLittleO (isLittleO_pow_pow hk)).mono nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hf.continuousAt.mono_left nhdsWithin_le_nhds)
      (h1.tendsto_div_nhds_zero.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx)
  have h2 : c₂ = 0 := by
    simpa using key (f := fun x ↦ c₂ + c₃ * x) (k := 2) (by fun_prop)
      (h.congr_left fun x ↦ by ring) (by simp)
  subst h2
  exact ⟨rfl, key (f := fun _ ↦ c₃) (k := 3) (by fun_prop) (h.congr_left fun x ↦ by ring) (by simp)⟩

end ODE
