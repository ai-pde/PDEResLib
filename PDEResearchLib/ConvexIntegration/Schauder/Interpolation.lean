import PDEResearchLib.ConvexIntegration.Schauder.HolderBasic

/-!
# Schauder theory on the torus, III: interpolation inequalities

For smooth periodic `u` on `Fin d → ℝ`, `α ∈ (0, 1)` and every `ε > 0` there is `C_ε` with
* `‖∂ᵢ u‖₀ ≤ ε Σₖₗ [∂ₖ∂ₗ u]_α + C_ε ‖u‖₀` (`exists_interp_sup_pd`);
* `[u]_α ≤ ε Σₖₗ [∂ₖ∂ₗ u]_α + C_ε ‖u‖₀` (`exists_interp_holder`);
* `[∂ᵢ u]_α ≤ ε Σₖₗ [∂ₖ∂ₗ u]_α + C_ε ‖u‖₀` (`exists_interp_holder_pd`).
They follow from Taylor's formula along coordinate lines, `‖∂ₖ∂ₗu‖₀ ≤ [∂ₖ∂ₗ u]_α` (second
derivatives of periodic functions have zero mean) and `eHolderNorm_le_interp`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal NNReal ContDiff

namespace Schauder

variable {n : ℕ}

section aux

variable {d : ℕ}

/-- Derivative of `φ` along the coordinate line `s ↦ x + s eᵢ`. -/
theorem hasDerivAt_comp_line {φ : (Fin d → ℝ) → ℝ} (hφ : Differentiable ℝ φ) (x : Fin d → ℝ)
    (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (x + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)))
      (pd i φ (x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ))) t := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • (Pi.single i (1 : ℝ) : Fin d → ℝ))
      (Pi.single i (1 : ℝ) : Fin d → ℝ) t := by
    simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : Fin d → ℝ)).const_add x
  exact (hφ _).hasFDerivAt.comp_hasDerivAt t h1

/-- Taylor along a coordinate line: `|∂ᵢu(x)| ≤ 2M/r + B r` if `|u| ≤ M` and `|∂ᵢ∂ᵢu| ≤ B`. -/
theorem abs_pd_le_of_line {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin d) {M B r : ℝ}
    (hM : ∀ x, |u x| ≤ M) (hB : ∀ x, |pd i (pd i u) x| ≤ B) (hr : 0 < r) (x : Fin d → ℝ) :
    |pd i u x| ≤ 2 * M / r + B * r := by
  set e : Fin d → ℝ := Pi.single i (1 : ℝ) with he
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hpd : Differentiable ℝ (pd i u) :=
    (contDiff_pd (k := 1) hu (by norm_num) i).differentiable (by norm_num)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have hψ : ∀ t, |pd i u (x + t • e) - pd i u x| ≤ B * |t| := by
    intro t
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => pd i u (x + s • e)) (f' := fun s => pd i (pd i u) (x + s • e))
      (s := univ) (C := B)
      (fun s _ => (hasDerivAt_comp_line hpd x i s).hasDerivWithinAt)
      (fun s _ => by rw [Real.norm_eq_abs]; exact hB _) convex_univ (mem_univ 0) (mem_univ t)
    simpa [Real.norm_eq_abs] using this
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => u (x + s • e) - s * pd i u x)
      (f' := fun s => pd i u (x + s • e) - pd i u x) (s := Icc 0 r) (C := B * r)
      (fun s _ => ((hasDerivAt_comp_line hud x i s).sub
        (by simpa using (hasDerivAt_id s).mul_const (pd i u x))).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs]
        refine (hψ s).trans ?_
        rw [abs_of_nonneg hs.1]
        exact mul_le_mul_of_nonneg_left hs.2 hB0)
      (convex_Icc 0 r) (left_mem_Icc.2 hr.le) (right_mem_Icc.2 hr.le)
  simp only [zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs] at hh
  rw [abs_of_pos hr] at hh
  have h1 := hM (x + r • e)
  have h2 := hM x
  have key : r * |pd i u x| ≤ 2 * M + B * r * r := by
    have : |r * pd i u x| ≤ |u (x + r • e)| + |u x| + |u (x + r • e) - r * pd i u x - u x| := by
      calc |r * pd i u x| = |(u (x + r • e) - u x) - (u (x + r • e) - r * pd i u x - u x)| := by
            ring_nf
        _ ≤ |u (x + r • e) - u x| + |u (x + r • e) - r * pd i u x - u x| := abs_sub _ _
        _ ≤ |u (x + r • e)| + |u x| + |u (x + r • e) - r * pd i u x - u x| := by
            gcongr; exact abs_sub _ _
    rw [abs_mul, abs_of_pos hr] at this
    linarith
  rw [div_add' _ _ _ hr.ne', le_div_iff₀ hr]
  linarith

/-- The operator norm of `Df(x)` (sup norm on `ℝ^d`) is at most `Σᵢ |∂ᵢ f(x)|`. -/
theorem norm_fderiv_le_sum_abs_pd (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ‖fderiv ℝ φ x‖ ≤ ∑ i, |pd i φ x| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => abs_nonneg _) fun v => ?_
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← pd_apply, mul_comm]
  gcongr
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm v i

/-- If `φ` is continuously differentiable and `φ` is periodic, then the supremum norm of `fderiv ℝ
φ` is bounded above by `∑ i, supNorm (pd i φ)`. -/
theorem supNorm_fderiv_le_sum {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hp : IsPeriodic φ) :
    supNorm (fderiv ℝ φ) ≤ ∑ i, supNorm (pd i φ) := by
  refine supNorm_le (Finset.sum_nonneg fun i _ => supNorm_nonneg _) fun x => ?_
  refine (norm_fderiv_le_sum_abs_pd φ x).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Real.norm_eq_abs]
  exact (hp.pd i).norm_le_supNorm (continuous_pd hφ le_rfl i) x

/-- Young's inequality in the form `a^{1-α} b^α ≤ c^{-α/(1-α)} a + c b`. -/
theorem rpow_mul_rpow_le_young {a b c α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hα0 : 0 < α) (hα1 : α < 1) :
    a ^ (1 - α) * b ^ α ≤ c ^ (-(α / (1 - α))) * a + c * b := by
  have hK : 0 < c ^ (-(α / (1 - α))) := Real.rpow_pos_of_pos hc _
  have h1α : (1 - α) ≠ 0 := by linarith
  have e : a ^ (1 - α) * b ^ α = (c ^ (-(α / (1 - α))) * a) ^ (1 - α) * (c * b) ^ α := by
    rw [Real.mul_rpow hK.le ha, Real.mul_rpow hc.le hb, ← Real.rpow_mul hc.le]
    have : -(α / (1 - α)) * (1 - α) = -α := by field_simp
    rw [this, Real.rpow_neg hc.le]
    have : c ^ α ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    field_simp
  rw [e]
  have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - α) (w₂ := α)
    (p₁ := c ^ (-(α / (1 - α))) * a) (p₂ := c * b) (by linarith) hα0.le (by positivity)
    (by positivity) (by ring)
  refine this.trans ?_
  have h3 : 0 ≤ c ^ (-(α / (1 - α))) * a := by positivity
  have h4 : 0 ≤ c * b := by positivity
  nlinarith

/-- `a^{1-α} b^α ≤ a + b`. -/
theorem rpow_mul_rpow_le_add {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) : a ^ (1 - α) * b ^ α ≤ a + b := by
  have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - α) (w₂ := α) (p₁ := a) (p₂ := b)
    (by linarith) hα0 ha hb (by ring)
  refine this.trans ?_
  nlinarith

/-- If `A ≠ ⊤` and `0 ≤ M`, then `(ε : ℝ≥0∞) * A + C * ENNReal.ofReal M` equals the nonnegative
extended-real value of `ε * A.toReal + C * M`. -/
theorem coe_mul_add_coe_mul_ofReal {A : ℝ≥0∞} (hA : A ≠ ⊤) (ε C : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    (ε : ℝ≥0∞) * A + C * ENNReal.ofReal M = ENNReal.ofReal (ε * A.toReal + C * M) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_toReal hA]

/-- If `0 < ε`, then `(ε : ℝ≥0∞) * ⊤ + x` equals `⊤`. -/
theorem mul_add_top {ε : ℝ≥0} (hε : 0 < ε) (x : ℝ≥0∞) : (ε : ℝ≥0∞) * ⊤ + x = ⊤ := by
  rw [ENNReal.mul_top (by exact_mod_cast hε.ne'), top_add]

end aux

/-- `Σₖ ‖∂ₖ∂ᵢ u‖₀ ≤ Σₖₗ [∂ₖ∂ₗ u]_α` (second derivatives have zero mean). -/
theorem sum_supNorm_pd_pd_le {α : ℝ≥0} {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hp : IsPeriodic u) (hA : ∑ k, ∑ l, eHolderNorm α (pd k (pd l u)) ≠ ⊤) (i : Fin (n + 1)) :
    ∑ k, supNorm (pd k (pd i u)) ≤ (∑ k, ∑ l, eHolderNorm α (pd k (pd l u))).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hA,
    ENNReal.ofReal_sum_of_nonneg fun k _ => supNorm_nonneg _]
  refine Finset.sum_le_sum fun k _ => ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun l => eHolderNorm α (pd k (pd l u)))
    (fun _ _ => bot_le) (Finset.mem_univ i))
  have hc : ContDiff ℝ 1 (pd i u) := (contDiff_pd_smooth hu i).of_le (by norm_cast)
  exact ofReal_supNorm_le_eHolderNorm_of_integral_eq_zero ((hp.pd i).pd k)
    (continuous_pd hc le_rfl k) (integral_pd_eq_zero hc (hp.pd i) k)

/-- Assume `u` is smooth, `u` is periodic, and `∑ k, ∑ l, eHolderNorm α (pd k (pd l u)) ≠ ⊤`. Then
the supremum norm of `pd i (pd i u)` is bounded above by `(∑ k, ∑ l, eHolderNorm α (pd k (pd l
u))).toReal`. -/
theorem supNorm_pd_pd_self_le {α : ℝ≥0} {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hp : IsPeriodic u) (hA : ∑ k, ∑ l, eHolderNorm α (pd k (pd l u)) ≠ ⊤) (i : Fin (n + 1)) :
    supNorm (pd i (pd i u)) ≤ (∑ k, ∑ l, eHolderNorm α (pd k (pd l u))).toReal :=
  (Finset.single_le_sum (f := fun k => supNorm (pd k (pd i u))) (fun _ _ => supNorm_nonneg _)
    (Finset.mem_univ i)).trans (sum_supNorm_pd_pd_le hu hp hA i)

/-- `‖∂ᵢu‖₀ ≤ 2‖u‖₀/r + r ‖∂ᵢ∂ᵢu‖₀` for every `r > 0`. -/
theorem supNorm_pd_le {d : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (hp : IsPeriodic u)
    (i : Fin d) {r : ℝ} (hr : 0 < r) :
    supNorm (pd i u) ≤ 2 * supNorm u / r + supNorm (pd i (pd i u)) * r := by
  have hM : ∀ x, |u x| ≤ supNorm u := fun x => by
    simpa [Real.norm_eq_abs] using hp.norm_le_supNorm hu.continuous x
  have hB : ∀ x, |pd i (pd i u) x| ≤ supNorm (pd i (pd i u)) := fun x => by
    simpa [Real.norm_eq_abs] using
      ((hp.pd i).pd i).norm_le_supNorm (contDiff_pd_pd hu i i).continuous x
  have h0 : 0 ≤ 2 * supNorm u / r + supNorm (pd i (pd i u)) * r := by
    have := supNorm_nonneg u
    have := supNorm_nonneg (pd i (pd i u))
    positivity
  refine supNorm_le h0 fun x => ?_
  rw [Real.norm_eq_abs]
  exact abs_pd_le_of_line (hu.of_le (by norm_cast)) i hM hB hr x

/-- A small multiple of the second-derivative Hölder norms and a multiple of the function's
supremum norm control each first derivative in supremum norm for smooth periodic data. -/
theorem exists_interp_sup_pd {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ u : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ ∞ u → IsPeriodic u → ∀ i,
      ENNReal.ofReal (supNorm (pd i u))
        ≤ ε * ∑ k, ∑ l, eHolderNorm α (pd k (pd l u)) + C * ENNReal.ofReal (supNorm u) := by
  have _ : (0 : ℝ≥0) < 1 := hα0.trans hα1
  refine ⟨2 / ε, fun u hu hp i => ?_⟩
  by_cases hA : ∑ k, ∑ l, eHolderNorm α (pd k (pd l u)) = ⊤
  · rw [hA, mul_add_top hε]; exact le_top
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hM := supNorm_nonneg u
  rw [coe_mul_add_coe_mul_ofReal hA _ _ hM]
  refine ENNReal.ofReal_le_ofReal ((supNorm_pd_le hu hp i hε').trans ?_)
  have hB := supNorm_pd_pd_self_le hu hp hA i
  push_cast
  have : 2 * supNorm u / (ε : ℝ) = 2 / ε * supNorm u := by ring
  rw [this]
  nlinarith

/-- For a smooth periodic function, its Hölder norm is bounded by an arbitrarily small multiple of
the second-derivative Hölder norms plus a multiple of its supremum norm. -/
theorem exists_interp_holder {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ u : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ ∞ u → IsPeriodic u →
      eHolderNorm α u
        ≤ ε * ∑ k, ∑ l, eHolderNorm α (pd k (pd l u)) + C * ENNReal.ofReal (supNorm u) := by
  obtain ⟨C₁, hC₁⟩ := exists_interp_sup_pd (n := n) hα0 hα1 (ε := ε / (n + 1)) (by positivity)
  refine ⟨2 + (n + 1) * C₁, fun u hu hp => ?_⟩
  by_cases hA : ∑ k, ∑ l, eHolderNorm α (pd k (pd l u)) = ⊤
  · rw [hA, mul_add_top hε]; exact le_top
  set T := (∑ k, ∑ l, eHolderNorm α (pd k (pd l u))).toReal
  set M := supNorm u
  have hM : 0 ≤ M := supNorm_nonneg u
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hS : ∀ i, supNorm (pd i u) ≤ (ε / (n + 1) : ℝ≥0) * T + C₁ * M := fun i => by
    have := hC₁ u hu hp i
    rw [coe_mul_add_coe_mul_ofReal hA _ _ hM] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_cast)
  have hL := supNorm_fderiv_le_sum hu1 hp
  have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  refine (eHolderNorm_le_interp hp hu1 hα1.le).trans ?_
  rw [coe_mul_add_coe_mul_ofReal hA _ _ hM]
  refine ENNReal.ofReal_le_ofReal ((rpow_mul_rpow_le_add (by positivity) (supNorm_nonneg _)
    α.2 hα').trans ?_)
  have hsum : ∑ i : Fin (n + 1), supNorm (pd i u)
      ≤ ∑ _i : Fin (n + 1), ((ε / (n + 1) : ℝ≥0) * T + C₁ * M) := Finset.sum_le_sum fun i _ => hS i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn : (0 : ℝ) < n + 1 := by positivity
  have e : ((n + 1 : ℕ) : ℝ) * (((ε / (n + 1) : ℝ≥0) : ℝ) * T + C₁ * M)
      = ε * T + (n + 1) * C₁ * M := by
    push_cast
    field_simp
  rw [e] at hsum
  push_cast
  nlinarith

/-- Each first derivative of a smooth periodic function satisfies a Hölder interpolation estimate
between the second-derivative Hölder norms and the function's supremum norm. -/
theorem exists_interp_holder_pd {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ u : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ ∞ u → IsPeriodic u → ∀ i,
      eHolderNorm α (pd i u)
        ≤ ε * ∑ k, ∑ l, eHolderNorm α (pd k (pd l u)) + C * ENNReal.ofReal (supNorm u) := by
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hα0' : (0 : ℝ) < α := by exact_mod_cast hα0
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  set K : ℝ := ((ε : ℝ) / 2) ^ (-((α : ℝ) / (1 - α))) with hKdef
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  set ε₁ : ℝ≥0 := ⟨ε / (4 * K), by positivity⟩
  have hε₁ : 0 < ε₁ := by
    change (0 : ℝ) < ε / (4 * K)
    positivity
  obtain ⟨C₁, hC₁⟩ := exists_interp_sup_pd (n := n) hα0 hα1 hε₁
  refine ⟨(2 * K * C₁).toNNReal, fun u hu hp i => ?_⟩
  by_cases hA : ∑ k, ∑ l, eHolderNorm α (pd k (pd l u)) = ⊤
  · rw [hA, mul_add_top hε]; exact le_top
  set T := (∑ k, ∑ l, eHolderNorm α (pd k (pd l u))).toReal
  set M := supNorm u
  have hM : 0 ≤ M := supNorm_nonneg u
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hS : supNorm (pd i u) ≤ ε₁ * T + C₁ * M := by
    have := hC₁ u hu hp i
    rw [coe_mul_add_coe_mul_ofReal hA _ _ hM] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  have hc : ContDiff ℝ 1 (pd i u) := (contDiff_pd_smooth hu i).of_le (by norm_cast)
  have hL : supNorm (fderiv ℝ (pd i u)) ≤ T :=
    (supNorm_fderiv_le_sum hc (hp.pd i)).trans (sum_supNorm_pd_pd_le hu hp hA i)
  refine (eHolderNorm_le_interp (hp.pd i) hc hα1.le).trans ?_
  rw [coe_mul_add_coe_mul_ofReal hA _ _ hM]
  refine ENNReal.ofReal_le_ofReal ((rpow_mul_rpow_le_young
    (by have := supNorm_nonneg (pd i u); positivity) (supNorm_nonneg _)
    (by positivity : (0 : ℝ) < ε / 2) hα0' hα1').trans ?_)
  rw [← hKdef]
  have hε₁' : (ε₁ : ℝ) = ε / (4 * K) := rfl
  have e : K * (2 * ((ε₁ : ℝ) * T + C₁ * M)) = ε / 2 * T + 2 * K * C₁ * M := by
    rw [hε₁']
    field_simp
    ring
  have h1 : K * (2 * supNorm (pd i u)) ≤ K * (2 * ((ε₁ : ℝ) * T + C₁ * M)) := by gcongr
  rw [e] at h1
  have h2 : (ε : ℝ) / 2 * supNorm (fderiv ℝ (pd i u)) ≤ ε / 2 * T := by gcongr
  rw [Real.coe_toNNReal _ (by positivity)]
  linarith

end Schauder
