import PDEResLib.EllipticRegularity.Nonlocal.ParabolicViscosity.Basic

/-!
# The comparison principle for parabolic nonlocal equations in the viscosity sense

Let `I` be a translation invariant elliptic nonlocal operator of order `σ ∈ (0, 2)` and `Ω` a
bounded open set. A subsolution `u` and a supersolution `v` of `∂ₜu − I u = f` in `(0, T] × Ω` with
`u ≤ v` at the time `0` and outside `Ω` satisfy `u ≤ v`.

## Main results

* `IsParabolicNonlocalUpperSub.le_add_mul`: comparison with different right-hand sides,
  `u ≤ v + C₀ t` if the right-hand sides differ by `C₀`.
* `IsParabolicNonlocalUpperSub.le_of_isParabolicNonlocalLowerSuper`: the comparison principle.
* `IsParabolicNonlocalViscSol.eqOn`: uniqueness for the Cauchy–Dirichlet problem.

## Proof

The variables are doubled in time and space. At the maximum points `(tₙ, xₙ)`, `(τₙ, yₙ)` the two
equations are subtracted. The differences `u(tₙ, xₙ + z) − v(τₙ, yₙ + z)` away from the origin
have an upper limit which is at most the value at the limit point, for every `z`, because `u` and
`−v` are upper semicontinuous on `[0, T] × ℝᵈ`; dominated convergence concludes. No continuity of
translations in `L¹` is used, which would not be uniform in time.

## References

* H. Chang-Lara, G. Dávila, *Regularity for solutions of non local parabolic equations*, Calc. Var.
  Partial Differential Equations 49 (2014).
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {I : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f g u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The slices of an upper semicontinuous function are measurable. -/
theorem measurable_slice_of_upperSemicontinuousOn
    (hu : UpperSemicontinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measurable (u t) := by
  refine UpperSemicontinuous.measurable fun x c hc ↦ ?_
  have h1 : Tendsto (fun y : E ↦ (t, y)) (𝓝 x) (𝓝[Icc 0 T ×ˢ univ] (t, x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(by fun_prop : Continuous fun y : E ↦ (t, y)).tendsto x,
      .of_forall fun y ↦ ⟨ht, mem_univ _⟩⟩
  exact h1.eventually (hu (t, x) ⟨ht, mem_univ _⟩ c hc)

/-- The slices of a lower semicontinuous function are measurable. -/
theorem measurable_slice_of_lowerSemicontinuousOn
    (hv : LowerSemicontinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measurable (v t) := by
  have h1 : UpperSemicontinuousOn (Function.uncurry fun t x ↦ -v t x) (Icc 0 T ×ˢ univ) :=
    fun p hp c hc ↦ (hv p hp (-c) (neg_lt_of_neg_lt hc)).mono fun q hq ↦ neg_lt_of_neg_lt hq
  exact measurable_neg_iff.1 (measurable_slice_of_upperSemicontinuousOn h1 ht)

/-- The derivative of the time penalty. -/
theorem deriv_penalty (a c e t τ : ℝ) :
    deriv (fun r ↦ c + a * ((r - τ) ^ 2 - (t - τ) ^ 2) + e * (r - t)) t = 2 * a * (t - τ) + e := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (r - τ) ^ 2) (2 * (t - τ)) t := by
    have := ((hasDerivAt_id' t).sub_const τ).fun_pow 2
    simpa using this
  have h2 : HasDerivAt (fun r ↦ c + a * ((r - τ) ^ 2 - (t - τ) ^ 2) + e * (r - t))
      (a * (2 * (t - τ)) + e * 1) t :=
    (((h1.sub_const ((t - τ) ^ 2)).const_mul a).const_add c).fun_add
      (((hasDerivAt_id' t).sub_const t).const_mul e)
  rw [h2.deriv]
  ring

open Classical in
/-- **The equations at a maximum point** of
`u(t, x) − v(τ, y) − β t − a (|x − y|² + (t − τ)²)`. -/
theorem IsParabolicNonlocalUpperSub.le_integral_of_isMax (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I)
    (hT : IsTranslationInvariant I) (hu : IsParabolicNonlocalUpperSub I f T Ω u)
    (hv : IsParabolicNonlocalLowerSuper I g T Ω v) {t τ β a R : ℝ} {x y : E} (ht : t ∈ Ioc 0 T)
    (hτ : τ ∈ Ioc 0 T) (ha : 0 ≤ a) (hR : 0 < R) (hxR : ball x R ⊆ Ω) (hyR : ball y R ⊆ Ω)
    (hmax : ∀ t' ∈ Icc 0 T, ∀ p ∈ Ω, ∀ τ' ∈ Icc 0 T, ∀ q ∈ Ω,
      u t' p - β * t' - v τ' q - a * (‖p - q‖ ^ 2 + (t' - τ') ^ 2) ≤
        u t x - β * t - v τ y - a * (‖x - y‖ ^ 2 + (t - τ) ^ 2)) :
    β - f t x + g τ y ≤ (2 - σ) * Lam * (2 * ∫ z in (ball (0 : E) R)ᶜ,
      max (u t (x + z) - v τ (y + z) - (u t x - v τ y)) 0 * nlKernel d σ z) := by
  obtain ⟨⟨M₁, hM₁⟩, huc, hue⟩ := hu
  obtain ⟨⟨M₂, hM₂⟩, hvc, hve⟩ := hv
  have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
  have hτ' : τ ∈ Icc 0 T := Ioc_subset_Icc_self hτ
  have hxΩ := hxR (mem_ball_self hR)
  have hyΩ := hyR (mem_ball_self hR)
  have hvm := measurable_slice_of_lowerSemicontinuousOn hvc hτ'
  have key := hI.le_of_doubling hd hσ0 hσ hl hlL hT
    (measurable_slice_of_upperSemicontinuousOn huc ht') hvm (M := max M₁ M₂)
    (fun z ↦ (hM₁ t ht' z).trans (le_max_left _ _)) (fun z ↦ (hM₂ τ hτ' z).trans (le_max_right _ _))
    ha hR hxR hyR (x := x) (y := y) (A := 2 * a * (t - τ) + β - f t x)
    (B := 2 * a * (t - τ) - g τ y) (fun p hp q hq ↦ by linarith [hmax t ht' p hp τ hτ' q hq])
    (fun r hr hrR ↦ ?_) fun r hr hrR ↦ ?_
  · linarith
  · set φ : ℝ × E → ℝ := fun p ↦ u t x + a * (‖p.2 - y‖ ^ 2 - ‖x - y‖ ^ 2) +
      a * ((p.1 - τ) ^ 2 - (t - τ) ^ 2) + β * (p.1 - t) with hφ
    have hφ2 : ContDiff ℝ 2 φ := by
      have h1 : ContDiff ℝ 2 fun p : ℝ × E ↦ ‖p.2 - y‖ ^ 2 :=
        (contDiff_norm_sub_sq y).comp contDiff_snd
      fun_prop
    have e1 : (fun p : E ↦ φ (t, p)) = fun p ↦ u t x + a * (‖p - y‖ ^ 2 - ‖x - y‖ ^ 2) := by
      funext p
      simp only [hφ]
      ring
    have h1 := hue t ht x hxΩ (ball x r) isOpen_ball (mem_ball_self hr)
      ((ball_subset_ball hrR.le).trans hxR) 1 one_pos φ hφ2.contDiffOn
      ((hφ2.continuous.comp (by fun_prop : Continuous fun p : E ↦ (t, p))).exists_abs_le_ball x r)
      (by simp [hφ]) fun t' ht₁ _ _ p hp ↦ by
        have := hmax t' ht₁ p (hxR (ball_subset_ball hrR.le hp)) τ hτ' y hyΩ
        simp only [hφ]
        linarith
    rw [e1] at h1
    have h2 : deriv (fun r ↦ φ (r, x)) t = 2 * a * (t - τ) + β := by
      rw [← deriv_penalty a (u t x) β t τ]
      congr 1
      funext r
      simp only [hφ, sub_self, mul_zero, add_zero]
    rw [h2] at h1
    linarith
  · set φ : ℝ × E → ℝ := fun p ↦ v τ y - a * (‖x - p.2‖ ^ 2 - ‖x - y‖ ^ 2) -
      a * ((p.1 - t) ^ 2 - (τ - t) ^ 2) with hφ
    have hφ2 : ContDiff ℝ 2 φ := by
      have h1 : ContDiff ℝ 2 fun p : ℝ × E ↦ ‖x - p.2‖ ^ 2 := by
        simpa only [norm_sub_rev, Function.comp_def] using
          (contDiff_norm_sub_sq x).comp contDiff_snd
      fun_prop
    have e1 : (fun p : E ↦ φ (τ, p)) = fun p ↦ v τ y - a * (‖x - p‖ ^ 2 - ‖x - y‖ ^ 2) := by
      funext p
      simp only [hφ]
      ring
    have h1 := hve τ hτ y hyΩ (ball y r) isOpen_ball (mem_ball_self hr)
      ((ball_subset_ball hrR.le).trans hyR) 1 one_pos φ hφ2.contDiffOn
      ((hφ2.continuous.comp (by fun_prop : Continuous fun p : E ↦ (τ, p))).exists_abs_le_ball y r)
      (by simp [hφ]) fun τ' hτ₁ _ _ q hq ↦ by
        have h3 := hmax t ht' x hxΩ τ' hτ₁ q (hyR (ball_subset_ball hrR.le hq))
        have h4 : (τ' - t) ^ 2 = (t - τ') ^ 2 := by ring
        have h5 : (τ - t) ^ 2 = (t - τ) ^ 2 := by ring
        simp only [hφ, h4, h5]
        linarith
    rw [e1] at h1
    have h2 : deriv (fun r ↦ φ (r, y)) τ = 2 * a * (t - τ) := by
      have h3 := deriv_penalty (-a) (v τ y) 0 τ t
      rw [show 2 * a * (t - τ) = 2 * -a * (τ - t) + 0 by ring, ← h3]
      congr 1
      funext r
      simp only [hφ]
      ring
    rw [h2] at h1
    linarith

/-- **Comparison with different right-hand sides**: if `∂ₜu − I u ≤ f`, `∂ₜv − I v ≥ g` in
`(0, T] × Ω` with `f ≤ g + C₀`, and `u ≤ v` at the time `0` and outside `Ω`, then
`u ≤ v + C₀ t`. -/
theorem IsParabolicNonlocalUpperSub.le_add_mul (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I)
    (hT : IsTranslationInvariant I) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ Ω))
    (hg : ContinuousOn (Function.uncurry g) (Ioc 0 T ×ˢ Ω)) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hfg : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, f t x ≤ g t x + C₀)
    (hu : IsParabolicNonlocalUpperSub I f T Ω u) (hv : IsParabolicNonlocalLowerSuper I g T Ω v)
    (h0 : ∀ x, u 0 x ≤ v 0 x) (hout : ∀ t ∈ Icc 0 T, ∀ x ∉ Ω, u t x ≤ v t x) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ v t x + C₀ * t := by
  by_contra! hcon
  obtain ⟨t₁, ht₁, x₁, hx₁⟩ := hcon
  have hT0 : 0 ≤ T := ht₁.1.trans ht₁.2
  obtain ⟨η, hη, hη1⟩ : ∃ η : ℝ, 0 < η ∧ v t₁ x₁ + (C₀ + η) * t₁ < u t₁ x₁ := by
    refine ⟨(u t₁ x₁ - v t₁ x₁ - C₀ * t₁) / (2 * (t₁ + 1)), ?_, ?_⟩
    · have := ht₁.1
      exact div_pos (by linarith) (by positivity)
    · have h1 : 0 < u t₁ x₁ - v t₁ x₁ - C₀ * t₁ := by linarith
      have h2 : (u t₁ x₁ - v t₁ x₁ - C₀ * t₁) / (2 * (t₁ + 1)) * t₁ ≤
          (u t₁ x₁ - v t₁ x₁ - C₀ * t₁) / 2 := by
        have := ht₁.1
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      linarith
  set β := C₀ + η with hβ
  have hβ0 : 0 < β := by positivity
  have hx₁Ω : x₁ ∈ Ω := by
    by_contra h
    linarith [hout t₁ ht₁ x₁ h, mul_nonneg hβ0.le ht₁.1]
  set K : Set (ℝ × E) := Icc 0 T ×ˢ closure Ω with hK
  have hKc : IsCompact K := isCompact_Icc.prod hΩb.isCompact_closure
  have hKs : K ⊆ Icc 0 T ×ˢ univ := prod_mono_right (subset_univ _)
  have huc := hu.2.1
  have hvc := hv.2.1
  have huβ : UpperSemicontinuousOn (fun p : ℝ × E ↦ u p.1 p.2 - β * p.1) (Icc 0 T ×ˢ univ) := by
    simpa only [sub_eq_add_neg, Function.uncurry_def] using huc.add
      (by fun_prop : Continuous fun p : ℝ × E ↦ -(β * p.1)).continuousOn.upperSemicontinuousOn
  obtain ⟨a, p, q, p₀, ha, hpK, hqK, hp₀K, hpl, hql, hmax, hge, hmax₀⟩ :=
    exists_doubling_limit hKc ⟨(t₁, x₁), ht₁, subset_closure hx₁Ω⟩ (huβ.mono hKs)
      (hvc.mono hKs) (P := fun r ↦ ‖r.1.2 - r.2.2‖ ^ 2 + (r.1.1 - r.2.1) ^ 2) (by fun_prop)
      (fun r ↦ by positivity) (fun r ↦ by simp) fun r r' h ↦ by
        have h1 : ‖r.2 - r'.2‖ ^ 2 = 0 := by
          dsimp only at h
          linarith [sq_nonneg ‖r.2 - r'.2‖, sq_nonneg (r.1 - r'.1)]
        have h2 : (r.1 - r'.1) ^ 2 = 0 := by
          dsimp only at h
          linarith [sq_nonneg ‖r.2 - r'.2‖, sq_nonneg (r.1 - r'.1)]
        exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
          (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)))
  obtain ⟨t₀, x₀⟩ := p₀
  set m := u t₀ x₀ - β * t₀ - v t₀ x₀ with hm
  have hm0 : 0 < m := by
    have := hmax₀ (t₁, x₁) ⟨ht₁, subset_closure hx₁Ω⟩
    simp only [Function.uncurry] at this
    linarith
  have ht₀ : t₀ ∈ Icc 0 T := hp₀K.1
  have ht₀pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀.1 fun h ↦ ?_
    rw [hm, ← h] at hm0
    linarith [h0 x₀]
  have hx₀Ω : x₀ ∈ Ω := by
    by_contra h
    linarith [hout t₀ ht₀ x₀ h, mul_nonneg hβ0.le ht₀.1]
  have hglob : ∀ z, u t₀ z - β * t₀ - v t₀ z ≤ m := fun z ↦ by
    by_cases hz : z ∈ Ω
    · exact hmax₀ (t₀, z) ⟨ht₀, subset_closure hz⟩
    · linarith [hout t₀ ht₀ z hz, mul_nonneg hβ0.le ht₀.1]
  obtain ⟨R, hR, hRΩ⟩ : ∃ R > 0, ball x₀ (2 * R) ⊆ Ω := by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀Ω
    exact ⟨ε / 2, half_pos hε, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  have hp1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 t₀) := (continuous_fst.tendsto _).comp hpl
  have hp2 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 x₀) := (continuous_snd.tendsto _).comp hpl
  have hq1 : Tendsto (fun n ↦ (q n).1) atTop (𝓝 t₀) := (continuous_fst.tendsto _).comp hql
  have hq2 : Tendsto (fun n ↦ (q n).2) atTop (𝓝 x₀) := (continuous_snd.tendsto _).comp hql
  set J : ℕ → E → ℝ := fun n z ↦ max (u (p n).1 ((p n).2 + z) - v (q n).1 ((q n).2 + z) -
    (u (p n).1 (p n).2 - v (q n).1 (q n).2)) 0 with hJ
  have hsubball {c : E} (hc : c ∈ ball x₀ R) : ball c R ⊆ Ω := fun z hz ↦ hRΩ (by
    rw [mem_ball] at hc hz ⊢
    linarith [dist_triangle z c x₀])
  have hseq : ∀ᶠ n in atTop, β - f (p n).1 (p n).2 + g (q n).1 (q n).2 ≤
      (2 - σ) * Lam * (2 * ∫ z in (ball (0 : E) R)ᶜ, J n z * nlKernel d σ z) := by
    filter_upwards [hp2.eventually (ball_mem_nhds x₀ hR), hq2.eventually (ball_mem_nhds x₀ hR),
      hp1.eventually (Ioi_mem_nhds ht₀pos), hq1.eventually (Ioi_mem_nhds ht₀pos)]
      with n h1 h2 h3 h4
    exact hu.le_integral_of_isMax hd hσ0 hσ hl hlL hI hT hv ⟨h3, (hpK n).1.2⟩ ⟨h4, (hqK n).1.2⟩
      (ha n) hR (hsubball h1) (hsubball h2) fun t' ht' p' hp' τ' hτ' q' hq' ↦
        hmax n (t', p') ⟨ht', subset_closure hp'⟩ (τ', q') ⟨hτ', subset_closure hq'⟩
  -- the integrals tend to zero
  obtain ⟨M₁, hM₁⟩ := hu.1
  obtain ⟨M₂, hM₂⟩ := hv.1
  have hJ0 : ∀ n z, 0 ≤ J n z := fun n z ↦ le_max_right _ _
  have hJM : ∀ n z, J n z ≤ 2 * M₁ + 2 * M₂ := fun n z ↦ by
    have h1 := abs_le.1 (hM₁ _ (hpK n).1 ((p n).2 + z))
    have h2 := abs_le.1 (hM₂ _ (hqK n).1 ((q n).2 + z))
    have h3 := abs_le.1 (hM₁ _ (hpK n).1 (p n).2)
    have h4 := abs_le.1 (hM₂ _ (hqK n).1 (q n).2)
    exact max_le (by linarith) (by linarith)
  have hJm : ∀ n, Measurable (J n) := fun n ↦ by
    have hvm := measurable_slice_of_lowerSemicontinuousOn hvc (hqK n).1
    exact ((((measurable_slice_of_upperSemicontinuousOn huc (hpK n).1).comp
      (measurable_const_add _)).sub (hvm.comp (measurable_const_add _))).sub_const _).max
        measurable_const
  have hJlim : ∀ z, Tendsto (fun n ↦ J n z) atTop (𝓝 0) := by
    intro z
    rw [Metric.tendsto_nhds]
    intro ε hε
    have w1 : Tendsto (fun n ↦ ((p n).1, (p n).2 + z)) atTop
        (𝓝[Icc 0 T ×ˢ univ] (t₀, x₀ + z)) := tendsto_nhdsWithin_iff.2
      ⟨hp1.prodMk_nhds (hp2.add_const z), .of_forall fun n ↦ ⟨(hpK n).1, mem_univ _⟩⟩
    have w2 : Tendsto (fun n ↦ ((q n).1, (q n).2 + z)) atTop
        (𝓝[Icc 0 T ×ˢ univ] (t₀, x₀ + z)) := tendsto_nhdsWithin_iff.2
      ⟨hq1.prodMk_nhds (hq2.add_const z), .of_forall fun n ↦ ⟨(hqK n).1, mem_univ _⟩⟩
    have hz : (t₀, x₀ + z) ∈ Icc 0 T ×ˢ (univ : Set E) := ⟨ht₀, mem_univ _⟩
    have hβt : Tendsto (fun n ↦ β * (p n).1) atTop (𝓝 (β * t₀)) := hp1.const_mul β
    filter_upwards [w1.eventually (huβ _ hz (u t₀ (x₀ + z) - β * t₀ + ε / 4)
        (by simp only; linarith)),
      w2.eventually (hvc _ hz (v t₀ (x₀ + z) - ε / 4)
        (by simp only [Function.uncurry]; linarith))] with n h1 h2
    have h3 := hge n (t₀, x₀) hp₀K
    simp only [Function.uncurry] at h2 h3
    have h4 := hglob (x₀ + z)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hJ0 n z)]
    exact max_lt (by linarith) hε
  have hint : Tendsto (fun n ↦ ∫ z in (ball (0 : E) R)ᶜ, J n z * nlKernel d σ z) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := volume.restrict (ball (0 : E) R)ᶜ)
      (F := fun n z ↦ J n z * nlKernel d σ z) (f := fun _ ↦ 0)
      (fun z ↦ (2 * M₁ + 2 * M₂) * nlKernel d σ z)
      (fun n ↦ (hJm n).aestronglyMeasurable.mul
        (integrableOn_compl_ball_kernel hd hσ0 hR).aestronglyMeasurable)
      ((integrableOn_compl_ball_kernel hd hσ0 hR).const_mul _)
      (fun n ↦ .of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hJ0 n z) (nlKernel_nonneg σ z))]
        exact mul_le_mul_of_nonneg_right (hJM n z) (nlKernel_nonneg σ z))
      (.of_forall fun z ↦ by simpa using (hJlim z).mul_const (nlKernel d σ z))
    simpa using h1
  have hz₀ : (t₀, x₀) ∈ Ioc 0 T ×ˢ Ω := ⟨⟨ht₀pos, ht₀.2⟩, hx₀Ω⟩
  have hin {r : ℕ → ℝ × E} (hrK : ∀ n, r n ∈ K) (hr : Tendsto r atTop (𝓝 (t₀, x₀))) :
      Tendsto r atTop (𝓝[Ioc 0 T ×ˢ Ω] (t₀, x₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hr, ?_⟩
    filter_upwards [((continuous_fst.tendsto _).comp hr).eventually (Ioi_mem_nhds ht₀pos),
      ((continuous_snd.tendsto _).comp hr).eventually (hΩ.mem_nhds hx₀Ω)] with n h1 h2
    exact ⟨⟨h1, (hrK n).1.2⟩, h2⟩
  have hfl := (hf _ hz₀).tendsto.comp (hin hpK hpl)
  have hgl := (hg _ hz₀).tendsto.comp (hin hqK hql)
  have hr := (hint.const_mul 2).const_mul ((2 - σ) * Lam)
  simp only [mul_zero] at hr
  have hfin := le_of_tendsto_of_tendsto ((hfl.const_sub β).add hgl) hr hseq
  simp only [Function.uncurry] at hfin
  linarith [hfg t₀ hz₀.1 x₀ hx₀Ω]

/-- **The comparison principle** for `∂ₜu − I u = f` in `(0, T] × Ω`: a subsolution and a
supersolution with `u ≤ v` at the time `0` and outside `Ω` satisfy `u ≤ v`. -/
theorem IsParabolicNonlocalUpperSub.le_of_isParabolicNonlocalLowerSuper (hd : 0 < d) (hσ0 : 0 < σ)
    (hσ : σ < 2) (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I)
    (hT : IsTranslationInvariant I) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ Ω))
    (hu : IsParabolicNonlocalUpperSub I f T Ω u) (hv : IsParabolicNonlocalLowerSuper I f T Ω v)
    (h0 : ∀ x, u 0 x ≤ v 0 x) (hout : ∀ t ∈ Icc 0 T, ∀ x ∉ Ω, u t x ≤ v t x) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ v t x := fun t ht x ↦ by
  simpa using hu.le_add_mul hd hσ0 hσ hl hlL hI hT hΩ hΩb hf hf le_rfl
    (fun _ _ _ _ ↦ (add_zero _).ge) hv h0 hout t ht x

/-- **Uniqueness for the Cauchy–Dirichlet problem** in the viscosity sense. -/
theorem IsParabolicNonlocalViscSol.eqOn (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I) (hT : IsTranslationInvariant I)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ Ω))
    (hu : IsParabolicNonlocalViscSol I f T Ω u) (hv : IsParabolicNonlocalViscSol I f T Ω v)
    (h0 : u 0 = v 0) (hout : ∀ t ∈ Icc 0 T, EqOn (u t) (v t) Ωᶜ) : EqOn u v (Icc 0 T) :=
  fun t ht ↦ funext fun x ↦ le_antisymm
    (hu.1.le_of_isParabolicNonlocalLowerSuper hd hσ0 hσ hl hlL hI hT hΩ hΩb hf hv.2
      (fun x ↦ (congrFun h0 x).le) (fun t ht _ hx ↦ (hout t ht hx).le) t ht x)
    (hv.1.le_of_isParabolicNonlocalLowerSuper hd hσ0 hσ hl hlL hI hT hΩ hΩb hf hu.2
      (fun x ↦ (congrFun h0 x).ge) (fun t ht _ hx ↦ (hout t ht hx).ge) t ht x)

end EllipticRegularity
