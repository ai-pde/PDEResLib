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
  have h := (((((hasDerivAt_id' t).sub_const τ).fun_pow 2).sub_const ((t - τ) ^ 2)).const_mul
    a).const_add c |>.fun_add (((hasDerivAt_id' t).sub_const t).const_mul e)
  rw [h.deriv]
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
  have key := hI.le_of_doubling hd hσ0 hσ hl hlL hT
    (measurable_slice_of_upperSemicontinuousOn huc ht')
    (measurable_slice_of_lowerSemicontinuousOn hvc hτ') (M := max M₁ M₂)
    (fun z ↦ (hM₁ t ht' z).trans (le_max_left _ _)) (fun z ↦ (hM₂ τ hτ' z).trans (le_max_right _ _))
    ha hR hxR hyR (x := x) (y := y) (A := 2 * a * (t - τ) + β - f t x)
    (B := 2 * a * (t - τ) - g τ y) (fun p hp q hq ↦ by linarith [hmax t ht' p hp τ hτ' q hq])
    (fun r hr hrR ↦ ?_) fun r hr hrR ↦ ?_
  · linarith
  · have hsq : ContDiff ℝ 2 fun p : ℝ × E ↦ ‖p.2 - y‖ ^ 2 :=
      (contDiff_norm_sub_sq y).comp contDiff_snd
    have h1 := hue t ht x hxΩ (ball x r) isOpen_ball (mem_ball_self hr)
      ((ball_subset_ball hrR.le).trans hxR) 1 one_pos (fun p ↦ u t x + a * (‖p.2 - y‖ ^ 2 -
        ‖x - y‖ ^ 2) + a * ((p.1 - τ) ^ 2 - (t - τ) ^ 2) + β * (p.1 - t))
      (ContDiff.contDiffOn (by fun_prop)) (Continuous.exists_abs_le_ball (by fun_prop) x r)
      (by simp) fun t' ht₁ _ _ p hp ↦ by
        linarith [hmax t' ht₁ p (hxR (ball_subset_ball hrR.le hp)) τ hτ' y hyΩ]
    dsimp only at h1
    rw [deriv_penalty] at h1
    simp only [sub_self, mul_zero, add_zero] at h1
    linarith
  · have hsq : ContDiff ℝ 2 fun p : ℝ × E ↦ ‖x - p.2‖ ^ 2 := by
      simpa only [norm_sub_rev, Function.comp_def] using (contDiff_norm_sub_sq x).comp contDiff_snd
    have h1 := hve τ hτ y hyΩ (ball y r) isOpen_ball (mem_ball_self hr)
      ((ball_subset_ball hrR.le).trans hyR) 1 one_pos (fun p ↦ v τ y - a * (‖x - p.2‖ ^ 2 -
        ‖x - y‖ ^ 2) + -a * ((p.1 - t) ^ 2 - (τ - t) ^ 2) + 0 * (p.1 - τ))
      (ContDiff.contDiffOn (by fun_prop)) (Continuous.exists_abs_le_ball (by fun_prop) y r)
      (by simp) fun τ' hτ₁ _ _ q hq ↦ by
        linarith [hmax t ht' x hxΩ τ' hτ₁ q (hyR (ball_subset_ball hrR.le hq))]
    dsimp only at h1
    rw [deriv_penalty] at h1
    simp only [sub_self, mul_zero, add_zero] at h1
    linarith

/-- **The increments at the maximum points vanish in the limit**: let `pₙ → (t₀, x₀)` and
`qₙ → (t₀, x₀)` with `u(t₀, x₀) − β t₀ − v(t₀, x₀) ≤ u(pₙ) − β pₙ.1 − v(qₙ)`, where `x₀` is a
maximum point of `u(t₀) − v(t₀)`. Then the integrals of the positive parts of the increments of
`u(pₙ + ·) − v(qₙ + ·)` against the kernel outside a ball converge to zero. -/
private theorem tendsto_integral_increment_zero (hd : 0 < d) (hσ0 : 0 < σ) {R M₁ M₂ β t₀ : ℝ}
    (hR : 0 < R) (hM₁ : ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M₁) (hM₂ : ∀ t ∈ Icc 0 T, ∀ x, |v t x| ≤ M₂)
    (hu : UpperSemicontinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hv : LowerSemicontinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ)) {p q : ℕ → ℝ × E} {x₀ : E}
    (ht₀ : t₀ ∈ Icc 0 T) (hp : ∀ n, (p n).1 ∈ Icc 0 T) (hq : ∀ n, (q n).1 ∈ Icc 0 T)
    (hpl : Tendsto p atTop (𝓝 (t₀, x₀))) (hql : Tendsto q atTop (𝓝 (t₀, x₀)))
    (hmax : ∀ z, u t₀ z - v t₀ z ≤ u t₀ x₀ - v t₀ x₀) (hge : ∀ n, u t₀ x₀ - β * t₀ - v t₀ x₀ ≤
      u (p n).1 (p n).2 - β * (p n).1 - v (q n).1 (q n).2) :
    Tendsto (fun n ↦ ∫ z in (ball (0 : E) R)ᶜ, max (u (p n).1 ((p n).2 + z) -
      v (q n).1 ((q n).2 + z) - (u (p n).1 (p n).2 - v (q n).1 (q n).2)) 0 * nlKernel d σ z)
      atTop (𝓝 0) := by
  set J : ℕ → E → ℝ := fun n z ↦ max (u (p n).1 ((p n).2 + z) - v (q n).1 ((q n).2 + z) -
    (u (p n).1 (p n).2 - v (q n).1 (q n).2)) 0
  have hJ0 (n : ℕ) (z : E) : 0 ≤ J n z := le_max_right _ _
  have hJM (n : ℕ) (z : E) : J n z ≤ 2 * M₁ + 2 * M₂ := by
    have h1 := abs_le.1 (hM₁ _ (hp n) ((p n).2 + z))
    have h2 := abs_le.1 (hM₂ _ (hq n) ((q n).2 + z))
    have h3 := abs_le.1 (hM₁ _ (hp n) (p n).2)
    have h4 := abs_le.1 (hM₂ _ (hq n) (q n).2)
    exact max_le (by linarith) (by linarith)
  have hJm (n : ℕ) : Measurable (J n) := by
    have hum := measurable_slice_of_upperSemicontinuousOn hu (hp n)
    have hvm := measurable_slice_of_lowerSemicontinuousOn hv (hq n)
    fun_prop
  have hJlim (z : E) : Tendsto (fun n ↦ J n z) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun ε hε ↦ .of_forall fun n ↦ hε.trans_le (hJ0 n z), fun ε hε ↦ ?_⟩
    have hw {r : ℕ → ℝ × E} (hr : ∀ n, (r n).1 ∈ Icc 0 T) (hrl : Tendsto r atTop (𝓝 (t₀, x₀))) :
        Tendsto (fun n ↦ ((r n).1, (r n).2 + z)) atTop (𝓝[Icc 0 T ×ˢ univ] (t₀, x₀ + z)) :=
      tendsto_nhdsWithin_iff.2 ⟨hrl.fst_nhds.prodMk_nhds (hrl.snd_nhds.add_const z),
        .of_forall fun n ↦ ⟨hr n, mem_univ _⟩⟩
    have hz : (t₀, x₀ + z) ∈ Icc 0 T ×ˢ (univ : Set E) := ⟨ht₀, mem_univ _⟩
    have hε3 : 0 < ε / 3 := by positivity
    filter_upwards [(hw hp hpl).eventually (hu _ hz _ (lt_add_of_pos_right _ hε3)),
      (hw hq hql).eventually (hv _ hz _ (sub_lt_self _ hε3)),
      (hpl.fst_nhds.const_mul β).eventually_const_lt (sub_lt_self _ hε3)] with n h1 h2 h3
    simp only [Function.uncurry] at h1 h2 h3
    exact max_lt (by linarith [hge n, hmax (x₀ + z)]) hε
  have hi := integrableOn_compl_ball_kernel (d := d) hd hσ0 hR
  simpa using tendsto_integral_of_dominated_convergence (μ := volume.restrict (ball (0 : E) R)ᶜ)
    (F := fun n z ↦ J n z * nlKernel d σ z) (f := fun _ ↦ 0)
    (fun z ↦ (2 * M₁ + 2 * M₂) * nlKernel d σ z)
    (fun n ↦ (hJm n).aestronglyMeasurable.mul hi.aestronglyMeasurable) (hi.const_mul _)
    (fun n ↦ .of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hJ0 n z) (nlKernel_nonneg σ z))]
      exact mul_le_mul_of_nonneg_right (hJM n z) (nlKernel_nonneg σ z))
    (.of_forall fun z ↦ by simpa using (hJlim z).mul_const (nlKernel d σ z))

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
  obtain ⟨η, hη, hη1⟩ := exists_pos_mul_lt (by linarith : 0 < u t₁ x₁ - v t₁ x₁ - C₀ * t₁) t₁
  set β := C₀ + η with hβ
  have hβ0 : 0 < β := by positivity
  have hout' {t : ℝ} (ht : t ∈ Icc 0 T) {x : E} (hx : x ∉ Ω) : u t x - β * t - v t x ≤ 0 := by
    linarith [hout t ht x hx, mul_nonneg hβ0.le ht.1]
  have hx₁Ω : x₁ ∈ Ω := not_not.1 fun h ↦ by linarith [hout' ht₁ h]
  have hKs : Icc 0 T ×ˢ closure Ω ⊆ Icc 0 T ×ˢ (univ : Set E) := prod_mono_right (subset_univ _)
  have huβ : UpperSemicontinuousOn (fun p : ℝ × E ↦ u p.1 p.2 - β * p.1) (Icc 0 T ×ˢ univ) := by
    simpa only [sub_eq_add_neg, Function.uncurry_def] using hu.2.1.add
      (by fun_prop : Continuous fun p : ℝ × E ↦ -(β * p.1)).continuousOn.upperSemicontinuousOn
  obtain ⟨a, p, q, ⟨t₀, x₀⟩, ha, hpK, hqK, ⟨ht₀, -⟩, hpl, hql, hmax, hge, hmax₀⟩ :=
    exists_doubling_limit (K := Icc 0 T ×ˢ closure Ω) (isCompact_Icc.prod hΩb.isCompact_closure)
      ⟨(t₁, x₁), ht₁, subset_closure hx₁Ω⟩ (huβ.mono hKs)
      (hv.2.1.mono hKs) (P := fun r ↦ ‖r.1.2 - r.2.2‖ ^ 2 + (r.1.1 - r.2.1) ^ 2) (by fun_prop)
      (fun r ↦ by positivity) (fun r ↦ by simp) fun r r' h ↦ by
        obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
        exact Prod.ext (by simpa [sub_eq_zero] using h2) (by simpa [sub_eq_zero] using h1)
  simp only [Function.uncurry] at hmax hge hmax₀
  have hm0 : 0 < u t₀ x₀ - β * t₀ - v t₀ x₀ := by
    linarith [hmax₀ (t₁, x₁) ⟨ht₁, subset_closure hx₁Ω⟩]
  have hx₀Ω : x₀ ∈ Ω := not_not.1 fun h ↦ hm0.not_ge (hout' ht₀ h)
  have ht₀pos : 0 < t₀ := ht₀.1.lt_of_ne' fun h ↦ by
    obtain rfl : t₀ = 0 := h
    linarith [h0 x₀]
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀Ω
  have hev {r : ℕ → ℝ × E} (hrK : ∀ n, r n ∈ Icc 0 T ×ˢ closure Ω)
      (hr : Tendsto r atTop (𝓝 (t₀, x₀))) :
      ∀ᶠ n in atTop, r n ∈ Ioc 0 T ×ˢ Ω ∧ ball (r n).2 (R / 2) ⊆ Ω := by
    filter_upwards [hr.eventually (prod_mem_nhds (Ioi_mem_nhds ht₀pos)
      (ball_mem_nhds x₀ (half_pos hR)))] with n hn
    have hsub : ball (r n).2 (R / 2) ⊆ Ω :=
      (ball_subset_ball' (by linarith [mem_ball.1 hn.2])).trans hRΩ
    exact ⟨⟨⟨hn.1, (hrK n).1.2⟩, hsub (mem_ball_self (half_pos hR))⟩, hsub⟩
  have hseq := ((hev hpK hpl).and (hev hqK hql)).mono fun n ⟨h1, h2⟩ ↦
    hu.le_integral_of_isMax hd hσ0 hσ hl hlL hI hT hv h1.1.1 h2.1.1 (ha n) (half_pos hR) h1.2 h2.2
      fun t' ht' p' hp' τ' hτ' q' hq' ↦
        hmax n (t', p') ⟨ht', subset_closure hp'⟩ (τ', q') ⟨hτ', subset_closure hq'⟩
  obtain ⟨M₁, hM₁⟩ := hu.1
  obtain ⟨M₂, hM₂⟩ := hv.1
  have hglob (z : E) : u t₀ z - v t₀ z ≤ u t₀ x₀ - v t₀ x₀ := by
    by_cases hz : z ∈ Ω
    · linarith [hmax₀ (t₀, z) ⟨ht₀, subset_closure hz⟩]
    · linarith [hout' ht₀ hz]
  have hr := ((tendsto_integral_increment_zero hd hσ0 (half_pos hR) hM₁ hM₂ hu.2.1 hv.2.1 ht₀
    (fun n ↦ (hpK n).1) (fun n ↦ (hqK n).1) hpl hql hglob fun n ↦
      hge n (t₀, x₀) ⟨ht₀, subset_closure hx₀Ω⟩).const_mul 2).const_mul ((2 - σ) * Lam)
  have hz₀ : (t₀, x₀) ∈ Ioc 0 T ×ˢ Ω := ⟨⟨ht₀pos, ht₀.2⟩, hx₀Ω⟩
  have hfl := (hf _ hz₀).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hpl, (hev hpK hpl).mono fun _ h ↦ h.1⟩)
  have hgl := (hg _ hz₀).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hql, (hev hqK hql).mono fun _ h ↦ h.1⟩)
  have hfin := le_of_tendsto_of_tendsto ((hfl.const_sub β).add hgl) hr hseq
  simp only [Function.uncurry, mul_zero] at hfin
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
