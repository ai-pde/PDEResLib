import PDEResLib.ConvexIntegration.Torus.Slices

/-!
# The primitive along one coordinate

`prim j h x = ∫₀^{xⱼ} h (update x j τ) dτ` integrates `h` along the `j`-th coordinate from `0` to
`xⱼ`. Properties (for `h : ℝ^ι → ℝ`):

* `pd_prim_self`: `∂ⱼ (prim j h) = h` (fundamental theorem of calculus along the line);
* `pd_prim_of_ne`: `∂ᵢ (prim j h) = prim j (∂ᵢ h)` for `i ≠ j` (differentiation under the integral);
* `contDiff_prim`: `prim j h ∈ C^k` when `h ∈ C^k`, through the substituted form
  `prim j h x = ∫₀¹ xⱼ h (x + xⱼ (s − 1) eⱼ) ds` (`prim_eq_integral_Icc`);
* `eLpNorm_prim_le`: `‖prim j h‖_{L^p(𝕋^ι)} ≤ ‖h‖_{L^p(𝕋^ι)}` for periodic `h` (on the cube,
  `|prim j h| ≤ avg j |h|`);
* `IsPeriodic.prim`: `prim j h` is periodic whenever `h` is periodic with `avg j h = 0`.

This is the one-dimensional antidivergence; iterated over the coordinates it gives the
antidivergence operator of `ConvexIntegration/Operators/Antidivergence.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Torus

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `Function.update x j c` equals `x + (c - x j) • unitVec j`. -/
lemma update_eq_add_smul (x : ι → ℝ) (j : ι) (c : ℝ) :
    Function.update x j c = x + (c - x j) • unitVec j := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

omit [Fintype ι] in
/-- `Function.update (x + a • unitVec j) j τ` equals `Function.update x j τ`. -/
lemma update_add_smul_unitVec (x : ι → ℝ) (j : ι) (a τ : ℝ) :
    Function.update (x + a • unitVec j) j τ = Function.update x j τ := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

omit [Fintype ι] in
/-- The line `τ ↦ h (update x j τ)` is `1`-periodic for periodic `h`. -/
lemma periodic_update_line {E : Type*} {h : (ι → ℝ) → E} (hh : IsPeriodic h) (x : ι → ℝ)
    (j : ι) : Function.Periodic (fun τ : ℝ ↦ h (Function.update x j τ)) 1 := fun τ ↦ by
  simp only [update_eq_add_smul]
  have := periodic_line hh x j (τ - x j)
  simp only at this
  rw [show τ + 1 - x j = τ - x j + 1 by ring]
  exact this

omit [Fintype ι] in
/-- `∫₀¹ h (update x j τ) dτ = ∫₀¹ h (x + t eⱼ) dt` for periodic `h`. -/
lemma intervalIntegral_update_eq_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : (ι → ℝ) → E} (hh : IsPeriodic h) (x : ι → ℝ) (j : ι) :
    ∫ τ in (0 : ℝ)..1, h (Function.update x j τ) = ∫ t in (0 : ℝ)..1, h (x + t • unitVec j) := by
  simp_rw [update_eq_add_smul]
  rw [intervalIntegral.integral_comp_sub_right (fun τ ↦ h (x + τ • unitVec j)) (x j)]
  have := (periodic_line hh x j).intervalIntegral_add_eq (0 - x j) 0
  simp only [zero_add] at this
  rw [← this]
  congr 1; ring

omit [Fintype ι] in
/-- `∫₀¹ h (update x j τ) dτ = avg j h x` for periodic `h`. -/
lemma intervalIntegral_update_eq_avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : (ι → ℝ) → E} (hh : IsPeriodic h) (x : ι → ℝ) (j : ι) :
    ∫ τ in (0 : ℝ)..1, h (Function.update x j τ) = avg j h x := by
  rw [intervalIntegral_update_eq_line hh, avg, setIntegral_Icc_eq_intervalIntegral]

/-- The primitive along the `j`-th coordinate: `prim j h x = ∫₀^{xⱼ} h (update x j τ) dτ`. -/
noncomputable def prim (j : ι) (h : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(x j), h (Function.update x j τ)

section prim

variable {j : ι} {h : (ι → ℝ) → ℝ}

omit [Fintype ι] in
/-- If `h` is continuous, then `fun τ : ℝ ↦ h (Function.update x j τ)` is continuous. -/
lemma continuous_update_line (hc : Continuous h) (x : ι → ℝ) (j : ι) :
    Continuous fun τ : ℝ ↦ h (Function.update x j τ) :=
  hc.comp (continuous_const.update j continuous_id)

omit [Fintype ι] in
/-- The substituted form `prim j h x = ∫₀¹ xⱼ h (x + xⱼ (s − 1) eⱼ) ds`. -/
theorem prim_eq_integral_Icc (x : ι → ℝ) :
    prim j h x = ∫ s in Icc (0 : ℝ) 1, (x j) • h (x + (x j * (s - 1)) • unitVec j) := by
  have key : ∀ s : ℝ, h (x + (x j * (s - 1)) • unitVec j) = h (Function.update x j (x j * s)) := by
    intro s; rw [update_eq_add_smul, show x j * s - x j = x j * (s - 1) by ring]
  simp_rw [key]
  rw [setIntegral_Icc_eq_intervalIntegral, intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_left (fun τ ↦ h (Function.update x j τ)) (x j)]
  simp [prim]

/-- The integrand of the substituted form, jointly smooth in `(x, s)`. -/
lemma contDiff_prim_integrand {k : WithTop ℕ∞} (hc : ContDiff ℝ k h) (j : ι) :
    ContDiff ℝ k fun q : (ι → ℝ) × ℝ ↦ (q.1 j) • h (q.1 + (q.1 j * (q.2 - 1)) • unitVec j) :=
  ((contDiff_apply ℝ (fun _ ↦ ℝ) j).comp contDiff_fst).smul
    (hc.comp (contDiff_fst.add
      ((((contDiff_apply ℝ (fun _ ↦ ℝ) j).comp contDiff_fst).mul
      (contDiff_snd.sub contDiff_const)).smul
        contDiff_const)))

/-- If `h` is of differentiability order `k`, then `prim j h` is of differentiability order `k`.
-/
theorem contDiff_prim {k : ℕ} (hc : ContDiff ℝ k h) (j : ι) : ContDiff ℝ k (prim j h) := by
  have : prim j h = fun x ↦ ∫ s in Icc (0 : ℝ) 1,
      (fun q : (ι → ℝ) × ℝ ↦ (q.1 j) • h (q.1 + (q.1 j * (q.2 - 1)) • unitVec j)) (x, s) :=
    funext fun x ↦ prim_eq_integral_Icc x
  rw [this]
  exact ParametricIntegral.contDiff_integral_Icc (contDiff_prim_integrand hc j)

/-- If `h` is smooth, then `prim j h` is smooth. -/
theorem contDiff_prim_smooth (hc : ContDiff ℝ ∞ h) (j : ι) : ContDiff ℝ ∞ (prim j h) :=
  contDiff_infty.2 fun k ↦ contDiff_prim (hc.of_le (by exact_mod_cast le_top)) j

omit [Fintype ι] in
/-- If `h` is continuous, then `prim j h` is continuous. -/
theorem continuous_prim [Finite ι] (hc : Continuous h) (j : ι) : Continuous (prim j h) := by
  have := Fintype.ofFinite ι
  have : prim j h = fun x ↦ ∫ s in Icc (0 : ℝ) 1,
      (fun q : (ι → ℝ) × ℝ ↦ (q.1 j) • h (q.1 + (q.1 j * (q.2 - 1)) • unitVec j)) (x, s) :=
    funext fun x ↦ prim_eq_integral_Icc x
  rw [this]
  exact ParametricIntegral.continuous_integral_Icc
    (((continuous_apply j).comp continuous_fst).smul
      (hc.comp (continuous_fst.add
        ((((continuous_apply j).comp continuous_fst).mul (continuous_snd.sub continuous_const)).smul
          continuous_const))))

omit [Fintype ι] in
/-- Along the line `a ↦ x + a eⱼ`, the primitive has derivative `h`. -/
theorem hasDerivAt_prim_line (hc : Continuous h) (x : ι → ℝ) (a : ℝ) :
    HasDerivAt (fun a : ℝ ↦ prim j h (x + a • unitVec j)) (h (x + a • unitVec j)) a := by
  have hval : ∀ a : ℝ, (x + a • unitVec j) j = x j + a := by
    intro a; simp
  have hfun : (fun a : ℝ ↦ prim j h (x + a • unitVec j))
      = fun a ↦ ∫ τ in (0 : ℝ)..(x j + a), h (Function.update x j τ) := by
    funext a; simp only [prim, update_add_smul_unitVec, hval]
  rw [hfun]
  have hg := continuous_update_line hc x j
  have h1 := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (x j + a))
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have h2 : HasDerivAt (fun a : ℝ ↦ x j + a) 1 a := (hasDerivAt_id a).const_add (x j)
  have h3 := h1.comp a h2
  have h4 : Function.update x j (x j + a) = x + a • unitVec j := by
    rw [update_eq_add_smul]; congr 1; ring_nf
  simpa [Function.comp_def, h4] using h3

/-- `∂ⱼ (prim j h) = h`. -/
theorem pd_prim_self (hc : ContDiff ℝ 1 h) : pd j (prim j h) = h := by
  funext x
  have hd : Differentiable ℝ (prim j h) := (contDiff_prim (k := 1) hc j).differentiable one_ne_zero
  have hline : HasDerivAt (fun a : ℝ ↦ x + a • unitVec j) (unitVec j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVec j)).const_add x
  have h1 : HasDerivAt (fun a : ℝ ↦ prim j h (x + a • unitVec j))
      (fderiv ℝ (prim j h) x (unitVec j)) 0 := by
    have := (hd (x + (0 : ℝ) • unitVec j)).hasFDerivAt.comp_hasDerivAt 0 hline
    simpa [Function.comp_def] using this
  have h2 := hasDerivAt_prim_line (j := j) hc.continuous x 0
  have := h1.unique h2
  simpa [pd] using this

/-- `∂ᵢ (prim j h) = prim j (∂ᵢ h)` for `i ≠ j`. -/
theorem pd_prim_of_ne (hc : ContDiff ℝ 1 h) {i : ι} (hij : i ≠ j) :
    pd i (prim j h) = prim j (pd i h) := by
  funext x
  set Φ : (ι → ℝ) × ℝ → ℝ := fun q ↦ (q.1 j) • h (q.1 + (q.1 j * (q.2 - 1)) • unitVec j)
    with hΦdef
  have hΦ : ContDiff ℝ 1 Φ := contDiff_prim_integrand hc j
  have hprim : prim j h = fun x ↦ ∫ s in Icc (0 : ℝ) 1, Φ (x, s) :=
    funext fun x ↦ prim_eq_integral_Icc x
  have hd : HasFDerivAt (prim j h)
      (∫ s in Icc (0 : ℝ) 1, ParametricIntegral.partialX Φ (x, s)) x := by
    rw [hprim]; exact ParametricIntegral.hasFDerivAt_integral_Icc hΦ x
  have hint : Integrable (fun s ↦ ParametricIntegral.partialX Φ (x, s)) ParametricIntegral.μI :=
    ParametricIntegral.integrable_integrand
      (ParametricIntegral.contDiff_partialX (k := 0) (by simpa using hΦ)).continuous x
  rw [pd, hd.fderiv, ContinuousLinearMap.integral_apply hint, prim_eq_integral_Icc]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  beta_reduce
  rw [← ParametricIntegral.fderiv_eq_partialX (hΦ.differentiable one_ne_zero)]
  -- the inner map `ψ x = x + xⱼ (s − 1) eⱼ`
  set ψ : (ι → ℝ) → ι → ℝ := fun x ↦ x + (x j * (s - 1)) • unitVec j with hψdef
  have hψ : HasFDerivAt ψ (ContinuousLinearMap.id ℝ (ι → ℝ)
      + ((s - 1) • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)).smulRight (unitVec j)) x := by
    refine (hasFDerivAt_id x).add ?_
    have hproj : HasFDerivAt (fun f : ι → ℝ ↦ f j)
        (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply j x
    have : HasFDerivAt (fun x : ι → ℝ ↦ x j * (s - 1))
        ((s - 1) • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) x := by
      have := hproj.mul_const (s - 1)
      simpa [mul_comm] using this
    exact this.smul_const (unitVec j)
  have hcd : DifferentiableAt ℝ (fun x : ι → ℝ ↦ x j) x := (hasFDerivAt_apply j x).differentiableAt
  have hhd : DifferentiableAt ℝ h (ψ x) := hc.differentiable one_ne_zero (ψ x)
  have hfd : DifferentiableAt ℝ (fun x ↦ h (ψ x)) x := hhd.comp x hψ.differentiableAt
  change fderiv ℝ (fun x ↦ (x j) • h (ψ x)) x (Pi.single i 1) = (x j) • pd i h (ψ x)
  rw [fderiv_fun_smul hcd hfd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [(hasFDerivAt_apply j x).fderiv, show (fun x ↦ h (ψ x)) = h ∘ ψ from rfl,
    fderiv_comp x hhd hψ.differentiableAt, hψ.fderiv]
  simp [ContinuousLinearMap.comp_apply, hij, pd]

omit [Fintype ι] in
/-- On the cube, `|prim j h| ≤ avg j |h|` for periodic `h`. -/
theorem norm_prim_le_avg (hh : IsPeriodic h) (hc : Continuous h) {x : ι → ℝ} (hx : x ∈ cube ι) :
    ‖prim j h x‖ ≤ avg j (fun y ↦ ‖h y‖) x := by
  have hxj := mem_cube_iff.1 hx j
  have hg := continuous_update_line hc x j
  calc ‖prim j h x‖ ≤ ∫ τ in (0 : ℝ)..(x j), ‖h (Function.update x j τ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hxj.1
    _ ≤ ∫ τ in (0 : ℝ)..1, ‖h (Function.update x j τ)‖ :=
        intervalIntegral.integral_mono_interval le_rfl hxj.1 hxj.2.le
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (hg.norm.intervalIntegrable 0 1)
    _ = avg j (fun y ↦ ‖h y‖) x := intervalIntegral_update_eq_avg hh.norm x j

/-- `‖prim j h‖_{L^p(𝕋^ι)} ≤ ‖h‖_{L^p(𝕋^ι)}` for periodic continuous `h`, `1 ≤ p < ∞`. -/
theorem eLpNorm_prim_le (hh : IsPeriodic h) (hc : Continuous h) {p : ENNReal} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) : eLpNorm (prim j h) p (vol ι) ≤ eLpNorm h p (vol ι) := by
  calc eLpNorm (prim j h) p (vol ι) ≤ eLpNorm (avg j fun y ↦ ‖h y‖) p (vol ι) := by
        refine eLpNorm_mono_ae (continuous_prim hc j).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_cube] with x hx
        exact (norm_prim_le_avg hh hc hx).trans (le_abs_self _)
    _ ≤ eLpNorm (fun y ↦ ‖h y‖) p (vol ι) := eLpNorm_avg_le hh.norm hc.norm hp hp' j
    _ = eLpNorm h p (vol ι) := eLpNorm_norm h hc.aestronglyMeasurable

omit [Fintype ι] in
/-- `prim j h` is periodic when `h` is periodic with vanishing `j`-average. -/
theorem IsPeriodic.prim (hh : IsPeriodic h) (hc : Continuous h) (h0 : ∀ x, Torus.avg j h x = 0) :
    IsPeriodic (Torus.prim j h) := fun m x ↦ by
  have hupd : ∀ τ, h (Function.update (x + latticePt m) j τ) = h (Function.update x j τ) := by
    intro τ
    have : Function.update (x + latticePt m) j τ
        = Function.update x j τ + latticePt (Function.update m j 0) := by
      ext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [Function.update_of_ne hi, latticePt]
    rw [this, hh]
  have hval : (x + latticePt m) j = x j + m j := by simp [latticePt]
  simp only [Torus.prim, hupd, hval]
  have hg := continuous_update_line hc x j
  have hper := periodic_update_line hh x j
  have hzero : ∫ τ in (0 : ℝ)..1, h (Function.update x j τ) = 0 := by
    rw [intervalIntegral_update_eq_avg hh x j]; exact h0 x
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (x j))
    (hg.intervalIntegrable (x j) (x j + m j))]
  have := hper.intervalIntegral_add_zsmul_eq (m j) (x j) (fun t₁ t₂ ↦ hg.intervalIntegrable t₁ t₂)
  rw [hper.intervalIntegral_add_eq (x j) 0, zero_add, hzero, smul_zero] at this
  simp only [zsmul_eq_mul, mul_one] at this
  rw [this, add_zero]

end prim

end Torus
