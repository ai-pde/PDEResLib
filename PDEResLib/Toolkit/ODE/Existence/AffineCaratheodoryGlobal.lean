import PDEResLib.Toolkit.ODE.Existence.AffineField
import PDEResLib.Toolkit.ODE.Existence.CaratheodoryExistence
import PDEResLib.Toolkit.ODE.GronwallIntegral

/-!
# Global Carathéodory solutions of the affine system `y' = F(t) − A(t)·y`

The affine system with coefficients `A(t)` merely *measurable* in `t` (and uniformly bounded)
and integrable forcing `F` is out of reach of classical Picard–Lindelöf, which needs the field
continuous in `t`.  `CaratheodoryExistence` supplies the local Carathéodory existence theorem; this
file globalises it:

* `affine_ode_exists_global_ac` - the affine system with measurable-in-`t`, uniformly bounded
  `A` and integrable forcing has a **global** solution on `[0,T]`: continuous, satisfying the
  integral equation, differentiable a.e. with the ODE a.e.  The field is cut off at the a priori
  bound given by Grönwall's inequality, and one application of the local theorem solves the cut-off
  system on all of `[0,T]`.
* `affine_ac_local_step` - the local step, whose length is uniform in the start point.
* `absolutelyContinuousOnInterval_of_integral_eq` - the bridge from that integral equation to
  `AbsolutelyContinuousOnInterval`, componentwise.
* `ae_hasDerivAt_of_integral_eq` - a.e. differentiability from the integral equation
  (Lebesgue differentiation).
* `affineField_comp_aestronglyMeasurable`, `affineField_comp_intervalIntegrable` - measurability
  and interval integrability of the field along a continuous curve.

This is the solver behind the Galerkin systems of Evans §7.1.2
(`PDE.Methods.Galerkin.Parabolic.ParabolicExistenceCaratheodory`), but it is pure ODE theory.
-/

open MeasureTheory ENNReal Filter Topology NNReal

section AffineCaratheodory

variable {m : ℕ}

/-- Assemble a.e. strong measurability of a `Fin m → ℝ`-valued map from its components. -/
private lemma aestronglyMeasurable_pi_of_components {μ : Measure ℝ} {G : ℝ → Fin m → ℝ}
    (h : ∀ k, AEStronglyMeasurable (fun t ↦ G t k) μ) : AEStronglyMeasurable G μ :=
  (aemeasurable_pi_iff.2 (fun k ↦ (h k).aemeasurable)).aestronglyMeasurable

/-- The affine field is continuous in `y` for every fixed `t` (it is affine). -/
private lemma affineField_continuous_in_y (A : ℝ → Fin m → Fin m → ℝ) (F : ℝ → Fin m → ℝ)
    (t : ℝ) : Continuous (affineField A F t) := by
  refine continuous_pi (fun k ↦ ?_)
  change Continuous (fun y : Fin m → ℝ ↦ F t k - ∑ j, A t k j * y j)
  exact continuous_const.sub (continuous_finsetSum Finset.univ
    (f := fun j (y : Fin m → ℝ) ↦ A t k j * y j)
    (fun j _ ↦ continuous_const.mul (continuous_apply j)))

/-- Composition of the (measurable-in-`t`) affine field with a continuous curve is a.e. strongly
measurable. -/
lemma affineField_comp_aestronglyMeasurable {A : ℝ → Fin m → Fin m → ℝ} {F : ℝ → Fin m → ℝ}
    (hAmeas : ∀ k j, AEStronglyMeasurable (fun t ↦ A t k j) volume)
    (hFmeas : ∀ k, AEStronglyMeasurable (fun t ↦ F t k) volume)
    {γ : ℝ → Fin m → ℝ} (hγ : Continuous γ) :
    AEStronglyMeasurable (fun t ↦ affineField A F t (γ t)) volume := by
  refine aestronglyMeasurable_pi_of_components (fun k ↦ ?_)
  have hsum : AEStronglyMeasurable (fun t ↦ ∑ j, A t k j * γ t j) volume := by
    have h := Finset.aestronglyMeasurable_sum (μ := volume) Finset.univ
      (f := fun j : Fin m ↦ fun t ↦ A t k j * γ t j)
      (fun j _ ↦ (hAmeas k j).mul ((continuous_apply j).comp hγ).aestronglyMeasurable)
    have heq : (∑ j : Fin m, fun t ↦ A t k j * γ t j)
        = fun t ↦ ∑ j : Fin m, A t k j * γ t j := by
      funext t
      simp [Finset.sum_apply]
    rwa [heq] at h
  exact (hFmeas k).sub hsum

/-- Composition of the affine field with a continuous curve is interval integrable (dominated by
`‖F‖ + m·κ·sup‖γ‖` on the compact interval). -/
lemma affineField_comp_intervalIntegrable {A : ℝ → Fin m → Fin m → ℝ} {F : ℝ → Fin m → ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ) (hA : ∀ t k j, |A t k j| ≤ κ)
    (hAmeas : ∀ k j, AEStronglyMeasurable (fun t ↦ A t k j) volume)
    (hFmeas : ∀ k, AEStronglyMeasurable (fun t ↦ F t k) volume)
    (hFint : Integrable (fun t ↦ ‖F t‖) volume)
    {γ : ℝ → Fin m → ℝ} (hγ : Continuous γ) (c c' : ℝ) :
    IntervalIntegrable (fun s ↦ affineField A F s (γ s)) volume c c' := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_uIcc (a := c) (b := c')).image_of_continuousOn hγ.norm.continuousOn).bddAbove
  rw [intervalIntegrable_iff]
  have hbig : IntegrableOn (fun s ↦ affineField A F s (γ s)) (Set.uIcc c c') volume := by
    refine Integrable.mono'
      ((hFint.integrableOn).add
        (integrableOn_const (C := (m : ℝ) * κ * C) (hs := isCompact_uIcc.measure_lt_top.ne)))
      ((affineField_comp_aestronglyMeasurable hAmeas hFmeas hγ).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with s hs
    simp only [Pi.add_apply]
    refine (affineField_norm_le hκ hA s (γ s)).trans ?_
    have h1 : ‖γ s‖ ≤ C := hC ⟨s, hs, rfl⟩
    have h2 : (0 : ℝ) ≤ (m : ℝ) * κ := mul_nonneg (Nat.cast_nonneg m) hκ
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  exact hbig.mono_set Set.uIoc_subset_uIcc

/-- **Local Carathéodory step** for the affine system, via `CaratheodoryExistence.IsSetup`.  The
ball radius is slaved to the start value (`b = ‖x0‖+1`), which makes the admissible step length `δ`
*uniform in the start point*. -/
lemma affine_ac_local_step {A : ℝ → Fin m → Fin m → ℝ} {F : ℝ → Fin m → ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ) (hA : ∀ t k j, |A t k j| ≤ κ)
    (hAmeas : ∀ k j, AEStronglyMeasurable (fun t ↦ A t k j) volume)
    (hFmeas : ∀ k, AEStronglyMeasurable (fun t ↦ F t k) volume)
    (hFint : Integrable (fun t ↦ ‖F t‖) volume)
    {δ : ℝ} (hδ : 0 < δ) (hδκ : 2 * δ * ((m : ℝ) * κ) ≤ 1 / 2)
    (t0 : ℝ) (x0 : Fin m → ℝ)
    (hsmallF : ∫ s in Set.Icc (t0 - δ) (t0 + δ), ‖F s‖ ≤ 1 / 2) :
    ∃ x : ℝ → Fin m → ℝ, Continuous x ∧
      ∀ t ∈ Set.Icc (t0 - δ) (t0 + δ),
        x t = x0 + ∫ s in t0..t, affineField A F s (x s) := by
  have hmκ : (0 : ℝ) ≤ (m : ℝ) * κ := mul_nonneg (Nat.cast_nonneg m) hκ
  have hIccvol : volume (Set.Icc (t0 - δ) (t0 + δ)) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have S : CaratheodoryExistence.IsSetup t0 δ (‖x0‖ + 1) x0 (affineField A F)
      (fun s ↦ ‖F s‖ + (m : ℝ) * κ * (2 * ‖x0‖ + 1)) := by
    refine ⟨hδ, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun x _ ↦
        (affineField_comp_aestronglyMeasurable hAmeas hFmeas continuous_const).restrict
    · exact Eventually.of_forall (fun t ↦ (affineField_continuous_in_y A F t).continuousOn)
    · exact fun s ↦ add_nonneg (norm_nonneg _) (mul_nonneg hmκ (by positivity))
    · exact (hFint.integrableOn).add
        (integrableOn_const (C := (m : ℝ) * κ * (2 * ‖x0‖ + 1)) (hs := hIccvol))
    · refine Eventually.of_forall (fun t x hx ↦ ?_)
      have hxn : ‖x‖ ≤ 2 * ‖x0‖ + 1 := by
        have h1 : ‖x‖ - ‖x0‖ ≤ ‖x - x0‖ := norm_sub_norm_le x x0
        have h2 : dist x x0 ≤ ‖x0‖ + 1 := Metric.mem_closedBall.mp hx
        rw [dist_eq_norm] at h2
        linarith
      refine (affineField_norm_le hκ hA t x).trans ?_
      have h3 := mul_le_mul_of_nonneg_left hxn hmκ
      linarith
    · -- smallness: ∫ (‖F‖ + mκ(2‖x0‖+1)) ≤ ‖x0‖ + 1 over the symmetric interval
      have hIadd : ∫ s in Set.Icc (t0 - δ) (t0 + δ),
            (‖F s‖ + (m : ℝ) * κ * (2 * ‖x0‖ + 1))
          = (∫ s in Set.Icc (t0 - δ) (t0 + δ), ‖F s‖)
            + ∫ _s in Set.Icc (t0 - δ) (t0 + δ), (m : ℝ) * κ * (2 * ‖x0‖ + 1) :=
        integral_add (hFint.integrableOn)
          (integrableOn_const (C := (m : ℝ) * κ * (2 * ‖x0‖ + 1)) (hs := hIccvol))
      have hvol : volume.real (Set.Icc (t0 - δ) (t0 + δ)) = 2 * δ := by
        rw [MeasureTheory.measureReal_def, Real.volume_Icc,
          show t0 + δ - (t0 - δ) = 2 * δ from by ring,
          ENNReal.toReal_ofReal (by linarith)]
      rw [hIadd, MeasureTheory.setIntegral_const, hvol, smul_eq_mul]
      nlinarith [hsmallF,
        mul_le_mul_of_nonneg_right hδκ (show (0 : ℝ) ≤ 2 * ‖x0‖ + 1 by positivity),
        norm_nonneg x0]
  obtain ⟨x, hxc, _, hxeq⟩ := S.exists_solution
  exact ⟨x, hxc, hxeq⟩

/-- **A.e. differentiability from the integral equation** (Lebesgue
differentiation): a curve satisfying `y t = y₀ + ∫₀ᵗ g` on `[0,T]` with `g` interval integrable
has `y' = g` a.e. on `[0,T]`. -/
lemma ae_hasDerivAt_of_integral_eq {T : ℝ} (hT : 0 ≤ T)
    {g y : ℝ → Fin m → ℝ} {y₀ : Fin m → ℝ}
    (hgint : IntervalIntegrable g volume 0 T)
    (hyeq : ∀ t ∈ Set.Icc (0 : ℝ) T, y t = y₀ + ∫ s in (0 : ℝ)..t, g s) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), HasDerivAt y (g t) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hgint.ae_hasDerivAt_integral, volume.ae_ne 0, volume.ae_ne T] with t h h0 h1 ht
  rw [Set.uIcc_of_le hT] at h
  refine ((h ht 0 ⟨le_rfl, hT⟩).const_add y₀).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (ht.1.lt_of_ne' h0) (ht.2.lt_of_ne h1)] with s hs using hyeq s hs

/-- **Componentwise absolute continuity from the vector integral equation.**  Each coordinate of a
curve satisfying `y t = y₀ + ∫₀ᵗ g` is absolutely continuous on `[0,T]`.

This is the property the `C¹`-free Galerkin pipeline runs on: it is what survives in the honest
measurable-in-`t` regime, and it is enough for FTC, the product rule and integration by parts
(`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` and friends). -/
lemma absolutelyContinuousOnInterval_of_integral_eq {T : ℝ} (hT : 0 ≤ T)
    {g y : ℝ → Fin m → ℝ} {y₀ : Fin m → ℝ}
    (hgint : IntervalIntegrable g volume 0 T)
    (hyeq : ∀ t ∈ Set.Icc (0 : ℝ) T, y t = y₀ + ∫ s in (0 : ℝ)..t, g s) (i : Fin m) :
    AbsolutelyContinuousOnInterval (fun t ↦ y t i) 0 T := by
  have hLg : IntervalIntegrable (fun s ↦ g s i) volume 0 T := by
    rw [intervalIntegrable_iff] at hgint ⊢
    exact (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).integrable_comp hgint
  have h0 : y 0 = y₀ := by
    have h := hyeq 0 (Set.left_mem_Icc.mpr hT)
    simpa using h
  refine AbsolutelyContinuousOnInterval.of_integral_eq hLg (fun t ht ↦ ?_)
  rw [Set.uIcc_of_le hT] at ht
  have hgu : IntervalIntegrable g volume 0 t :=
    hgint.mono_set (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc le_rfl ht.2)
  have hproj : (∫ s in (0 : ℝ)..t, g s) i = ∫ s in (0 : ℝ)..t, g s i :=
    ((ContinuousLinearMap.proj i :
      (Fin m → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hgu).symm
  rw [h0, hyeq t ht, Pi.add_apply, hproj]

/-- **Global Carathéodory existence on `[0,T]` for the affine system.**  With `A` uniformly
bounded and measurable in `t` and `‖F‖` integrable, the system `y' = F(t) − A(t)y` has a global
solution on `[0,T]`: continuous, satisfying the integral equation (absolute continuity), and
solving the ODE a.e.  Proof: the local theorem (`CaratheodoryExistence`) for the field cut off at
the a priori bound of Grönwall's inequality; the a.e. derivative comes from Lebesgue
differentiation. -/
theorem affine_ode_exists_global_ac {T : ℝ} (hT : 0 ≤ T)
    (A : ℝ → Fin m → Fin m → ℝ) (F : ℝ → Fin m → ℝ) (y₀ : Fin m → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hA : ∀ t k j, |A t k j| ≤ κ)
    (hAmeas : ∀ k j, AEStronglyMeasurable (fun t ↦ A t k j) volume)
    (hFmeas : ∀ k, AEStronglyMeasurable (fun t ↦ F t k) volume)
    (hFint : Integrable (fun t ↦ ‖F t‖) volume) :
    ∃ y : ℝ → Fin m → ℝ, Continuous y ∧ y 0 = y₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, y t = y₀ + ∫ s in (0 : ℝ)..t, affineField A F s (y s)) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        HasDerivAt y (affineField A F t (y t)) t := by
  have hmκ : (0 : ℝ) ≤ (m : ℝ) * κ := mul_nonneg (Nat.cast_nonneg m) hκ
  -- cut the field off at an a priori bound `R`; the cut-off field has an integrable bound
  set M : ℝ := (m : ℝ) * κ
  set R : ℝ := (‖y₀‖ + ∫ s, ‖F s‖) * Real.exp (M * T)
  have hI0 : 0 ≤ ∫ s, ‖F s‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hR : 0 ≤ R := by positivity
  let c : (Fin m → ℝ) → Fin m → ℝ := fun y j ↦ max (-R) (min R (y j))
  have hc : Continuous c := by fun_prop
  have hcR (y) : ‖c y‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).2 fun j ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcid {y : Fin m → ℝ} (hy : ‖y‖ ≤ R) : c y = y := funext fun j ↦ by
    have h := abs_le.1 ((norm_le_pi_norm y j).trans hy)
    simp only [c]
    rw [min_eq_right h.2, max_eq_right h.1]
  have hcle (y) : ‖c y‖ ≤ ‖y‖ := by
    rcases le_total ‖y‖ R with h | h
    exacts [(hcid h).symm ▸ le_rfl, (hcR y).trans h]
  have hbd (t y) : ‖affineField A F t (c y)‖ ≤ ‖F t‖ + M * R :=
    (affineField_norm_le hκ hA t _).trans (by gcongr; exact hcR y)
  have hmi : IntegrableOn (fun s ↦ ‖F s‖ + M * R) (Set.Icc (0 - (T + 1)) (0 + (T + 1))) :=
    hFint.integrableOn.add (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  obtain ⟨y, hyc, -, hyeq⟩ := CaratheodoryExistence.IsSetup.exists_solution (x0 := y₀)
    (f := fun t y ↦ affineField A F t (c y)) (h := T + 1) (t0 := 0) (m := fun s ↦ ‖F s‖ + M * R)
    ⟨by linarith, integral_nonneg fun _ ↦ by positivity,
      fun x _ ↦ (affineField_comp_aestronglyMeasurable hAmeas hFmeas continuous_const).restrict,
      .of_forall fun t ↦ ((affineField_continuous_in_y A F t).comp hc).continuousOn,
      fun _ ↦ by positivity, hmi, .of_forall fun t x _ ↦ hbd t x, le_rfl⟩
  -- Grönwall's inequality: the solution stays where the field was not changed
  have hyR : ∀ t ∈ Set.Icc 0 T, ‖y t‖ ≤ R := fun t ht ↦ by
    have hMy (t : ℝ) : IntervalIntegrable (fun s ↦ M * ‖y s‖) volume 0 t :=
      (by fun_prop : Continuous fun s ↦ M * ‖y s‖).intervalIntegrable _ _
    refine (PDEResLib.le_mul_exp_of_le_add_integral_mul_const (β := fun _ ↦ M)
      (C := ‖y₀‖ + ∫ s, ‖F s‖) intervalIntegrable_const (.of_forall fun _ ↦ hmκ) (hMy T)
      (fun t ht ↦ ?_) ht).trans ?_
    · rw [hyeq t ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_assoc]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall fun s _ ↦
        (affineField_norm_le hκ hA s _).trans (add_le_add_right
          (mul_le_mul_of_nonneg_left (hcle (y s)) hmκ) _))
        (hFint.intervalIntegrable.add (hMy t))).trans ?_
      rw [intervalIntegral.integral_add hFint.intervalIntegrable (hMy t),
        intervalIntegral.integral_of_le ht.1]
      exact add_le_add_left
        (setIntegral_le_integral hFint (.of_forall fun _ ↦ norm_nonneg _)) _
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t]
      simp only [R]
      gcongr
      exact ht.2
  have hy : ∀ t ∈ Set.Icc 0 T, y t = y₀ + ∫ s in (0 : ℝ)..t, affineField A F s (y s) := by
    intro t ht
    rw [hyeq t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    simp only [hcid (hyR s ⟨hs.1, hs.2.trans ht.2⟩)]
  exact ⟨y, hyc, by simpa using hy 0 ⟨le_rfl, hT⟩, hy, ae_hasDerivAt_of_integral_eq hT
    (affineField_comp_intervalIntegrable hκ hA hAmeas hFmeas hFint hyc 0 T) hy⟩

end AffineCaratheodory
