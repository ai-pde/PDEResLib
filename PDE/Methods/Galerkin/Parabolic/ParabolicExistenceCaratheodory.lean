import PDE.Methods.Galerkin.Parabolic.GalerkinODE
import PDE.Methods.ODEMethods.AffineCaratheodoryGlobal

/-!
# Galerkin ODE solvability in the honest Carathéodory regime

The Galerkin system `d'(t) = F(t) − A(t)·d(t)` lives in the honest `L∞/L²` regime of Evans
§7.1.2 - the matrix `A(t)ₖⱼ = B(t)[wⱼ,wₖ]` and forcing `F(t)ₖ = (f t, wₖ)` are merely
*measurable* in `t` - while Mathlib only has classical Picard–Lindelöf, which needs the field
continuous in `t`.  The pure ODE theory lives in `PDE.Methods.ODEMethods.AffineCaratheodoryGlobal`:
`affine_ode_exists_global_ac` (global Carathéodory solution of the affine system with
measurable-in-`t`, uniformly bounded `A` and integrable forcing) and
`absolutelyContinuousOnInterval_of_integral_eq` (integral equation ⇒ componentwise absolute
continuity).  This file applies it to the Galerkin data:

* `galerkin_ode_solvable_ac` - **Evans §7.1.2, Theorem 1**: the Galerkin system of
  `exists_weakSolution` is globally solvable under that theorem's own hypotheses (`hP_bdd` +
  `hP_tmeas` + `f : L2TL2`), with a solution that is `GalerkinRegular` - continuous, absolutely
  continuous on `[0,T]`, and with square-integrable derivative - and satisfies `GalerkinODE`
  (the a.e. ODE + initial condition).  Absolute continuity is precisely the regularity Evans's
  Theorem 1 asserts; `C¹` would be *unprovable* here, since with measurable data forcing by the
  indicator of a fat Cantor set admits no `C¹` solution.  The `derivMemLp` field does not follow
  from absolute continuity (which gives only `L¹`) and is derived from the ODE itself. -/

open MeasureTheory ENNReal Filter Topology NNReal

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- Assemble a.e. strong measurability of a `Fin m → ℝ`-valued map from its components. -/
private lemma aestronglyMeasurable_pi_of_components {m : ℕ} {μ : Measure ℝ}
    {G : ℝ → Fin m → ℝ}
    (h : ∀ k, AEStronglyMeasurable (fun t => G t k) μ) : AEStronglyMeasurable G μ :=
  (aemeasurable_pi_iff.2 (fun k => (h k).aemeasurable)).aestronglyMeasurable

/-! ## Theorem 1 in the honest regime: global solvability of the Galerkin system

The Galerkin matrix `A(t)ₖⱼ = B(t)[wⱼ,wₖ]` is measurable in `t` (from v2's `hP_tmeas`, tested on
constant curves) and uniformly bounded (from `hP_bdd`); the forcing entries `(f t, wₖ)` are
measurable with `L¹` norm (from `f ∈ L²(0,T;L²)`).  Extending both by zero outside `[0,T]` gives
global Carathéodory data, and `affine_ode_exists_global_ac` yields the coefficients. -/

/-! ### Discharging the Carathéodory hypotheses for the Galerkin data
(T3 extraction from `galerkin_ode_solvable_ac`, guide §17.4) -/

/-- The extended Galerkin matrix is uniformly bounded, via `parabilinform_bound`. -/
lemma galerkin_ode_matrix_bdd
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ)
    {M : ℝ} (hP_bdd : ∀ t, (P t).IsBounded M) {m : ℕ} :
    ∀ (t : ℝ) (k j : Fin m),
      |(Set.Icc (0:ℝ) T).indicator
          (fun s => parabilinform (P s) (G.w (j : ℕ)) (G.w (k : ℕ))) t|
        ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1)
            * ((∑ i : Fin m, ‖G.w (i : ℕ)‖) * (∑ i : Fin m, ‖G.w (i : ℕ)‖)) := by
  have hMnn : 0 ≤ M := (abs_nonneg _).trans ((hP_bdd 0).2.2 0)
  set A : ℝ → Fin m → Fin m → ℝ := fun t k j =>
    (Set.Icc (0:ℝ) T).indicator
      (fun s => parabilinform (P s) (G.w (j : ℕ)) (G.w (k : ℕ))) t with hAdef
  set S : ℝ := ∑ i : Fin m, ‖G.w (i : ℕ)‖ with hSdef
  have hS_le : ∀ j : Fin m, ‖G.w (j : ℕ)‖ ≤ S := fun j =>
    Finset.single_le_sum (f := fun i : Fin m => ‖G.w (i : ℕ)‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ j)
  have hSnn : 0 ≤ S := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hκnn : 0 ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (S * S) :=
    mul_nonneg (mul_nonneg hMnn (by positivity)) (mul_nonneg hSnn hSnn)
  show ∀ (t : ℝ) (k j : Fin m),
    |A t k j| ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (S * S)
  intro t k j
  by_cases htmem : t ∈ Set.Icc (0:ℝ) T
  · rw [hAdef]
    simp only [Set.indicator_of_mem htmem]
    refine (parabilinform_bound (P := P t) M (hP_bdd t)
      (G.w (j : ℕ)) (G.w (k : ℕ))).trans ?_
    have h1 : ‖G.w (j : ℕ)‖ * ‖G.w (k : ℕ)‖ ≤ S * S :=
      mul_le_mul (hS_le j) (hS_le k) (norm_nonneg _) hSnn
    have h2 : 0 ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) := mul_nonneg hMnn (by positivity)
    calc M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * ‖G.w (j : ℕ)‖ * ‖G.w (k : ℕ)‖
        = M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (‖G.w (j : ℕ)‖ * ‖G.w (k : ℕ)‖) := by ring
      _ ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (S * S) := mul_le_mul_of_nonneg_left h1 h2
  · rw [hAdef]
    simp only [Set.indicator_of_notMem htmem]
    simpa using hκnn

/-- Measurability of the extended matrix: `hP_tmeas` tested on constant curves. -/
lemma galerkin_ode_matrix_meas
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ)
    (hP_tmeas : ∀ (z : L2TH10U d U hU T) (w0 : H1U0 d U hU),
      AEStronglyMeasurable (fun t => parabilinform (P t) (z t) w0)
        (volume.restrict (Set.Icc (0:ℝ) T))) {m : ℕ} :
    ∀ (k j : Fin m), AEStronglyMeasurable
      (fun t => (Set.Icc (0:ℝ) T).indicator
        (fun s => parabilinform (P s) (G.w (j : ℕ)) (G.w (k : ℕ))) t) volume := by
  intro k j
  have hz := hP_tmeas (Lp.const 2 (volume.restrict (Set.Icc (0:ℝ) T)) (G.w (j : ℕ)))
    (G.w (k : ℕ))
  have hraw : AEStronglyMeasurable
      (fun t => parabilinform (P t) (G.w (j : ℕ)) (G.w (k : ℕ)))
      (volume.restrict (Set.Icc (0:ℝ) T)) := by
    refine hz.congr ?_
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Set.Icc (0:ℝ) T)) (G.w (j : ℕ))]
      with t ht
    rw [ht]
    rfl
  exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hraw

/-- Measurability of the extended forcing column. -/
lemma galerkin_ode_forcing_meas
    (G : GalerkinBasis d U hU) (T : ℝ) (f : L2TL2 d U T) {m : ℕ} :
    ∀ k : Fin m, AEStronglyMeasurable
      (fun t => (Set.Icc (0:ℝ) T).indicator
        (fun s => (inner ℝ (f s) (WkpU.toLp (G.w (k : ℕ)).val) : ℝ)) t) volume := fun k =>
  (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
    ((MeasureTheory.Lp.aestronglyMeasurable f).inner aestronglyMeasurable_const)

/-- The extended forcing is dominated by the extended `‖f‖` (`L²`-orthonormal basis). -/
lemma galerkin_ode_forcing_norm_le
    (G : GalerkinBasis d U hU) (T : ℝ) (f : L2TL2 d U T) {m : ℕ} :
    ∀ t : ℝ, ‖(fun k : Fin m => (Set.Icc (0:ℝ) T).indicator
        (fun s => (inner ℝ (f s) (WkpU.toLp (G.w (k : ℕ)).val) : ℝ)) t)‖
      ≤ (Set.Icc (0:ℝ) T).indicator (fun s => ‖f s‖) t := by
  set F : ℝ → Fin m → ℝ := fun t k =>
    (Set.Icc (0:ℝ) T).indicator
      (fun s => (inner ℝ (f s) (WkpU.toLp (G.w (k : ℕ)).val) : ℝ)) t with hFdef
  show ∀ t : ℝ, ‖F t‖ ≤ (Set.Icc (0:ℝ) T).indicator (fun s => ‖f s‖) t
  intro t
  by_cases htmem : t ∈ Set.Icc (0:ℝ) T
  · rw [Set.indicator_of_mem htmem]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun k => ?_)
    rw [hFdef]
    simp only [Set.indicator_of_mem htmem]
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [G.orthonormal_L2.1 (k : ℕ), mul_one]
  · rw [Set.indicator_of_notMem htmem]
    refine (pi_norm_le_iff_of_nonneg le_rfl).2 (fun k => ?_)
    rw [hFdef]
    simp only [Set.indicator_of_notMem htmem]
    simp

/-- The extended forcing norm is integrable on all of `ℝ`. -/
lemma galerkin_ode_forcing_int
    (G : GalerkinBasis d U hU) (T : ℝ) (f : L2TL2 d U T) {m : ℕ} :
    Integrable (fun t => ‖(fun k : Fin m => (Set.Icc (0:ℝ) T).indicator
        (fun s => (inner ℝ (f s) (WkpU.toLp (G.w (k : ℕ)).val) : ℝ)) t)‖) volume := by
  set F : ℝ → Fin m → ℝ := fun t k =>
    (Set.Icc (0:ℝ) T).indicator
      (fun s => (inner ℝ (f s) (WkpU.toLp (G.w (k : ℕ)).val) : ℝ)) t with hFdef
  show Integrable (fun t => ‖F t‖) volume
  have hfnorm : Integrable (fun t => ‖f t‖) (volume.restrict (Set.Icc (0:ℝ) T)) :=
    ((MeasureTheory.Lp.memLp f).integrable (by norm_num)).norm
  refine Integrable.mono' ((integrable_indicator_iff measurableSet_Icc).mpr hfnorm)
    ((aestronglyMeasurable_pi_of_components (fun k => galerkin_ode_forcing_meas G T f k)).norm) ?_
  refine Eventually.of_forall (fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact galerkin_ode_forcing_norm_le G T f t

set_option maxHeartbeats 400000 in
/-- **Global solvability of the Galerkin system (Evans §7.1.2, Theorem 1).**  Under the
hypotheses of `exists_weakSolution` (uniform bound `hP_bdd`, time-measurability `hP_tmeas`,
`L²(0,T;L²)` forcing), the `m`-dimensional Galerkin system has a global solution on `[0,T]`:
coefficients that are `GalerkinRegular` - continuous, absolutely continuous on `[0,T]` (via the
explicit integral equation), with square-integrable derivative - and satisfy `GalerkinODE` (the
a.e. ODE + initial condition).  No continuity-in-`t` assumption on the data, and no false `∃!`
(the ODE clause is a.e., so a solution modified on a null set still satisfies it). -/
theorem galerkin_ode_solvable_ac
    (G : GalerkinBasis d U hU) (P : ℝ → ParabolicCoeffs d) (T : ℝ) (hT : 0 < T)
    {M : ℝ} (hP_bdd : ∀ t, (P t).IsBounded M)
    (hP_tmeas : ∀ (z : L2TH10U d U hU T) (w0 : H1U0 d U hU),
      AEStronglyMeasurable (fun t => parabilinform (P t) (z t) w0)
        (volume.restrict (Set.Icc (0:ℝ) T)))
    (f : L2TL2 d U T) (g : Lp ℝ 2 (μU d U)) (m : ℕ) :
    ∃ dCoeffs : Fin m → ℝ → ℝ,
      GalerkinRegular T dCoeffs ∧ GalerkinODE G P T f g dCoeffs := by
  have hMnn : 0 ≤ M := (abs_nonneg _).trans ((hP_bdd 0).2.2 0)
  -- the Galerkin data, extended by zero outside [0,T]
  set A : ℝ → Fin m → Fin m → ℝ := fun t k j =>
    (Set.Icc (0:ℝ) T).indicator
      (fun s => parabilinform (P s) (G.w (j : ℕ)) (G.w (k : ℕ))) t with hAdef
  set F : ℝ → Fin m → ℝ := fun t k =>
    (Set.Icc (0:ℝ) T).indicator
      (fun s => (inner ℝ (f s) (WkpU.toLp (G.w (k : ℕ)).val) : ℝ)) t with hFdef
  -- uniform bound on the matrix entries
  set S : ℝ := ∑ i : Fin m, ‖G.w (i : ℕ)‖ with hSdef
  have hS_le : ∀ j : Fin m, ‖G.w (j : ℕ)‖ ≤ S := fun j =>
    Finset.single_le_sum (f := fun i : Fin m => ‖G.w (i : ℕ)‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ j)
  have hSnn : 0 ≤ S := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hκnn : 0 ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (S * S) :=
    mul_nonneg (mul_nonneg hMnn (by positivity)) (mul_nonneg hSnn hSnn)
  have hA_bdd : ∀ t k j, |A t k j| ≤ M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (S * S) :=
    galerkin_ode_matrix_bdd G P T hP_bdd
  have hA_meas : ∀ k j, AEStronglyMeasurable (fun t => A t k j) volume :=
    galerkin_ode_matrix_meas G P T hP_tmeas
  have hF_meas : ∀ k, AEStronglyMeasurable (fun t => F t k) volume :=
    galerkin_ode_forcing_meas G T f
  have hFnorm_le : ∀ t, ‖F t‖ ≤ (Set.Icc (0:ℝ) T).indicator (fun s => ‖f s‖) t :=
    galerkin_ode_forcing_norm_le G T f
  have hF_int : Integrable (fun t => ‖F t‖) volume :=
    galerkin_ode_forcing_int G T f
  -- solve the affine system globally
  obtain ⟨y, hyc, hy0, hyint, hyae⟩ := affine_ode_exists_global_ac hT A F
    (fun k => inner ℝ g (WkpU.toLp (G.w (k : ℕ)).val)) hκnn hA_bdd hA_meas hF_meas hF_int
  -- the Carathéodory field along the solution is interval integrable, so each coordinate of `y`
  -- is an indefinite integral - i.e. absolutely continuous on `[0,T]`
  have hfieldint : IntervalIntegrable (fun s => affineField A F s (y s)) volume 0 T :=
    affineField_comp_intervalIntegrable hκnn hA_bdd hA_meas hF_meas hF_int hyc 0 T
  -- `‖y‖` is bounded on the compact `[0,T]`
  obtain ⟨Cy, hCy⟩ :=
    ((isCompact_Icc (a := (0:ℝ)) (b := T)).image_of_continuousOn hyc.norm.continuousOn).bddAbove
  have hCy' : ∀ t ∈ Set.Icc (0:ℝ) T, ‖y t‖ ≤ Cy := fun t ht => hCy ⟨t, ht, rfl⟩
  have hCynn : 0 ≤ Cy := le_trans (norm_nonneg _) (hCy' 0 (Set.left_mem_Icc.mpr hT.le))
  have hfield_meas : AEStronglyMeasurable (fun t => affineField A F t (y t)) volume :=
    affineField_comp_aestronglyMeasurable hA_meas hF_meas hyc
  -- **Square integrability of the derivative.**  Absolute continuity only gives `L¹`; the `L²`
  -- bound comes from the ODE, since a.e. the derivative *is* the affine field, which is dominated
  -- by `‖f t‖ + m·κ·Cy ∈ L²(0,T)`.
  have hderivMemLp : ∀ k : Fin m,
      MemLp (deriv (fun τ => y τ k)) 2 (volume.restrict (Set.Icc (0:ℝ) T)) := by
    intro k
    have haeeq : (fun t => affineField A F t (y t) k)
        =ᵐ[volume.restrict (Set.Icc (0:ℝ) T)] deriv (fun τ => y τ k) := by
      filter_upwards [hyae] with t hd
      exact ((hasDerivAt_pi.1 hd k).deriv).symm
    refine MemLp.ae_eq haeeq ?_
    have hmκ : (0:ℝ) ≤ (m : ℝ) * (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (S * S)) :=
      mul_nonneg (Nat.cast_nonneg m) hκnn
    have hbound : MemLp (fun t => ‖f t‖
        + (m : ℝ) * (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (S * S)) * Cy) 2
        (volume.restrict (Set.Icc (0:ℝ) T)) :=
      ((MeasureTheory.Lp.memLp f).norm).add (memLp_const _)
    refine MemLp.of_le hbound
      (((continuous_apply k).comp_aestronglyMeasurable hfield_meas).restrict) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with t ht
    have h1 : ‖affineField A F t (y t) k‖ ≤ ‖affineField A F t (y t)‖ := norm_le_pi_norm _ k
    have h2 : ‖affineField A F t (y t)‖
        ≤ ‖F t‖ + (m : ℝ) * (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (S * S)) * ‖y t‖ :=
      affineField_norm_le hκnn hA_bdd t (y t)
    have h3 : ‖F t‖ ≤ ‖f t‖ := by
      have h := hFnorm_le t
      rwa [Set.indicator_of_mem ht] at h
    have h5 : ‖(‖f t‖ + (m : ℝ) * (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (S * S)) * Cy)‖
        = ‖f t‖ + (m : ℝ) * (M * ((d : ℝ) ^ 2 + (d : ℝ) + 1) * (S * S)) * Cy := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      positivity
    rw [h5]
    nlinarith [mul_le_mul_of_nonneg_left (hCy' t ht) hmκ]
  refine ⟨fun k t => y t k,
    ⟨fun k => (continuous_apply k).comp hyc,
     fun k => absolutelyContinuousOnInterval_of_integral_eq hT hfieldint hyint k,
     hderivMemLp⟩,
    fun k => ?_, fun k => ?_⟩
  · -- the a.e. Galerkin ODE
    filter_upwards [hyae, ae_restrict_mem measurableSet_Icc] with t hd ht
    show deriv (fun τ => y τ k) t
        + ∑ j : Fin m, y t j * parabilinform (P t) (G.w (j : ℕ)) (G.w (k : ℕ))
      = inner ℝ (f t) (WkpU.toLp (G.w (k : ℕ)).val)
    rw [(hasDerivAt_pi.1 hd k).deriv]
    show (F t k - ∑ j, A t k j * y t j)
        + ∑ j : Fin m, y t j * parabilinform (P t) (G.w (j : ℕ)) (G.w (k : ℕ))
      = inner ℝ (f t) (WkpU.toLp (G.w (k : ℕ)).val)
    have hFt : F t k = inner ℝ (f t) (WkpU.toLp (G.w (k : ℕ)).val) := by
      rw [hFdef]
      simp only [Set.indicator_of_mem ht]
    have hsum : ∑ j, A t k j * y t j
        = ∑ j : Fin m, y t j * parabilinform (P t) (G.w (j : ℕ)) (G.w (k : ℕ)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hAdef]
      simp only [Set.indicator_of_mem ht]
      rw [mul_comm]
    rw [hFt, hsum]
    ring
  · -- the initial condition
    show y 0 k = inner ℝ g (WkpU.toLp (G.w (k : ℕ)).val)
    rw [hy0]
