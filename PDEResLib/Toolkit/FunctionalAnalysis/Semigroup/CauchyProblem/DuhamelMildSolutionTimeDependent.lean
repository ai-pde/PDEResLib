import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting
import PDEResLib.Toolkit.ODE.Inequalities.GronwallInequalities

/-!
# Mild solutions of the Duhamel equation with a time-dependent Lipschitz nonlinearity

Let `X` be a Banach space, `S(s) : X → X` (`s ∈ ℝ`) bounded operators with `‖S(s)‖ ≤ 1`, jointly
continuous in `(s, f)` (a strongly continuous contraction family, e.g. a `C₀`-semigroup extended
by `S(s) = id` for `s ≤ 0`), `N : ℝ × X → X` jointly continuous and **uniformly `M`-Lipschitz in
the second variable**, and `w : [0,T] → X` continuous. A *mild solution* on `[0, T]` is
`u ∈ C([0,T]; X)` with

  `u(t) = w(t) + ∫₀ᵗ S(t − r) N(r, u(r)) dr`   (Bochner integral in `X`).

This generalises `PDE.Methods.Semigroup.DuhamelMildSolution` (time-independent, `1`-Lipschitz
`N`) to the situation of a heat equation with a bounded time-dependent potential
`∂ₜu − Δu + c(t,x)u = f`, where `N(r, v) = f(r) − c(r,·) v`.

* `eqOn_of_eq_add_integral`: **uniqueness** — `φ(t) = ‖u(t) − v(t)‖` satisfies `φ(t) ≤ M ∫₀ᵗ φ`,
  hence vanishes (Grönwall, `eq_zero_of_le_const_mul_integral`).
* `exists_mildSolution_td`: **existence** — Picard iteration in `C([0,T]; X)`; the iterates satisfy
  `‖𝓕ᵐu(t) − 𝓕ᵐv(t)‖ ≤ (Mt)ᵐ/m! ‖u − v‖_∞`, so some iterate is a contraction and the Banach
  fixed-point theorem applies (equivalent to the textbook weighted norm `sup e^{−βt}‖u(t)‖`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Duhamel.TimeDependent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## Uniqueness -/

/-- **Integral Grönwall inequality**: a continuous `φ` on `[0, T]` with `φ(t) ≤ a + M ∫₀ᵗ φ`,
where `M ≥ 0`, satisfies `φ(t) ≤ a e^{Mt}`. -/
theorem le_mul_exp_of_le_add_const_mul_integral {φ : ℝ → ℝ} {T M a : ℝ} (hM : 0 ≤ M)
    (hφ : ContinuousOn φ (Icc 0 T)) (hle : ∀ t ∈ Icc 0 T, φ t ≤ a + M * ∫ r in (0 : ℝ)..t, φ r)
    {t : ℝ} (ht : t ∈ Icc 0 T) : φ t ≤ a * Real.exp (M * t) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
    (f := φ) (by rw [uIcc_of_le hT]; exact hφ.integrableOn_Icc)
  rw [uIcc_of_le hT] at hc
  have hφ' := hφ.mono Ioo_subset_Icc_self
  have hgr := Gronwall.le_mul_exp_of_hasDerivAt_le_Icc (C := M)
    (E := fun t ↦ a + M * ∫ r in (0 : ℝ)..t, φ r) (continuousOn_const.add (hc.const_mul M))
    (fun s hs ↦ ((intervalIntegral.integral_hasDerivAt_right
      ((hφ.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      (hφ'.stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hφ'.continuousAt (isOpen_Ioo.mem_nhds hs))).const_mul M).const_add a)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hle s (Ioo_subset_Icc_self hs)) hM) ht
  simpa using (hle t ht).trans hgr

/-- **Integral Grönwall inequality (homogeneous, with constant)**: a nonnegative continuous `φ`
on `[0, T]` with `φ(t) ≤ M ∫₀ᵗ φ` vanishes identically. -/
theorem eq_zero_of_le_const_mul_integral {φ : ℝ → ℝ} {T M : ℝ} (hM : 0 ≤ M)
    (hφ : ContinuousOn φ (Icc 0 T))
    (hφ0 : ∀ t ∈ Icc 0 T, 0 ≤ φ t) (hle : ∀ t ∈ Icc 0 T, φ t ≤ M * ∫ r in (0 : ℝ)..t, φ r) :
    ∀ t ∈ Icc 0 T, φ t = 0 := fun t ht ↦
  (by simpa using le_mul_exp_of_le_add_const_mul_integral (a := 0) hM hφ (by simpa using hle) ht :
    φ t ≤ 0).antisymm (hφ0 t ht)

/-- If `‖S‖ ≤ 1` and `‖a - b‖ ≤ c`, then `‖S a - S b‖ ≤ c`. -/
private theorem norm_apply_sub_apply_le {S : X →L[ℝ] X} (hS : ‖S‖ ≤ 1) {a b : X} {c : ℝ}
    (h : ‖a - b‖ ≤ c) : ‖S a - S b‖ ≤ c := by
  simpa using (S.le_of_opNorm_le hS _).trans ((one_mul _).trans_le h)

/-- **Uniqueness for the Duhamel equation `u(t) = w(t) + ∫₀ᵗ S(t − r) N(r, u(r)) dr`** with
contractive propagators and a uniformly `M`-Lipschitz nonlinearity. -/
theorem eqOn_of_eq_add_integral {T M : ℝ} (hM : 0 ≤ M) (S : ℝ → X →L[ℝ] X) (hS : ∀ s, ‖S s‖ ≤ 1)
    (N : ℝ → X → X) (hN : ∀ r a b, ‖N r a - N r b‖ ≤ M * ‖a - b‖) (w : ℝ → X) {u v : ℝ → X}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hui : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun r ↦ S (t - r) (N r (u r))) volume 0 t)
    (hvi : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun r ↦ S (t - r) (N r (v r))) volume 0 t)
    (hu_eq : ∀ t ∈ Icc 0 T, u t = w t + ∫ r in (0 : ℝ)..t, S (t - r) (N r (u r)))
    (hv_eq : ∀ t ∈ Icc 0 T, v t = w t + ∫ r in (0 : ℝ)..t, S (t - r) (N r (v r))) :
    ∀ t ∈ Icc 0 T, u t = v t := by
  have hφc : ContinuousOn (fun t ↦ ‖u t - v t‖) (Icc 0 T) := (hu.sub hv).norm
  refine fun t ht ↦ sub_eq_zero.1 (norm_eq_zero.1
    (eq_zero_of_le_const_mul_integral hM hφc (fun t _ ↦ norm_nonneg _) (fun t ht ↦ ?_) t ht))
  rw [hu_eq t ht, hv_eq t ht, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (hui t ht) (hvi t ht), ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.norm_integral_le_of_norm_le ht.1
    (ae_of_all _ fun r _ ↦ norm_apply_sub_apply_le (hS _) (hN r _ _))
    (((hφc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1).const_mul M)

/-! ## Existence: Picard iteration in `C([0,T]; X)` -/

section Existence

variable {T : ℝ}

/-- Extension of `u ∈ C([0,T]; X)` to `ℝ` by the nearest-point projection onto `[0,T]`. -/
noncomputable def extTD (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, X)) (t : ℝ) : X :=
  u (projIcc 0 T hT t)

omit [NormedSpace ℝ X] in
/-- If `0 ≤ T`, then `extTD hT u` is continuous. -/
lemma continuous_extTD (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, X)) : Continuous (extTD hT u) :=
  u.continuous.comp continuous_projIcc

omit [NormedSpace ℝ X] in
/-- If `0 ≤ T` and `t ∈ Icc 0 T`, then `extTD hT u t` equals `u ⟨t, ht⟩`. -/
lemma extTD_of_mem (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, X)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    extTD hT u t = u ⟨t, ht⟩ := by
  simp [extTD, projIcc_of_mem hT ht]

omit [NormedSpace ℝ X] in
/-- Extending from `[0, T]` to `ℝ` does not increase the distance of two functions. -/
lemma norm_extTD_sub_le (hT : 0 ≤ T) (u v : C(Icc (0 : ℝ) T, X)) (t : ℝ) :
    ‖extTD hT u t - extTD hT v t‖ ≤ ‖u - v‖ := by
  have := ContinuousMap.norm_coe_le_norm (u - v) (projIcc 0 T hT t)
  rwa [sub_apply] at this

variable {M : ℝ} (hT : 0 ≤ T) (S : ℝ → X →L[ℝ] X) (hSc : Continuous fun p : ℝ × X ↦ S p.1 p.2)
  (N : ℝ → X → X) (hNc : Continuous fun p : ℝ × X ↦ N p.1 p.2)
  (hN : ∀ r a b, ‖N r a - N r b‖ ≤ M * ‖a - b‖) (w : ℝ → X) (hw : ContinuousOn w (Icc 0 T))

include hSc hNc in
/-- Joint continuity of the Duhamel integrand `(t, r) ↦ S(t − r) N(r, u(r))`. -/
lemma continuous_integrand_td (u : C(Icc (0 : ℝ) T, X)) :
    Continuous fun p : ℝ × ℝ ↦ S (p.1 - p.2) (N p.2 (extTD hT u p.2)) :=
  hSc.comp ((continuous_fst.sub continuous_snd).prodMk
    (hNc.comp (continuous_snd.prodMk ((continuous_extTD hT u).comp continuous_snd))))

/-- The Picard map `𝓕u(t) = w(t) + ∫₀ᵗ S(t − r) N(r, u(r)) dr` on `C([0,T]; X)`. -/
noncomputable def picardTD (u : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, X) :=
  ⟨fun t ↦ w t + ∫ r in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - r) (N r (extTD hT u r)), by
    refine hw.domRestrict.add ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (t : Icc (0 : ℝ) T) (r : ℝ) ↦ S ((t : ℝ) - r) (N r (extTD hT u r))) ?_
      continuous_subtypeVal
    exact (continuous_integrand_td hT S hSc N hNc u).comp
      (continuous_subtypeVal.prodMap continuous_id)⟩

/-- `picardTD hT S hSc N hNc w hw u t` equals `w t + ∫ r in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - r) (N r
(extTD hT u r))`. -/
lemma picardTD_apply (u : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T) :
    picardTD hT S hSc N hNc w hw u t =
      w t + ∫ r in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - r) (N r (extTD hT u r)) := rfl

variable (hS : ∀ s, ‖S s‖ ≤ 1)

include hS hN in
/-- The basic Picard estimate `‖𝓕u(t) − 𝓕v(t)‖ ≤ M ∫₀ᵗ ‖u(r) − v(r)‖ dr`. -/
lemma norm_picardTD_sub_le (u v : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T) :
    ‖picardTD hT S hSc N hNc w hw u t - picardTD hT S hSc N hNc w hw v t‖ ≤
      ∫ r in (0 : ℝ)..(t : ℝ), M * ‖extTD hT u r - extTD hT v r‖ := by
  have hc (u : C(Icc (0 : ℝ) T, X)) :
      IntervalIntegrable (fun r : ℝ ↦ S ((t : ℝ) - r) (N r (extTD hT u r))) volume 0 t :=
    ((continuous_integrand_td hT S hSc N hNc u).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [picardTD_apply, picardTD_apply, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (hc u) (hc v)]
  exact intervalIntegral.norm_integral_le_of_norm_le t.property.1
    (ae_of_all _ fun r _ ↦ norm_apply_sub_apply_le (hS _) (hN r _ _))
    ((((continuous_extTD hT u).sub (continuous_extTD hT v)).norm.const_mul M).intervalIntegrable
      _ _)

include hS hN in
/-- **Iterated Picard estimate**: `‖𝓕ᵐu(t) − 𝓕ᵐv(t)‖ ≤ (Mt)ᵐ/m! ‖u − v‖`. -/
lemma norm_iterate_picardTD_sub_le (hM : 0 ≤ M) (u v : C(Icc (0 : ℝ) T, X)) (m : ℕ)
    (t : Icc (0 : ℝ) T) :
    ‖(picardTD hT S hSc N hNc w hw)^[m] u t - (picardTD hT S hSc N hNc w hw)^[m] v t‖ ≤
      (M * (t : ℝ)) ^ m / m.factorial * ‖u - v‖ := by
  induction m generalizing t with
  | zero =>
    simpa using ContinuousMap.norm_coe_le_norm (u - v) t
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (norm_picardTD_sub_le hT S hSc N hNc hN w hw hS _ _ t).trans ?_
    have hbound : ∀ r ∈ Icc (0 : ℝ) (t : ℝ),
        M * ‖extTD hT ((picardTD hT S hSc N hNc w hw)^[m] u) r -
          extTD hT ((picardTD hT S hSc N hNc w hw)^[m] v) r‖ ≤
          M * ((M * r) ^ m / m.factorial * ‖u - v‖) := by
      intro r hr
      have hr' : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans t.property.2⟩
      rw [extTD_of_mem hT _ hr', extTD_of_mem hT _ hr']
      exact mul_le_mul_of_nonneg_left (ih ⟨r, hr'⟩) hM
    calc ∫ r in (0 : ℝ)..(t : ℝ), M * ‖extTD hT ((picardTD hT S hSc N hNc w hw)^[m] u) r -
            extTD hT ((picardTD hT S hSc N hNc w hw)^[m] v) r‖
        ≤ ∫ r in (0 : ℝ)..(t : ℝ), M * ((M * r) ^ m / m.factorial * ‖u - v‖) :=
          intervalIntegral.integral_mono_on t.property.1
            ((((continuous_extTD hT ((picardTD hT S hSc N hNc w hw)^[m] u)).sub
              (continuous_extTD hT ((picardTD hT S hSc N hNc w hw)^[m] v))).norm.const_mul
                M).intervalIntegrable 0 t)
            (Continuous.intervalIntegrable
              (by fun_prop : Continuous fun r : ℝ ↦ M * ((M * r) ^ m / (m.factorial : ℝ) * ‖u - v‖))
              0 t)
            hbound
      _ = (M * (t : ℝ)) ^ (m + 1) / (m + 1).factorial * ‖u - v‖ := by
          have : (fun r : ℝ ↦ M * ((M * r) ^ m / (m.factorial : ℝ) * ‖u - v‖)) =
              fun r : ℝ ↦ r ^ m * (M ^ (m + 1) / (m.factorial : ℝ) * ‖u - v‖) := by
            funext r; rw [mul_pow, pow_succ]; ring
          rw [this, intervalIntegral.integral_mul_const, integral_pow, Nat.factorial_succ]
          push_cast
          field_simp
          ring

include hS hN in
/-- The sup-norm contraction estimate for the iterates: `‖𝓕ᵐu − 𝓕ᵐv‖ ≤ (MT)ᵐ/m! ‖u − v‖`. -/
lemma norm_iterate_picardTD_sub_le' (hM : 0 ≤ M) (u v : C(Icc (0 : ℝ) T, X)) (m : ℕ) :
    ‖(picardTD hT S hSc N hNc w hw)^[m] u - (picardTD hT S hSc N hNc w hw)^[m] v‖ ≤
      (M * T) ^ m / m.factorial * ‖u - v‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  refine fun t ↦ (norm_iterate_picardTD_sub_le hT S hSc N hNc hN w hw hS hM u v m t).trans ?_
  have h1 : 0 ≤ M * (t : ℝ) := mul_nonneg hM t.property.1
  have h2 : M * (t : ℝ) ≤ M * T := mul_le_mul_of_nonneg_left t.property.2 hM
  gcongr

variable [CompleteSpace X]

include hS hN in
/-- The Picard map has a fixed point in `C([0,T]; X)`. -/
theorem exists_fixedPoint_picardTD (hM : 0 ≤ M) :
    ∃ u : C(Icc (0 : ℝ) T, X), picardTD hT S hSc N hNc w hw u = u := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (M * T) ^ m / m.factorial < 1 :=
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (M * T)).eventually_lt_const one_pos).exists
  have hC : ContractingWith ⟨(M * T) ^ m / m.factorial, by positivity⟩
      ((picardTD hT S hSc N hNc w hw)^[m]) := by
    refine ⟨mod_cast hm, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_iterate_picardTD_sub_le' hT S hSc N hNc hN w hw hS hM u v m
  exact ⟨_, hC.isFixedPt_fixedPoint_iterate⟩

include hT hSc hNc hN hw hS in
/-- **Existence of a mild solution** of `u(t) = w(t) + ∫₀ᵗ S(t − r) N(r, u(r)) dr` on `[0, T]`:
there is a continuous `u : ℝ → X` whose Duhamel integrand is integrable and which satisfies the
equation for every `t ∈ [0, T]`. -/
theorem exists_mildSolution_td (hM : 0 ≤ M) :
    ∃ u : ℝ → X, Continuous u ∧
      (∀ t ∈ Icc 0 T, IntervalIntegrable (fun r ↦ S (t - r) (N r (u r))) volume 0 t) ∧
      ∀ t ∈ Icc 0 T, u t = w t + ∫ r in (0 : ℝ)..t, S (t - r) (N r (u r)) := by
  obtain ⟨x, hx⟩ := exists_fixedPoint_picardTD hT S hSc N hNc hN w hw hS hM
  refine ⟨extTD hT x, continuous_extTD hT x, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · have hc : Continuous fun r : ℝ ↦ S (t - r) (N r (extTD hT x r)) :=
      (continuous_integrand_td hT S hSc N hNc x).comp (continuous_const.prodMk continuous_id)
    exact hc.intervalIntegrable 0 t
  · rw [extTD_of_mem hT x ht]
    conv_lhs => rw [← hx]
    exact picardTD_apply hT S hSc N hNc w hw x ⟨t, ht⟩

end Existence

/-! ## The forcing term `t ↦ ∫₀ᵗ S(t − s) f(s) ds` for an integrable `f` -/

section Forcing

variable {T : ℝ} (S : ℝ → X →L[ℝ] X) (hSc : Continuous fun p : ℝ × X ↦ S p.1 p.2)
  (hS : ∀ s, ‖S s‖ ≤ 1) {f : ℝ → X} (hfi : IntegrableOn f (Icc 0 T))

include hSc hfi in
/-- Measurability of the integrand `s ↦ S(t − s) f(s)` on `(0, t]`. -/
lemma aestronglyMeasurable_forcing_integrand {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (fun s ↦ S (t - s) (f s)) (volume.restrict (Ioc 0 t)) := by
  have hf' : AEStronglyMeasurable f (volume.restrict (Ioc 0 t)) :=
    hfi.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)
  fun_prop

include hSc hS hfi in
/-- Integrability of the integrand `s ↦ S(t − s) f(s)` on `[0, t]`. -/
lemma intervalIntegrable_forcing_integrand {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ S (t - s) (f s)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  refine Integrable.mono'
    (hfi.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))).norm
    (aestronglyMeasurable_forcing_integrand S hSc hfi ht) (ae_of_all _ fun s ↦ ?_)
  calc ‖S (t - s) (f s)‖ ≤ ‖S (t - s)‖ * ‖f s‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖f s‖ := mul_le_mul_of_nonneg_right (hS _) (norm_nonneg _)
    _ = ‖f s‖ := one_mul _

include hSc hS hfi in
/-- **Continuity of the Duhamel forcing term**: for `f ∈ L¹(0,T; X)` and a strongly continuous
contraction family `S`, the map `t ↦ ∫₀ᵗ S(t − s) f(s) ds` is continuous on `[0, T]`
(dominated convergence with the integrable bound `‖f‖`). -/
theorem continuousOn_duhamelForcing :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, S (t - s) (f s)) (Icc 0 T) := by
  set g := (Icc 0 T).indicator f
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Icc).2 hfi
  have hc : Continuous fun t ↦ ∫ s in (0 : ℝ)..t, S (t - s) (g s) :=
    continuous_iff_continuousAt.2 fun t₀ ↦ ContinuousAt.comp (f := fun t : ℝ ↦ (t, t))
      (intervalIntegral.continuousAt_parametric_primitive_of_dominated
        (F := fun t s ↦ S (t - s) (g s)) (fun s ↦ ‖g s‖) (min 0 t₀ - 1) (max 0 t₀ + 1)
        (fun t ↦ (hSc.comp_aestronglyMeasurable (f := fun s ↦ (t - s, g s))
          ((by fun_prop : Continuous fun s ↦ t - s).aestronglyMeasurable.prodMk hg.1)).restrict)
        (.of_forall fun t ↦ ae_of_all _ fun s ↦
          ((S (t - s)).le_of_opNorm_le (hS _) _).trans_eq (one_mul _))
        hg.norm.intervalIntegrable
        (ae_of_all _ fun s ↦ (hSc.comp (f := fun t ↦ (t - s, g s)) (by fun_prop)).continuousAt)
        ⟨by linarith [min_le_left 0 t₀], by linarith [le_max_left 0 t₀]⟩
        ⟨by linarith [min_le_right 0 t₀], by linarith [le_max_right 0 t₀]⟩ (measure_singleton _))
      (by fun_prop)
  refine hc.continuousOn.congr fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  simp only [g, indicator_of_mem (show s ∈ Icc 0 T from ⟨hs.1, hs.2.trans ht.2⟩)]

end Forcing

end Duhamel.TimeDependent
