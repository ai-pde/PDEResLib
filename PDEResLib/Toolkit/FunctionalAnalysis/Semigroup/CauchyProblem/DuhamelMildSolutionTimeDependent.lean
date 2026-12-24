import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic
import PDEResLib.Toolkit.ODE.Inequalities.GronwallInequalities
import PDEResLib.Toolkit.DeclarationCompatibility
import PDEResLib.Toolkit.FunctionalAnalysis.Semigroup.DuhamelMildSolution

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

/-- **Integral Grönwall inequality (homogeneous, with constant)**: a nonnegative continuous `φ`
on `[0, T]` with `φ(t) ≤ M ∫₀ᵗ φ` vanishes identically. -/
theorem eq_zero_of_le_const_mul_integral {φ : ℝ → ℝ} {T M : ℝ} (hM : 0 ≤ M)
    (hφ : ContinuousOn φ (Icc 0 T))
    (hφ0 : ∀ t ∈ Icc 0 T, 0 ≤ φ t) (hle : ∀ t ∈ Icc 0 T, φ t ≤ M * ∫ r in (0 : ℝ)..t, φ r) :
    ∀ t ∈ Icc 0 T, φ t = 0 := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  set Φ : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, φ r with hΦ
  have hint : IntegrableOn φ (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact hφ.integrableOn_compact isCompact_Icc
  have hΦc : ContinuousOn Φ (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) hint
    rwa [uIcc_of_le hT] at this
  have hΦd : ∀ s ∈ Ioo 0 T, HasDerivAt Φ (φ s) s := by
    intro s hs
    have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2.le
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact ((hφ.mono hsub).intervalIntegrable_of_Icc hs.1.le)
    · exact (hφ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    · exact (hφ.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hs)
  have hgr := Gronwall.le_mul_exp_of_hasDerivAt_le_Icc (C := M) hΦc hΦd
    (fun s hs => hle s (Ioo_subset_Icc_self hs)) ht
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  rw [hΦ0, zero_mul] at hgr
  have h1 := hle t ht
  have h2 := hφ0 t ht
  have h3 : M * Φ t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM hgr
  exact le_antisymm (h1.trans h3) h2

/-- **Uniqueness for the Duhamel equation `u(t) = w(t) + ∫₀ᵗ S(t − r) N(r, u(r)) dr`** with
contractive propagators and a uniformly `M`-Lipschitz nonlinearity. -/
theorem eqOn_of_eq_add_integral {T M : ℝ} (hM : 0 ≤ M) (S : ℝ → X →L[ℝ] X) (hS : ∀ s, ‖S s‖ ≤ 1)
    (N : ℝ → X → X) (hN : ∀ r a b, ‖N r a - N r b‖ ≤ M * ‖a - b‖) (w : ℝ → X) {u v : ℝ → X}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hui : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun r => S (t - r) (N r (u r))) volume 0 t)
    (hvi : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun r => S (t - r) (N r (v r))) volume 0 t)
    (hu_eq : ∀ t ∈ Icc 0 T, u t = w t + ∫ r in (0 : ℝ)..t, S (t - r) (N r (u r)))
    (hv_eq : ∀ t ∈ Icc 0 T, v t = w t + ∫ r in (0 : ℝ)..t, S (t - r) (N r (v r))) :
    ∀ t ∈ Icc 0 T, u t = v t := by
  set φ : ℝ → ℝ := fun t => ‖u t - v t‖ with hφ
  have hφc : ContinuousOn φ (Icc 0 T) := (hu.sub hv).norm
  have hle : ∀ t ∈ Icc 0 T, φ t ≤ M * ∫ r in (0 : ℝ)..t, φ r := by
    intro t ht
    have hpt : ∀ r, ‖S (t - r) (N r (u r)) - S (t - r) (N r (v r))‖ ≤ M * φ r := fun r => by
      rw [← map_sub]
      calc ‖S (t - r) (N r (u r) - N r (v r))‖
          ≤ ‖S (t - r)‖ * ‖N r (u r) - N r (v r)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * (M * ‖u r - v r‖) :=
            mul_le_mul (hS _) (hN _ _ _) (norm_nonneg _) zero_le_one
        _ = M * φ r := one_mul _
    have hφi : IntervalIntegrable (fun r => M * φ r) volume 0 t :=
      ((hφc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1).const_mul M
    calc φ t = ‖(∫ r in (0 : ℝ)..t, S (t - r) (N r (u r))) -
          ∫ r in (0 : ℝ)..t, S (t - r) (N r (v r))‖ := by
          rw [hφ]; dsimp only; rw [hu_eq t ht, hv_eq t ht]; congr 1; abel
      _ = ‖∫ r in (0 : ℝ)..t, (S (t - r) (N r (u r)) - S (t - r) (N r (v r)))‖ := by
          rw [intervalIntegral.integral_sub (hui t ht) (hvi t ht)]
      _ ≤ ∫ r in (0 : ℝ)..t, ‖S (t - r) (N r (u r)) - S (t - r) (N r (v r))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ r in (0 : ℝ)..t, M * φ r :=
          intervalIntegral.integral_mono_on ht.1 ((hui t ht).sub (hvi t ht)).norm hφi
            fun r _ => hpt r
      _ = M * ∫ r in (0 : ℝ)..t, φ r := intervalIntegral.integral_const_mul _ _
  have := eq_zero_of_le_const_mul_integral hM hφc (fun t _ => norm_nonneg _) hle
  intro t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (this t ht))

/-! ## Existence: Picard iteration in `C([0,T]; X)` -/

section Existence

variable {T : ℝ}

/-- Extension of `u ∈ C([0,T]; X)` to `ℝ` by the nearest-point projection onto `[0,T]`. -/
noncomputable def extTD (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, X)) (t : ℝ) : X :=
  toolkit_unfold% (_root_.Duhamel.ext hT u t)

omit [NormedSpace ℝ X] in
/-- If `0 ≤ T`, then `extTD hT u` is continuous. -/
lemma continuous_extTD (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, X)) : Continuous (extTD hT u) :=
  _root_.Duhamel.continuous_ext hT u

omit [NormedSpace ℝ X] in
/-- If `0 ≤ T` and `t ∈ Icc 0 T`, then `extTD hT u t` equals `u ⟨t, ht⟩`. -/
lemma extTD_of_mem (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, X)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    extTD hT u t = u ⟨t, ht⟩ :=
  _root_.Duhamel.ext_of_mem hT u ht

variable {M : ℝ} (hT : 0 ≤ T) (S : ℝ → X →L[ℝ] X) (hSc : Continuous fun p : ℝ × X => S p.1 p.2)
  (N : ℝ → X → X) (hNc : Continuous fun p : ℝ × X => N p.1 p.2)
  (hN : ∀ r a b, ‖N r a - N r b‖ ≤ M * ‖a - b‖) (w : ℝ → X) (hw : ContinuousOn w (Icc 0 T))

include hSc hNc in
/-- Joint continuity of the Duhamel integrand `(t, r) ↦ S(t − r) N(r, u(r))`. -/
lemma continuous_integrand_td (u : C(Icc (0 : ℝ) T, X)) :
    Continuous fun p : ℝ × ℝ => S (p.1 - p.2) (N p.2 (extTD hT u p.2)) :=
  hSc.comp ((continuous_fst.sub continuous_snd).prodMk
    (hNc.comp (continuous_snd.prodMk ((continuous_extTD hT u).comp continuous_snd))))

/-- The Picard map `𝓕u(t) = w(t) + ∫₀ᵗ S(t − r) N(r, u(r)) dr` on `C([0,T]; X)`. -/
noncomputable def picardTD (u : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, X) :=
  ⟨fun t => w t + ∫ r in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - r) (N r (extTD hT u r)), by
    refine hw.restrict.add ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (t : Icc (0 : ℝ) T) (r : ℝ) => S ((t : ℝ) - r) (N r (extTD hT u r))) ?_
      continuous_subtype_val
    exact (continuous_integrand_td hT S hSc N hNc u).comp
      (continuous_subtype_val.prodMap continuous_id)⟩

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
  have hcu : Continuous fun r : ℝ => S ((t : ℝ) - r) (N r (extTD hT u r)) :=
    (continuous_integrand_td hT S hSc N hNc u).comp (continuous_const.prodMk continuous_id)
  have hcv : Continuous fun r : ℝ => S ((t : ℝ) - r) (N r (extTD hT v r)) :=
    (continuous_integrand_td hT S hSc N hNc v).comp (continuous_const.prodMk continuous_id)
  have hpt : ∀ r : ℝ, ‖S ((t : ℝ) - r) (N r (extTD hT u r)) - S ((t : ℝ) - r) (N r (extTD hT v r))‖
      ≤ M * ‖extTD hT u r - extTD hT v r‖ := fun r => by
    rw [← map_sub]
    calc ‖S ((t : ℝ) - r) (N r (extTD hT u r) - N r (extTD hT v r))‖
        ≤ ‖S ((t : ℝ) - r)‖ * ‖N r (extTD hT u r) - N r (extTD hT v r)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (M * ‖extTD hT u r - extTD hT v r‖) :=
          mul_le_mul (hS _) (hN _ _ _) (norm_nonneg _) zero_le_one
      _ = M * ‖extTD hT u r - extTD hT v r‖ := one_mul _
  rw [picardTD_apply, picardTD_apply, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (hcu.intervalIntegrable 0 t) (hcv.intervalIntegrable 0 t)]
  refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans ?_
  exact intervalIntegral.integral_mono_on t.2.1 ((hcu.sub hcv).norm.intervalIntegrable 0 t)
    ((((continuous_extTD hT u).sub (continuous_extTD hT v)).norm.const_mul M).intervalIntegrable 0 t)
    fun r _ => hpt r

include hS hN in
/-- **Iterated Picard estimate**: `‖𝓕ᵐu(t) − 𝓕ᵐv(t)‖ ≤ (Mt)ᵐ/m! ‖u − v‖`. -/
lemma norm_iterate_picardTD_sub_le (hM : 0 ≤ M) (u v : C(Icc (0 : ℝ) T, X)) (m : ℕ)
    (t : Icc (0 : ℝ) T) :
    ‖(picardTD hT S hSc N hNc w hw)^[m] u t - (picardTD hT S hSc N hNc w hw)^[m] v t‖ ≤
      (M * (t : ℝ)) ^ m / m.factorial * ‖u - v‖ := by
  induction m generalizing t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul]
    have := ContinuousMap.norm_coe_le_norm (u - v) t
    rwa [ContinuousMap.sub_apply] at this
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (norm_picardTD_sub_le hT S hSc N hNc hN w hw hS _ _ t).trans ?_
    have hbound : ∀ r ∈ Icc (0 : ℝ) (t : ℝ),
        M * ‖extTD hT ((picardTD hT S hSc N hNc w hw)^[m] u) r -
          extTD hT ((picardTD hT S hSc N hNc w hw)^[m] v) r‖ ≤
          M * ((M * r) ^ m / m.factorial * ‖u - v‖) := by
      intro r hr
      have hr' : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans t.2.2⟩
      rw [extTD_of_mem hT _ hr', extTD_of_mem hT _ hr']
      exact mul_le_mul_of_nonneg_left (ih ⟨r, hr'⟩) hM
    calc ∫ r in (0 : ℝ)..(t : ℝ), M * ‖extTD hT ((picardTD hT S hSc N hNc w hw)^[m] u) r -
            extTD hT ((picardTD hT S hSc N hNc w hw)^[m] v) r‖
        ≤ ∫ r in (0 : ℝ)..(t : ℝ), M * ((M * r) ^ m / m.factorial * ‖u - v‖) :=
          intervalIntegral.integral_mono_on t.2.1
            ((((continuous_extTD hT ((picardTD hT S hSc N hNc w hw)^[m] u)).sub
              (continuous_extTD hT ((picardTD hT S hSc N hNc w hw)^[m] v))).norm.const_mul
                M).intervalIntegrable 0 t)
            (Continuous.intervalIntegrable
              (by fun_prop : Continuous fun r : ℝ => M * ((M * r) ^ m / (m.factorial : ℝ) * ‖u - v‖))
              0 t)
            hbound
      _ = (M * (t : ℝ)) ^ (m + 1) / (m + 1).factorial * ‖u - v‖ := by
          have : (fun r : ℝ => M * ((M * r) ^ m / (m.factorial : ℝ) * ‖u - v‖)) =
              fun r : ℝ => r ^ m * (M ^ (m + 1) / (m.factorial : ℝ) * ‖u - v‖) := by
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
  intro t
  rw [ContinuousMap.sub_apply]
  refine (norm_iterate_picardTD_sub_le hT S hSc N hNc hN w hw hS hM u v m t).trans ?_
  have h1 : 0 ≤ M * (t : ℝ) := mul_nonneg hM t.2.1
  have h2 : M * (t : ℝ) ≤ M * T := mul_le_mul_of_nonneg_left t.2.2 hM
  gcongr

variable [CompleteSpace X]

include hS hN in
/-- The Picard map has a fixed point in `C([0,T]; X)`. -/
theorem exists_fixedPoint_picardTD (hM : 0 ≤ M) :
    ∃ u : C(Icc (0 : ℝ) T, X), picardTD hT S hSc N hNc w hw u = u := by
  set F := picardTD hT S hSc N hNc w hw with hF
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (M * T) ^ m / m.factorial < 1 :=
    ((tendsto_order.1 (FloorSemiring.tendsto_pow_div_factorial_atTop (M * T))).2 1
      one_pos).exists
  have hK0 : 0 ≤ (M * T) ^ m / m.factorial := by
    have : 0 ≤ M * T := mul_nonneg hM hT
    positivity
  set K : NNReal := ⟨(M * T) ^ m / m.factorial, hK0⟩ with hK
  have hC : ContractingWith K (F^[m]) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    · exact_mod_cast hm
    · rw [dist_eq_norm, dist_eq_norm]
      exact norm_iterate_picardTD_sub_le' hT S hSc N hNc hN w hw hS hM u v m
  haveI : Nonempty C(Icc (0 : ℝ) T, X) := ⟨0⟩
  set x := hC.fixedPoint with hx
  have hfix : Function.IsFixedPt (F^[m]) x := hC.fixedPoint_isFixedPt
  have hFx : Function.IsFixedPt (F^[m]) (F x) := by
    show F^[m] (F x) = F x
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix.eq]
  refine ⟨x, ?_⟩
  rw [hC.fixedPoint_unique hFx, ← hx]

include hT hSc hNc hN hw hS in
/-- **Existence of a mild solution** of `u(t) = w(t) + ∫₀ᵗ S(t − r) N(r, u(r)) dr` on `[0, T]`:
there is a continuous `u : ℝ → X` whose Duhamel integrand is integrable and which satisfies the
equation for every `t ∈ [0, T]`. -/
theorem exists_mildSolution_td (hM : 0 ≤ M) :
    ∃ u : ℝ → X, Continuous u ∧
      (∀ t ∈ Icc 0 T, IntervalIntegrable (fun r => S (t - r) (N r (u r))) volume 0 t) ∧
      ∀ t ∈ Icc 0 T, u t = w t + ∫ r in (0 : ℝ)..t, S (t - r) (N r (u r)) := by
  obtain ⟨x, hx⟩ := exists_fixedPoint_picardTD hT S hSc N hNc hN w hw hS hM
  refine ⟨extTD hT x, continuous_extTD hT x, fun t _ => ?_, fun t ht => ?_⟩
  · have hc : Continuous fun r : ℝ => S (t - r) (N r (extTD hT x r)) :=
      (continuous_integrand_td hT S hSc N hNc x).comp (continuous_const.prodMk continuous_id)
    exact hc.intervalIntegrable 0 t
  · rw [extTD_of_mem hT x ht]
    conv_lhs => rw [← hx]
    exact picardTD_apply hT S hSc N hNc w hw x ⟨t, ht⟩

end Existence

/-! ## The forcing term `t ↦ ∫₀ᵗ S(t − s) f(s) ds` for an integrable `f` -/

section Forcing

variable {T : ℝ} (S : ℝ → X →L[ℝ] X) (hSc : Continuous fun p : ℝ × X => S p.1 p.2)
  (hS : ∀ s, ‖S s‖ ≤ 1) {f : ℝ → X} (hfi : IntegrableOn f (Icc 0 T))

include hSc hfi in
/-- Measurability of the integrand `s ↦ S(t − s) f(s)` on `(0, t]`. -/
lemma aestronglyMeasurable_forcing_integrand {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (fun s => S (t - s) (f s)) (volume.restrict (Ioc 0 t)) := by
  have hf' : AEStronglyMeasurable f (volume.restrict (Ioc 0 t)) :=
    hfi.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)
  have hg : Continuous fun p : ℝ × X => S (t - p.1) p.2 :=
    hSc.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  exact hg.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hf')

include hSc hS hfi in
/-- Integrability of the integrand `s ↦ S(t − s) f(s)` on `[0, t]`. -/
lemma intervalIntegrable_forcing_integrand {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => S (t - s) (f s)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  refine Integrable.mono' (hfi.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))).norm
    (aestronglyMeasurable_forcing_integrand S hSc hfi ht) (ae_of_all _ fun s => ?_)
  calc ‖S (t - s) (f s)‖ ≤ ‖S (t - s)‖ * ‖f s‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖f s‖ := mul_le_mul_of_nonneg_right (hS _) (norm_nonneg _)
    _ = ‖f s‖ := one_mul _

include hSc hS hfi in
/-- **Continuity of the Duhamel forcing term**: for `f ∈ L¹(0,T; X)` and a strongly continuous
contraction family `S`, the map `t ↦ ∫₀ᵗ S(t − s) f(s) ds` is continuous on `[0, T]`
(dominated convergence with the integrable bound `‖f‖`). -/
theorem continuousOn_duhamelForcing :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, S (t - s) (f s)) (Icc 0 T) := by
  intro t₀ ht₀
  set F : ℝ → ℝ → X := fun t s => (Ioc 0 t).indicator (fun s => S (t - s) (f s)) s with hF
  have hrepr : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, S (t - s) (f s)) = ∫ s, F t s := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1, ← integral_indicator measurableSet_Ioc]
  refine ContinuousWithinAt.congr ?_ hrepr (hrepr t₀ ht₀)
  refine continuousWithinAt_of_dominated (bound := (Icc 0 T).indicator fun s => ‖f s‖) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hF]
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      (aestronglyMeasurable_forcing_integrand S hSc hfi ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun s => ?_
    by_cases hs : s ∈ Ioc 0 t
    · have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [hF]; dsimp only
      rw [indicator_of_mem hs, indicator_of_mem hs']
      calc ‖S (t - s) (f s)‖ ≤ ‖S (t - s)‖ * ‖f s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖f s‖ := mul_le_mul_of_nonneg_right (hS _) (norm_nonneg _)
        _ = ‖f s‖ := one_mul _
    · rw [hF]; dsimp only
      rw [indicator_of_notMem hs, norm_zero]
      exact indicator_nonneg (fun s _ => norm_nonneg _) s
  · exact (integrable_indicator_iff measurableSet_Icc).mpr hfi.norm
  · have hae : ∀ᵐ s : ℝ, s ≠ t₀ := by
      rw [ae_iff]
      simp only [not_not, setOf_eq_eq_singleton, Real.volume_singleton]
    filter_upwards [hae] with s hs
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · by_cases hs0 : 0 < s
      · have hev : (fun t => S (t - s) (f s)) =ᶠ[𝓝 t₀] fun t => F t s := by
          filter_upwards [lt_mem_nhds hlt] with t ht
          rw [hF]; dsimp only
          have hmem : s ∈ Ioc 0 t := ⟨hs0, ht.le⟩
          rw [indicator_of_mem hmem]
        have hc : Continuous fun t : ℝ => S (t - s) (f s) :=
          hSc.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
        exact hc.continuousAt.congr hev
      · have hev : (fun _ : ℝ => (0 : X)) =ᶠ[𝓝 t₀] fun t => F t s :=
          Eventually.of_forall fun t => by
            rw [hF]; dsimp only
            rw [indicator_of_notMem (show s ∉ Ioc 0 t from fun h => hs0 h.1)]
        exact continuousAt_const.congr hev
    · have hev : (fun _ : ℝ => (0 : X)) =ᶠ[𝓝 t₀] fun t => F t s := by
        filter_upwards [gt_mem_nhds hgt] with t ht
        rw [hF]; dsimp only
        rw [indicator_of_notMem (show s ∉ Ioc 0 t from fun h => (not_le.mpr ht) h.2)]
      exact continuousAt_const.congr hev

end Forcing

end Duhamel.TimeDependent

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  Duhamel.TimeDependent.extTD.eq_1
