import PDEResLib.Toolkit.PDE.Continuation.ClassicalODE
import PDEResLib.Toolkit.PDE.Continuation.EnergyClosure
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Validation: a damped quadratic equation in a Hilbert space

The equation `u' = −ν u + B(u, u)` on a real Hilbert space `V`, with damping `ν > 0` and a
bounded bilinear map `B`, has a global classical solution for every datum with
`‖x‖ ≤ r / 2`, `r = ν / (2 (‖B‖ + 1))`, which satisfies `‖u t‖ ≤ ‖x‖` and
`∫₀^∞ ν ‖u‖² ≤ ‖x‖²`. Nothing here is kinetic and `V` need not be finite dimensional.

The proof only verifies the hypotheses of the continuation theorems:

* the segments are classical solution segments (`isSegmentFamily_isClassicalSegment`);
* local existence on a ball, with a lifespan independent of the datum and of the initial time,
  is Mathlib's Picard–Lindelöf theorem (`IsPicardLindelof.of_time_independent` and the library's
  `IsPicardLindelof.exists_forall_hasDerivWithinAt_Icc_mem_closedBall`): data in the ball of
  radius `r / 2` give solutions in the ball of radius `r`;
* below the radius `r` the damping dominates, `2 ⟪v, −ν v + B(v, v)⟫ ≤ −ν ‖v‖²`
  (`two_mul_inner_field_le`), so `‖u t‖² + ∫ ν ‖u‖² ≤ ‖x‖²` on every local segment
  (`integral_le_of_isClassicalSegment`).

Theorem B (`IsSegmentFamily.exists_global_of_dissipative_steps`) then gives
`exists_global_of_norm_le`.

The same equation is run through Theorem C and the energy closure of `EnergyClosure.lean` in
`exists_global_of_norm_le_of_bootstrap`: the energy identity
`‖u t‖² + ∫₀ᵗ 2ν ‖u‖² = ‖x‖² + ∫₀ᵗ 2 ⟪u, B(u, u)⟫` with the nonlinear bound
`2 ⟪v, B(v, v)⟫ ≤ ω(‖v‖²) · 2ν ‖v‖²`, `ω s = ‖B‖ / ν · √s`, gives the a priori estimate from time
`0` (`HasAprioriEstimate.of_energy_inequality`, constants `C₁ = 1`, `C₂ = 2`).
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace PDEResLib

namespace DampedQuadratic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ν : ℝ}
  {B : V →L[ℝ] V →L[ℝ] V}

/-- The vector field `v ↦ −ν v + B(v, v)`. -/
noncomputable def field (ν : ℝ) (B : V →L[ℝ] V →L[ℝ] V) (v : V) : V :=
  -ν • v + B v v

/-- The radius `ν / (2 (‖B‖ + 1))` below which the damping dominates the quadratic term. -/
noncomputable def radius (ν : ℝ) (B : V →L[ℝ] V →L[ℝ] V) : ℝ :=
  ν / (2 * (‖B‖ + 1))

/-- The radius is positive. -/
theorem radius_pos (hν : 0 < ν) : 0 < radius ν B := by
  unfold radius
  positivity

/-- Below the radius, `‖B‖ ‖v‖ ≤ ν / 2`. -/
theorem norm_mul_norm_le_of_le_radius {v : V} (hv : ‖v‖ ≤ radius ν B) : ‖B‖ * ‖v‖ ≤ ν / 2 := by
  have hB : 0 < ‖B‖ + 1 := by positivity
  calc ‖B‖ * ‖v‖ ≤ (‖B‖ + 1) * radius ν B :=
        mul_le_mul (by linarith) hv (norm_nonneg _) hB.le
    _ = ν / 2 := by
        unfold radius
        field_simp

/-- `⟪v, −ν v + B(v, v)⟫ ≤ −ν ‖v‖² + ‖B‖ ‖v‖³`. -/
theorem inner_field_le (v : V) : ⟪v, field ν B v⟫ ≤ -ν * ‖v‖ ^ 2 + ‖B‖ * ‖v‖ ^ 3 := by
  have h : ⟪v, B v v⟫ ≤ ‖B‖ * ‖v‖ ^ 3 :=
    calc ⟪v, B v v⟫ ≤ ‖v‖ * ‖B v v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖B‖ * ‖v‖ * ‖v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm₂ v v) (norm_nonneg _)
      _ = ‖B‖ * ‖v‖ ^ 3 := by ring
  simp only [field, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- Below the radius the damping dominates: `2 ⟪v, −ν v + B(v, v)⟫ ≤ −ν ‖v‖²`. -/
theorem two_mul_inner_field_le {v : V} (hv : ‖v‖ ≤ radius ν B) :
    2 * ⟪v, field ν B v⟫ ≤ -ν * ‖v‖ ^ 2 := by
  have h3 : ‖B‖ * ‖v‖ ^ 3 ≤ ν / 2 * ‖v‖ ^ 2 :=
    calc ‖B‖ * ‖v‖ ^ 3 = ‖B‖ * ‖v‖ * ‖v‖ ^ 2 := by ring
      _ ≤ ν / 2 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (norm_mul_norm_le_of_le_radius hv) (sq_nonneg _)
  linarith [inner_field_le (ν := ν) (B := B) v]

/-- The field is bounded on balls. -/
theorem norm_field_le (hν : 0 ≤ ν) {r : ℝ} {v : V} (hv : ‖v‖ ≤ r) :
    ‖field ν B v‖ ≤ ν * r + ‖B‖ * r ^ 2 := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hv
  calc ‖field ν B v‖ ≤ ‖-ν • v‖ + ‖B v v‖ := norm_add_le _ _
    _ ≤ ν * ‖v‖ + ‖B‖ * ‖v‖ * ‖v‖ := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg hν]
        exact add_le_add le_rfl (B.le_opNorm₂ v v)
    _ ≤ ν * r + ‖B‖ * r * r := by gcongr
    _ = ν * r + ‖B‖ * r ^ 2 := by ring

/-- The field is Lipschitz on balls. -/
theorem norm_field_sub_le (hν : 0 ≤ ν) {r : ℝ} {v w : V} (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖field ν B v - field ν B w‖ ≤ (ν + 2 * ‖B‖ * r) * ‖v - w‖ := by
  have hsub : field ν B v - field ν B w = -ν • (v - w) + (B (v - w) v + B w (v - w)) := by
    simp only [field, smul_sub, map_sub, sub_apply]
    abel
  rw [hsub]
  calc ‖-ν • (v - w) + (B (v - w) v + B w (v - w))‖
      ≤ ‖-ν • (v - w)‖ + (‖B (v - w) v‖ + ‖B w (v - w)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ν * ‖v - w‖ + (‖B‖ * ‖v - w‖ * ‖v‖ + ‖B‖ * ‖w‖ * ‖v - w‖) := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg hν]
        exact add_le_add le_rfl (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
    _ ≤ ν * ‖v - w‖ + (‖B‖ * ‖v - w‖ * r + ‖B‖ * r * ‖v - w‖) := by gcongr
    _ = (ν + 2 * ‖B‖ * r) * ‖v - w‖ := by ring

/-- **Uniform local existence.** There is a lifespan `h > 0` such that from every time `a` every
datum in the ball of radius `ρ` starts a classical solution on `[a, a + h]` that stays in the
ball of radius `2ρ`. -/
theorem exists_isClassicalSegment [CompleteSpace V] (hν : 0 < ν) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ h > 0, ∀ (a : ℝ) (x : V), ‖x‖ ≤ ρ → ∃ u : ℝ → V,
      IsClassicalSegment (fun _ => field ν B) a (a + h) x u (u (a + h)) ∧
        ∀ t, ‖u t‖ ≤ 2 * ρ := by
  set L : ℝ := ν * (2 * ρ) + ‖B‖ * (2 * ρ) ^ 2 with hLdef
  set K : ℝ := ν + 2 * ‖B‖ * (2 * ρ) with hKdef
  have hL : 0 ≤ L := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨ρ / (L + 1), by positivity, fun a x hx => ?_⟩
  set h := ρ / (L + 1) with hhdef
  have hh : 0 < h := by positivity
  have hPL : IsPicardLindelof (fun _ => field ν B) (tmin := a) (tmax := a + h)
      ⟨a, le_rfl, by linarith⟩ (0 : V) ⟨2 * ρ, by positivity⟩ ⟨ρ, hρ.le⟩ ⟨L, hL⟩ ⟨K, hK⟩ := by
    apply IsPicardLindelof.of_time_independent
    · intro v hv
      exact norm_field_le hν.le (mem_closedBall_zero_iff.1 hv : ‖v‖ ≤ 2 * ρ)
    · refine LipschitzOnWith.of_dist_le_mul fun v hv w hw => ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_field_sub_le hν.le (mem_closedBall_zero_iff.1 hv : ‖v‖ ≤ 2 * ρ)
        (mem_closedBall_zero_iff.1 hw : ‖w‖ ≤ 2 * ρ)
    · change L * max (a + h - a) (a - a) ≤ 2 * ρ - ρ
      rw [add_sub_cancel_left, sub_self, max_eq_left hh.le, hhdef, mul_div_assoc',
        div_le_iff₀ (by positivity)]
      nlinarith
  obtain ⟨u, hu0, hu, hball⟩ := Library.ODE.exists_forall_hasDerivWithinAt_Icc_mem_closedBall hPL (x := x)
    (mem_closedBall_zero_iff.2 hx)
  exact ⟨u, ⟨by linarith, hu0, rfl, hu⟩, fun t =>
    (mem_closedBall_zero_iff.1 (hball t) : ‖u t‖ ≤ 2 * ρ)⟩

/-- Classical segments are continuous. -/
theorem continuousOn_of_isClassicalSegment {a b : ℝ} {x y : V} {u : ℝ → V}
    (hu : IsClassicalSegment (fun _ => field ν B) a b x u y) : ContinuousOn u (Icc a b) :=
  fun t ht => (hu.2.2.2 t ht).continuousWithinAt

/-- At interior times classical segments are differentiable. -/
theorem hasDerivAt_of_isClassicalSegment {a b : ℝ} {x y : V} {u : ℝ → V}
    (hu : IsClassicalSegment (fun _ => field ν B) a b x u y) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt u (field ν B (u t)) t :=
  (hu.2.2.2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- **The energy–dissipation inequality on a local segment.** Along a classical solution that stays
below the radius, `∫ₐᵗ ν ‖u‖² ≤ ‖x‖² − ‖u t‖²`. -/
theorem integral_le_of_isClassicalSegment {a b : ℝ} {x y : V} {u : ℝ → V}
    (hu : IsClassicalSegment (fun _ => field ν B) a b x u y)
    (hR : ∀ t ∈ Icc a b, ‖u t‖ ≤ radius ν B) :
    ∀ t ∈ Icc a b, ∫ τ in a..t, ν * ‖u τ‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖u t‖ ^ 2 := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hc := (continuousOn_of_isClassicalSegment hu).mono hsub
  have key := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := fun τ => -‖u τ‖ ^ 2)
    (g' := fun τ => -(2 * ⟪u τ, field ν B (u τ)⟫)) (φ := fun τ => ν * ‖u τ‖ ^ 2) ht.1
    (hc.norm.fun_pow 2).fun_neg
    (fun τ hτ => ((hasDerivAt_of_isClassicalSegment hu
      ⟨hτ.1, hτ.2.trans_le ht.2⟩).norm_sq.neg).hasDerivWithinAt)
    ((continuousOn_const.fun_mul (hc.norm.fun_pow 2)).integrableOn_Icc)
    (fun τ hτ => by
      have := two_mul_inner_field_le (hR τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩)
      linarith)
  rw [hu.2.1] at key
  linarith

/-- **Global existence by dissipative steps (Theorem B).** For `‖x‖ ≤ r / 2`, `r` the radius,
the equation `u' = −ν u + B(u, u)`, `u 0 = x`, has a classical solution on every `[0, T]` with
`‖u t‖ ≤ ‖x‖` almost everywhere on `(0, ∞)` and `∫₀^∞ ν ‖u‖² ≤ ‖x‖²`. -/
theorem exists_global_of_norm_le [CompleteSpace V] (hν : 0 < ν) (B : V →L[ℝ] V →L[ℝ] V) {x : V}
    (hx : ‖x‖ ≤ radius ν B / 2) :
    ∃ u : ℝ → V, u 0 = x ∧
      (∀ T, ∀ t ∈ Icc 0 T, HasDerivWithinAt u (-ν • u t + B (u t) (u t)) (Icc 0 T) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), ‖u t‖ ≤ ‖x‖) ∧
      ∫⁻ t in Ioi 0, ENNReal.ofReal (ν * ‖u t‖ ^ 2) ≤ ENNReal.ofReal (‖x‖ ^ 2) := by
  set ρ := radius ν B / 2 with hρdef
  have hρ : 0 < ρ := half_pos (radius_pos hν)
  obtain ⟨h, hh, hloc⟩ := exists_isClassicalSegment (B := B) hν hρ
  have hnorm {v : V} (hv : ENNReal.ofReal (‖v‖ ^ 2) ≤ ENNReal.ofReal (ρ ^ 2)) : ‖v‖ ≤ ρ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hv)
  obtain ⟨u, hseg, hae, -, hD⟩ :=
    (isSegmentFamily_isClassicalSegment (fun _ => field ν B)).exists_global_of_dissipative_steps
      (I := univ) (E := fun v => ENNReal.ofReal (‖v‖ ^ 2)) (e := fun v => ENNReal.ofReal (‖v‖ ^ 2))
      (D := fun v => ENNReal.ofReal (ν * ‖v‖ ^ 2)) (η := ENNReal.ofReal (ρ ^ 2)) (c := 1) hh
      (fun a _ y _ hy => by
        obtain ⟨u, hu, hball⟩ := hloc a y (hnorm hy)
        have hR : ∀ t ∈ Icc a (a + h), ‖u t‖ ≤ radius ν B := fun t _ =>
          (hball t).trans (by rw [hρdef]; linarith)
        have hint := integral_le_of_isClassicalSegment hu hR
        have hc := continuousOn_const.mul ((continuousOn_of_isClassicalSegment hu).norm.pow 2)
          (f := fun _ => ν)
        have hI : IntegrableOn (fun t => ν * ‖u t‖ ^ 2) (Ioo a (a + h)) :=
          (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
        have hnn (t : ℝ) (ht : a ≤ t) : 0 ≤ ∫ τ in a..t, ν * ‖u τ‖ ^ 2 :=
          intervalIntegral.integral_nonneg ht fun τ _ => by positivity
        refine ⟨a + h, le_rfl, u, u (a + h), mem_univ _, hu, ?_, ?_, ?_⟩
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          refine ENNReal.ofReal_le_ofReal ?_
          linarith [hint t (Ioo_subset_Icc_self ht), hnn t ht.1.le]
        · exact ((hc.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo).ennreal_ofReal
        · have hlin : ∫⁻ t in Ioo a (a + h), ENNReal.ofReal (ν * ‖u t‖ ^ 2) =
              ENNReal.ofReal (∫ τ in a..a + h, ν * ‖u τ‖ ^ 2) := by
            rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
            exact (ofReal_integral_eq_lintegral_ofReal hI
              (ae_of_all _ fun t => by positivity)).symm
          rw [hlin, ENNReal.coe_one, one_mul, ← ENNReal.ofReal_add (sq_nonneg _)
            (hnn _ (by linarith))]
          refine ENNReal.ofReal_le_ofReal ?_
          linarith [hint (a + h) ⟨by linarith, le_rfl⟩])
      (mem_univ x) (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx 2))
  obtain ⟨b, hb, y, -, hseg0, -⟩ := hseg 0
  refine ⟨u, hseg0.2.1, fun T t ht => ?_, ?_, ?_⟩
  · obtain ⟨b, hT, y, -, hP, -⟩ := hseg T
    exact (hP.2.2.2 t ⟨ht.1, ht.2.trans hT⟩).mono (Icc_subset_Icc_right hT)
  · filter_upwards [hae] with t ht
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ht)
  · simpa using hD

/-! ### The same equation through the bootstrap theorem and the energy closure -/

/-- **The energy identity.** Along a classical solution,
`‖u t‖² + ∫ₐᵗ 2ν ‖u‖² = ‖x‖² + ∫ₐᵗ 2 ⟪u, B(u, u)⟫`. -/
theorem norm_sq_add_integral_eq {a b : ℝ} {x y : V} {u : ℝ → V}
    (hu : IsClassicalSegment (fun _ => field ν B) a b x u y) :
    ∀ t ∈ Icc a b, ‖u t‖ ^ 2 + ∫ τ in a..t, 2 * ν * ‖u τ‖ ^ 2 =
      ‖x‖ ^ 2 + ∫ τ in a..t, 2 * ⟪u τ, B (u τ) (u τ)⟫ := by
  intro t ht
  have hc := (continuousOn_of_isClassicalSegment hu).mono (Icc_subset_Icc_right ht.2)
  have hd : IntervalIntegrable (fun τ => 2 * ν * ‖u τ‖ ^ 2) volume a t :=
    (continuousOn_const.mul (hc.norm.pow 2)).intervalIntegrable_of_Icc ht.1
  have hn : IntervalIntegrable (fun τ => 2 * ⟪u τ, B (u τ) (u τ)⟫) volume a t :=
    (continuousOn_const.mul (hc.inner ((B.continuous.comp_continuousOn hc).clm_apply hc))
      ).intervalIntegrable_of_Icc ht.1
  have hfield (v : V) : 2 * ⟪v, field ν B v⟫ = 2 * ⟪v, B v v⟫ - 2 * ν * ‖v‖ ^ 2 := by
    simp only [field, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hc.norm.pow 2)
    (f' := fun τ => 2 * ⟪u τ, B (u τ) (u τ)⟫ - 2 * ν * ‖u τ‖ ^ 2)
    (fun τ hτ => by
      rw [← hfield]
      exact (hasDerivAt_of_isClassicalSegment hu ⟨hτ.1, hτ.2.trans_le ht.2⟩).norm_sq)
    (hn.sub hd)
  rw [intervalIntegral.integral_sub hn hd] at hFTC
  simp only [Pi.pow_apply, hu.2.1] at hFTC
  linarith

/-- The nonlinear bound `2 ⟪v, B(v, v)⟫ ≤ (‖B‖ / ν) √(‖v‖²) · 2ν ‖v‖²`. -/
theorem two_mul_inner_le (hν : 0 < ν) (v : V) :
    2 * ⟪v, B v v⟫ ≤ ‖B‖ / ν * √(‖v‖ ^ 2) * (2 * ν * ‖v‖ ^ 2) := by
  rw [Real.sqrt_sq (norm_nonneg _)]
  have h : ⟪v, B v v⟫ ≤ ‖B‖ * ‖v‖ ^ 3 :=
    calc ⟪v, B v v⟫ ≤ ‖v‖ * ‖B v v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖B‖ * ‖v‖ * ‖v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm₂ v v) (norm_nonneg _)
      _ = ‖B‖ * ‖v‖ ^ 3 := by ring
  calc 2 * ⟪v, B v v⟫ ≤ 2 * (‖B‖ * ‖v‖ ^ 3) := by linarith
    _ = ‖B‖ / ν * ‖v‖ * (2 * ν * ‖v‖ ^ 2) := by field_simp

/-- **Global existence by the bootstrap (Theorem C with the energy closure).** For
`‖x‖ ≤ r / 2`, the equation `u' = −ν u + B(u, u)`, `u 0 = x`, has a classical solution on every
`[0, T]` with `‖u t‖ ≤ ‖x‖` almost everywhere on `(0, ∞)` and `∫₀^∞ 2ν ‖u‖² ≤ 2 ‖x‖²`. -/
theorem exists_global_of_norm_le_of_bootstrap [CompleteSpace V] (hν : 0 < ν)
    (B : V →L[ℝ] V →L[ℝ] V) {x : V} (hx : ‖x‖ ≤ radius ν B / 2) :
    ∃ u : ℝ → V, u 0 = x ∧
      (∀ T, ∀ t ∈ Icc 0 T, HasDerivWithinAt u (-ν • u t + B (u t) (u t)) (Icc 0 T) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), ‖u t‖ ≤ ‖x‖) ∧
      ∫⁻ t in Ioi 0, ENNReal.ofReal (2 * ν * ‖u t‖ ^ 2) ≤ 2 * ENNReal.ofReal (‖x‖ ^ 2) := by
  set R := radius ν B with hRdef
  have hR : 0 < R := radius_pos hν
  set ρ := R / 2 with hρdef
  have hρ : 0 < ρ := half_pos hR
  have hP := isSegmentFamily_isClassicalSegment (fun _ => field ν B)
  -- the a priori estimate, from the energy identity and the energy closure
  have hest := HasAprioriEstimate.of_energy_inequality (P := IsClassicalSegment fun _ => field ν B)
    (I := univ) (E' := fun v : V => ‖v‖ ^ 2) (M₀ := fun v : V => ‖v‖ ^ 2)
    (e' := fun v : V => ‖v‖ ^ 2) (M := fun v : V => ‖v‖ ^ 2) (d := fun v => 2 * ν * ‖v‖ ^ 2)
    (n := fun v => 2 * ⟪v, B v v⟫) (ω := fun s => ‖B‖ / ν * √s) (c₁ := 1) (c₂ := 1)
    (θ := 1 / 2) (δ := R ^ 2) one_pos zero_le_one (by norm_num) (sq_nonneg _)
    (fun _ => sq_nonneg _) (fun _ => by positivity) (fun _ => by simp) (fun _ => by simp)
    (fun s t hst => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hst) (by positivity))
    (by
      rw [one_mul, Real.sqrt_sq hR.le, div_mul_eq_mul_div, div_le_iff₀ hν]
      have hB : ‖B‖ * R ≤ ν / 2 :=
        calc ‖B‖ * R ≤ (‖B‖ + 1) * R := by nlinarith
          _ = ν / 2 := by rw [hRdef]; unfold radius; field_simp
      linarith)
    (fun v => two_mul_inner_le hν v)
    (fun b x u y hb _ hu => by
      have hc := continuousOn_of_isClassicalSegment hu
      have hcd : ContinuousOn (fun t => 2 * ν * ‖u t‖ ^ 2) (Icc 0 b) :=
        continuousOn_const.fun_mul (hc.norm.fun_pow 2)
      have hcn : ContinuousOn (fun t => 2 * ⟪u t, B (u t) (u t)⟫) (Icc 0 b) :=
        continuousOn_const.fun_mul (hc.inner ((B.continuous.comp_continuousOn hc).clm_apply hc))
      refine ⟨hcd.integrableOn_Icc.mono_set Ioo_subset_Icc_self,
        hcn.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (norm_sq_add_integral_eq hu t (Ioo_subset_Icc_self ht)).le
      · have := norm_sq_add_integral_eq hu b ⟨hb.le, le_rfl⟩
        rw [hu.2.2.1] at this
        exact this.le)
  -- local existence with margin: data with `‖x‖ ≤ ρ` give segments below the radius
  obtain ⟨h, hh, hloc⟩ := exists_isClassicalSegment (B := B) hν hρ
  have hLE : HasUniformLocalExistence (fun v : V => ENNReal.ofReal (‖v‖ ^ 2))
      (fun v : V => ENNReal.ofReal (‖v‖ ^ 2)) (fun v => ENNReal.ofReal (2 * ν * ‖v‖ ^ 2))
      (IsClassicalSegment fun _ => field ν B) univ (ENNReal.ofReal (ρ ^ 2)) h
      (ENNReal.ofReal (R ^ 2)) ⊤ := by
    intro a _ y _ hy
    have hy' : ‖y‖ ≤ ρ := (pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hy)
    obtain ⟨u, hu, hball⟩ := hloc a y hy'
    have hsmall (t : ℝ) : ENNReal.ofReal (‖u t‖ ^ 2) ≤ ENNReal.ofReal (R ^ 2) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        ((hball t).trans (by rw [hρdef]; linarith)) 2)
    have hc := continuousOn_const.fun_mul ((continuousOn_of_isClassicalSegment hu).norm.fun_pow 2)
      (f := fun _ => 2 * ν)
    exact ⟨a + h, le_rfl, u, u (a + h), mem_univ _, hu, ae_of_all _ fun t => hsmall t,
      hsmall _, ((hc.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo).ennreal_ofReal,
      le_top⟩
  have hEx : ENNReal.ofReal (‖x‖ ^ 2) ≤ ENNReal.ofReal (ρ ^ 2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hC₁ : (((1 : ℝ) / 1).toNNReal : ℝ≥0∞) = 1 := by simp
  have hC₂ : (((1 : ℝ) / (1 - 1 / 2)).toNNReal : ℝ≥0∞) = 2 := by norm_num
  obtain ⟨u, hseg, hae, -, hD⟩ := hP.exists_global_of_bootstrap hh hLE hest (fun _ => le_rfl)
    (mem_univ x) hEx le_top (by rw [hC₁, one_mul]; exact hEx)
    (by
      rw [hC₁, one_mul]
      exact hEx.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hρ.le (by linarith) 2)))
    le_top
  obtain ⟨b, hb, y, -, hseg0, -⟩ := hseg 0
  refine ⟨u, hseg0.2.1, fun T t ht => ?_, ?_, ?_⟩
  · obtain ⟨b, hT, y, -, hP, -⟩ := hseg T
    exact (hP.2.2.2 t ⟨ht.1, ht.2.trans hT⟩).mono (Icc_subset_Icc_right hT)
  · filter_upwards [hae] with t ht
    rw [hC₁, one_mul, one_mul] at ht
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ht)
  · rwa [hC₂] at hD

end DampedQuadratic

end PDEResLib
