import PDEResLib.KineticTheory.Transport.AveragingLemma.WholeSpace
import PDEResLib.KineticTheory.Transport.LinearCauchy.WeakSolution
import PDEResLib.Toolkit.Calculus.Cutoffs.ConcentricBallCutoff

/-!
# Weak solutions of free transport as whole-space Bouchut inputs

`LinearCauchy.IsWeakSolution` describes a real solution `f(t, x, v)` of
`∂ₜ f + v·∇ₓ f = S` on `(0, T)`, tested against compactly supported smooth functions. Bouchut's
whole-space estimate (`wholeSpaceSpatialEnergy_le_of_weakTransport`) is stated for complex
`L²_{t,x}(L²_v)` functions on all of time-space, tested against Schwartz functions.

A smooth time cutoff `θ` supported in `(0, T)` connects the two. If `f` and `S` are square
integrable on `(0, T) × ℝᵈ × ℝᵈ`, then `θ f` solves `∂ₜ(θ f) + v·∇ₓ(θ f) = θ S + θ' f` on all of
time-space, and the initial datum does not enter.

## Main definitions

* `toTimeSpaceLp u`: a function of `(t, x, v)` as an element of `L²_{t,x}(L²_v)`, through
  `timeSpaceEquiv` and `TimeDependent.lpUncurry` (zero if it is not square integrable).

## Main results

* `isWeakWholeSpaceTransport_of_isWeakSolution`: the bridge.
* `wholeSpaceSpatialEnergy_le_of_isWeakSolution`: Bouchut's estimate for `θ f`.

## Implementation notes

The weak formulation only allows compactly supported test functions. The products
`θ(t) χ(t, x) φ(v)` of Schwartz functions are reached by the cutoffs `ζ_R(x) ζ_R(v)` of
`PDEResLib.exists_cutoff_ball` and dominated convergence; the transport derivative of the cutoff
is `O(|v| / R)`.
-/

open MeasureTheory Set Filter PDEResLib KineticTheory.LinearCauchy
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv

noncomputable section

namespace KineticTheory.AveragingLemma

variable {d : ℕ} {T : ℝ} {f S : ℝ → Vel d × Vel d → ℝ} {f₀ : Vel d × Vel d → ℝ}

set_option hygiene false in
/-- Local notation for `(volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (Vel d × Vel
d))`. -/
local notation "μT" => (volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (Vel d × Vel d))

/-! ### Transport adjoint of a cut-off test function -/

/-- The transport adjoint of `ζ(x) ζ(v) ψ(t, x, v)`. -/
private theorem transportAdjoint_cutoff_mul {ζ : Vel d → ℝ} {ψ : ℝ × (Vel d × Vel d) → ℝ}
    (hζ : Differentiable ℝ ζ) (hψ : Differentiable ℝ ψ) (q : ℝ × (Vel d × Vel d)) :
    transportAdjoint (fun q : ℝ × (Vel d × Vel d) ↦ ζ q.2.1 * ζ q.2.2 * ψ q) q =
      ζ q.2.1 * ζ q.2.2 * transportAdjoint ψ q - fderiv ℝ ζ q.2.1 q.2.2 * ζ q.2.2 * ψ q := by
  have hζd : ∀ y, HasFDerivAt ζ (fderiv ℝ ζ y) y := fun y ↦
    (hζ y).hasFDerivAt
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ q) q := (hψ q).hasFDerivAt
  have hx : HasFDerivAt (fun q : ℝ × (Vel d × Vel d) ↦ ζ q.2.1)
      ((fderiv ℝ ζ q.2.1).comp ((ContinuousLinearMap.fst ℝ (Vel d) (Vel d)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Vel d × Vel d)))) q :=
    (hζd q.2.1).comp q (hasFDerivAt_snd.fst)
  have hv : HasFDerivAt (fun q : ℝ × (Vel d × Vel d) ↦ ζ q.2.2)
      ((fderiv ℝ ζ q.2.2).comp ((ContinuousLinearMap.snd ℝ (Vel d) (Vel d)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Vel d × Vel d)))) q :=
    (hζd q.2.2).comp q (hasFDerivAt_snd.snd)
  have H : HasFDerivAt (fun q : ℝ × (Vel d × Vel d) ↦ ζ q.2.1 * ζ q.2.2 * ψ q) _ q :=
    (hx.mul hv).mul hψd
  rw [transportAdjoint_eq_fderiv H.differentiableAt,
    transportAdjoint_eq_fderiv hψd.differentiableAt, H.fderiv]
  simp
  ring

/-! ### Test functions without compact support -/

/-- The weak formulation of free transport extends from compactly supported test functions to
smooth `ψ` supported in `(0, T)` in time with `ψ`, `|v| ψ` and the transport adjoint of `ψ` square
integrable, when `f` and `S` are square integrable on `(0, T) × ℝᵈ × ℝᵈ`. -/
private theorem integral_transportAdjoint_eq
    (hsol : IsWeakSolution volume (fun _ _ _ ↦ 0) S f₀ f T)
    (hf : MemLp (fun q : ℝ × (Vel d × Vel d) ↦ f q.1 q.2) 2 μT)
    (hS : MemLp (fun q : ℝ × (Vel d × Vel d) ↦ S q.1 q.2) 2 μT)
    {ψ : ℝ × (Vel d × Vel d) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψT : ∀ q, ψ q ≠ 0 → q.1 ∈ Ioo 0 T)
    (h₁ : MemLp ψ 2 μT) (h₂ : MemLp (fun q ↦ ‖q.2.2‖ * ψ q) 2 μT)
    (h₃ : MemLp (transportAdjoint ψ) 2 μT) :
    ∫ q, f q.1 q.2 * transportAdjoint ψ q ∂μT = ∫ q, S q.1 q.2 * ψ q ∂μT := by
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cutoff_ball (E := Vel d)
  choose ζ hζs hζc hζsupp hζone hζI hζD using fun n : ℕ ↦
    hcut (0 : Vel d) (ρ := (n : ℝ) + 1) (r := 2 * ((n : ℝ) + 1)) (by positivity) (by linarith)
  set ψn : ℕ → ℝ × (Vel d × Vel d) → ℝ := fun n q ↦ ζ n q.2.1 * ζ n q.2.2 * ψ q with hψn
  have hψnψ (n : ℕ) (q : ℝ × (Vel d × Vel d)) : ‖ψn n q‖ ≤ ‖ψ q‖ := by
    simp only [ψn, norm_mul]
    have h1 := hζI n q.2.1
    have h2 := hζI n q.2.2
    rw [Real.norm_of_nonneg h1.1, Real.norm_of_nonneg h2.1]
    calc ζ n q.2.1 * ζ n q.2.2 * ‖ψ q‖ ≤ 1 * 1 * ‖ψ q‖ := by
          gcongr <;> linarith [h1.1, h1.2, h2.1, h2.2]
      _ = ‖ψ q‖ := by ring
  have hζx (n : ℕ) {y : Vel d} (hy : ζ n y ≠ 0) :
      y ∈ Metric.closedBall (0 : Vel d) (2 * ((n : ℝ) + 1)) :=
    Metric.ball_subset_closedBall (hζsupp n (subset_tsupport _ hy))
  have htest (n : ℕ) : IsTimeTestFunction (Set.Iio T) (ψn n) := by
    refine ⟨((hζs n).comp (contDiff_fst.comp contDiff_snd)).mul
      ((hζs n).comp (contDiff_snd.comp contDiff_snd)) |>.mul hψ, ?_, fun q hq ↦ ?_⟩
    · refine HasCompactSupport.intro ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
        ((isCompact_closedBall (0 : Vel d) (2 * ((n : ℝ) + 1))).prod
          (isCompact_closedBall (0 : Vel d) (2 * ((n : ℝ) + 1))))) fun q hq ↦ ?_
      by_contra h
      simp only [ψn, mul_ne_zero_iff] at h
      exact hq ⟨Ioo_subset_Icc_self (hψT q h.2), hζx n h.1.1, hζx n h.1.2⟩
    · simp only [ψn, mul_ne_zero_iff] at hq
      exact (hψT q hq.2).2
  have hψnT (n : ℕ) (q : ℝ × (Vel d × Vel d)) (hq : ψn n q ≠ 0) : q.1 ∈ Ioo 0 T := by
    simp only [ψn, mul_ne_zero_iff] at hq
    exact hψT q hq.2
  -- the weak formulation for the cut-off test functions
  have hn (n : ℕ) : ∫ q, f q.1 q.2 * transportAdjoint (ψn n) q ∂μT =
      ∫ q, S q.1 q.2 * ψn n q ∂μT := by
    obtain ⟨hint, heq⟩ := hsol (ψn n) (htest n)
    have h0 (p : Vel d × Vel d) : ψn n (0, p) = 0 := by
      by_contra h
      exact lt_irrefl _ (hψnT n _ h).1
    simp only [formalAdjoint, sub_zero, h0, mul_zero, integral_zero, zero_add] at heq hint
    have hS' : Integrable (fun q : ℝ × (Vel d × Vel d) ↦ S q.1 q.2 * ψn n q) μT :=
      hS.integrable_mul (h₁.of_le ((htest n).1.continuous.aestronglyMeasurable)
        (ae_of_all _ (hψnψ n)))
    rw [integral_prod _ hint, integral_prod _ hS']
    exact heq
  -- pointwise, the cut-off test functions agree with `ψ` for large `n`
  have hev (q : ℝ × (Vel d × Vel d)) : ∀ᶠ n : ℕ in atTop,
      ψn n q = ψ q ∧ transportAdjoint (ψn n) q = transportAdjoint ψ q := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max ‖q.2.1‖ ‖q.2.2‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hb (y : Vel d) (hy : ‖y‖ < (n : ℝ) + 1) : y ∈ Metric.ball (0 : Vel d) ((n : ℝ) + 1) := by
      simpa using hy
    have hx : ‖q.2.1‖ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith [le_max_left ‖q.2.1‖ ‖q.2.2‖]
    have hv : ‖q.2.2‖ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith [le_max_right ‖q.2.1‖ ‖q.2.2‖]
    have hD : fderiv ℝ (ζ n) q.2.1 = 0 := by
      have hloc : ζ n =ᶠ[𝓝 q.2.1] fun _ ↦ 1 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hb _ hx)) (hζone n)
      rw [hloc.fderiv_eq, fderiv_const_apply]
    refine ⟨by simp [ψn, hζone n _ (hb _ hx), hζone n _ (hb _ hv)], ?_⟩
    rw [transportAdjoint_cutoff_mul ((hζs n).differentiable (by simp))
      (hψ.differentiable (by simp))]
    simp [hζone n _ (hb _ hx), hζone n _ (hb _ hv), hD]
  -- dominated convergence on both sides
  have hlhs : Tendsto (fun n ↦ ∫ q, f q.1 q.2 * transportAdjoint (ψn n) q ∂μT) atTop
      (𝓝 (∫ q, f q.1 q.2 * transportAdjoint ψ q ∂μT)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun q ↦ ‖f q.1 q.2 * transportAdjoint ψ q‖ + C₀ * ‖f q.1 q.2 * (‖q.2.2‖ * ψ q)‖)
      (fun n ↦ hf.aestronglyMeasurable.mul
        (continuous_transportAdjoint (htest n)).aestronglyMeasurable)
      ((hf.integrable_mul h₃).norm.add ((hf.integrable_mul h₂).norm.const_mul C₀))
      (fun n ↦ ae_of_all _ fun q ↦ ?_) (ae_of_all _ fun q ↦ ?_)
    · rw [transportAdjoint_cutoff_mul ((hζs n).differentiable (by simp))
        (hψ.differentiable (by simp)), norm_mul]
      have hI1 := hζI n q.2.1
      have hI2 := hζI n q.2.2
      have hD : ‖fderiv ℝ (ζ n) q.2.1 q.2.2‖ ≤ C₀ * ‖q.2.2‖ := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        gcongr
        refine (hζD n q.2.1).trans ?_
        rw [show 2 * ((n : ℝ) + 1) - ((n : ℝ) + 1) = (n : ℝ) + 1 by ring]
        exact div_le_self hC₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have ha : ‖ζ n q.2.1 * ζ n q.2.2 * transportAdjoint ψ q‖ ≤ ‖transportAdjoint ψ q‖ := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg hI1.1, Real.norm_of_nonneg hI2.1]
        exact mul_le_of_le_one_left (norm_nonneg _)
          ((mul_le_of_le_one_left hI2.1 hI1.2).trans hI2.2)
      have hb : ‖fderiv ℝ (ζ n) q.2.1 q.2.2 * ζ n q.2.2 * ψ q‖ ≤ C₀ * ‖q.2.2‖ * ‖ψ q‖ := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg hI2.1]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right (norm_nonneg _) hI2.2).trans hD) (norm_nonneg _)
      calc ‖f q.1 q.2‖ * ‖ζ n q.2.1 * ζ n q.2.2 * transportAdjoint ψ q -
            fderiv ℝ (ζ n) q.2.1 q.2.2 * ζ n q.2.2 * ψ q‖
          ≤ ‖f q.1 q.2‖ * (‖transportAdjoint ψ q‖ + C₀ * ‖q.2.2‖ * ‖ψ q‖) := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add ha hb)
        _ = _ := by simp only [norm_mul, norm_norm]; ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev q] with n hn
      rw [hn.2]
  have hrhs : Tendsto (fun n ↦ ∫ q, S q.1 q.2 * ψn n q ∂μT) atTop
      (𝓝 (∫ q, S q.1 q.2 * ψ q ∂μT)) := by
    refine tendsto_integral_of_dominated_convergence (fun q ↦ ‖S q.1 q.2 * ψ q‖)
      (fun n ↦ hS.aestronglyMeasurable.mul (htest n).1.continuous.aestronglyMeasurable)
      (hS.integrable_mul h₁).norm (fun n ↦ ae_of_all _ fun q ↦ ?_) (ae_of_all _ fun q ↦ ?_)
    · exact (norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (hψnψ n q)
        (norm_nonneg _)).trans_eq (norm_mul _ _).symm)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev q] with n hn
      rw [hn.1]
  exact tendsto_nhds_unique (Tendsto.congr hn hlhs) hrhs

/-! ### Time-space coordinates -/

/-- The space of square-integrable functions `Lp ℂ 2 (volume : Measure (Vel d))`. -/
local notation "L²ᵥ" => Lp ℂ 2 (volume : Measure (Vel d))

/-- The space of square-integrable functions `Lp L²ᵥ 2 (volume : Measure (TimeSpace d))`. -/
local notation "L²ₜₓ" => Lp L²ᵥ 2 (volume : Measure (TimeSpace d))

/-- `(z, v) ↦ (t, x, v)`, where `z = timeSpaceEquiv (t, x)`. -/
private def timeSpaceVelEquiv : TimeSpace d × Vel d ≃ᵐ ℝ × (Vel d × Vel d) :=
  ((timeSpaceEquiv (d := d)).symm.toHomeomorph.toMeasurableEquiv.prodCongr
    (MeasurableEquiv.refl (Vel d))).trans MeasurableEquiv.prodAssoc

/-- `timeSpaceVelEquiv q` equals `((timeSpaceEquiv.symm q.1).1, ((timeSpaceEquiv.symm q.1).2,
q.2))`. -/
private theorem timeSpaceVelEquiv_apply (q : TimeSpace d × Vel d) :
    timeSpaceVelEquiv q = ((timeSpaceEquiv.symm q.1).1, ((timeSpaceEquiv.symm q.1).2, q.2)) :=
  rfl

/-- `timeSpaceVelEquiv (d := d)` preserves volume. -/
private theorem measurePreserving_timeSpaceVelEquiv :
    MeasurePreserving (timeSpaceVelEquiv (d := d)) :=
  (measurePreserving_prodAssoc volume volume volume).comp
    (measurePreserving_timeSpaceEquiv_symm.prod (MeasurePreserving.id volume))

/-- `(volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (Vel d × Vel d))` is bounded above
by `volume`. -/
private theorem restrict_le_volume :
    ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (Vel d × Vel d))) ≤ volume := by
  rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
  exact Measure.restrict_le_self

/-- `(volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (Vel d × Vel d))` equals
`volume.restrict (Ioo 0 T ×ˢ univ)`. -/
private theorem restrict_eq_volume_restrict :
    ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (Vel d × Vel d))) =
      volume.restrict (Ioo 0 T ×ˢ univ) := by
  rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]

/-- A function on `ℝ × ℝᵈ × ℝᵈ` is square integrable on `(0, T) × ℝᵈ × ℝᵈ` if its expression in
time-space coordinates is square integrable. -/
private theorem memLp_restrict_of_comp {E : Type*} [NormedAddCommGroup E]
    {X : ℝ × (Vel d × Vel d) → E} (h : MemLp (fun q ↦ X (timeSpaceVelEquiv q)) 2) :
    MemLp X 2 μT := by
  have h' := h.comp_measurePreserving measurePreserving_timeSpaceVelEquiv.symm
  simp only [Function.comp_def, MeasurableEquiv.apply_symm_apply] at h'
  exact h'.mono_measure restrict_le_volume

/-- A function vanishing for `t ∉ (0, T)` and square integrable on `(0, T) × ℝᵈ × ℝᵈ` is square
integrable on all of `ℝ × ℝᵈ × ℝᵈ`. -/
private theorem memLp_of_restrict {X : ℝ × (Vel d × Vel d) → ℂ} (h : MemLp X 2 μT)
    (hX : ∀ q, q.1 ∉ Ioo 0 T → X q = 0) : MemLp X 2 := by
  have hind : (Ioo 0 T ×ˢ univ).indicator X = X := by
    funext q
    by_cases hq : q.1 ∈ Ioo 0 T
    · exact indicator_of_mem (mk_mem_prod hq (mem_univ _)) X
    · rw [indicator_of_notMem (s := Ioo 0 T ×ˢ univ) (fun h ↦ hq h.1), hX q hq]
  rw [← hind, memLp_indicator_iff_restrict
    (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet,
    ← restrict_eq_volume_restrict]
  exact h

/-- An integrand vanishing for `t ∉ (0, T)` has the same integral on `(0, T) × ℝᵈ × ℝᵈ`. -/
private theorem integral_restrict_of_vanish {X : ℝ × (Vel d × Vel d) → ℂ}
    (hX : ∀ q, q.1 ∉ Ioo 0 T → X q = 0) : ∫ q, X q ∂μT = ∫ q, X q := by
  rw [restrict_eq_volume_restrict]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ hX q fun h ↦ hq ⟨h, trivial⟩

open Classical in
/-- A function of `(t, x, v)` as an element of `L²_{t,x}(L²_v)`: it is written in the coordinates
`(timeSpaceEquiv (t, x), v)` and curried by `TimeDependent.lpUncurry`. It is `0` when the function
is not square integrable. -/
def toTimeSpaceLp (u : ℝ × (Vel d × Vel d) → ℂ) : L²ₜₓ :=
  if h : MemLp (fun q : TimeSpace d × Vel d ↦
      u ((timeSpaceEquiv.symm q.1).1, ((timeSpaceEquiv.symm q.1).2, q.2))) 2 then
    (TimeDependent.lpUncurry ℂ (p := 2) ENNReal.ofNat_ne_top).symm (h.toLp _)
  else 0

/-! ### The time cutoff -/

/-- If `∀ t, θ t ≠ 0 → t ∈ Ioo 0 T` and `t` lies outside `Ioo 0 T`, then `θ t` vanishes. -/
private theorem eq_zero_of_notMem_Ioo {θ : ℝ → ℝ} (hθT : ∀ t, θ t ≠ 0 → t ∈ Ioo 0 T) {t : ℝ}
    (ht : t ∉ Ioo 0 T) : θ t = 0 :=
  by_contra fun h ↦ ht (hθT t h)

/-- Assume `θ` is differentiable, `∀ t, θ t ≠ 0 → t ∈ Ioo 0 T`, and `t` lies outside `Ioo 0 T`. Then
the derivative of `θ` at `t` vanishes. -/
private theorem deriv_eq_zero_of_notMem_Ioo {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ)
    (hθT : ∀ t, θ t ≠ 0 → t ∈ Ioo 0 T) {t : ℝ} (ht : t ∉ Ioo 0 T) : deriv θ t = 0 := by
  have hd : HasDerivAt θ (deriv θ t) t := (hθ t).hasDerivAt
  rcases le_or_gt t 0 with h0 | h0
  · have hz : ∀ s ∈ Iio t, θ s = 0 := fun s hs ↦
      eq_zero_of_notMem_Ioo hθT fun h ↦ by linarith [h.1, (mem_Iio.1 hs)]
    have h1 : HasDerivWithinAt θ 0 (Iio t) t :=
      (hasDerivWithinAt_const t (Iio t) (0 : ℝ)).congr hz (eq_zero_of_notMem_Ioo hθT ht)
    exact (uniqueDiffWithinAt_Iio t).eq_deriv _ hd.hasDerivWithinAt h1
  · have hT : T ≤ t := by
      by_contra h
      exact ht ⟨h0, lt_of_not_ge h⟩
    have hz : ∀ s ∈ Ioi t, θ s = 0 := fun s hs ↦
      eq_zero_of_notMem_Ioo hθT fun h ↦ by linarith [h.2, (mem_Ioi.1 hs)]
    have h1 : HasDerivWithinAt θ 0 (Ioi t) t :=
      (hasDerivWithinAt_const t (Ioi t) (0 : ℝ)).congr hz (eq_zero_of_notMem_Ioo hθT ht)
    exact (uniqueDiffWithinAt_Ioi t).eq_deriv _ hd.hasDerivWithinAt h1

/-- If `g` is continuous and `∀ t, t ∉ Ioo 0 T → g t = 0`, then there exists `C` such that for
every `t`, the norm of `g t` is bounded above by `C`. -/
private theorem exists_bound_of_vanish {g : ℝ → ℝ} (hg : Continuous g)
    (hgT : ∀ t, t ∉ Ioo 0 T → g t = 0) : ∃ C, ∀ t, ‖g t‖ ≤ C :=
  hg.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_Icc (a := 0) (b := T))
    fun t ht ↦ hgT t fun h ↦ ht (Ioo_subset_Icc_self h))

/-! ### The tensor test functions -/

/-- The weights `(1, v)` of the transport derivative `∂ₜ + v·∇ₓ` in time-space coordinates. -/
private def velocityWeight (i : Option (Fin d)) (v : Vel d) : ℂ :=
  Option.elim i 1 fun j ↦ (v j : ℂ)

/-- The map `fun v ↦ velocityWeight i v * φ v` belongs to $L^2$. -/
private theorem memLp_velocityWeight_mul (φ : 𝓢(Vel d, ℂ)) (i : Option (Fin d)) :
    MemLp (fun v ↦ velocityWeight i v * φ v) 2 := by
  cases i with
  | none => simpa [velocityWeight] using φ.memLp 2 two_ne_zero
  | some j =>
    have hfun : (fun v ↦ velocityWeight (some j) v * φ v) =
        ⇑(SchwartzMap.smulLeftCLM ℂ (fun v : Vel d ↦ (v j : ℂ)) φ) := by
      funext v
      simp [velocityWeight,
        SchwartzMap.smulLeftCLM_apply_apply (TemperedConstCoeff.hasTemperateGrowth_coord _)]
    rw [hfun]
    exact SchwartzMap.memLp _ 2 two_ne_zero volume

/-- `|v| |φ(v)|` is square integrable for a Schwartz function `φ`. -/
private theorem memLp_norm_mul_norm (φ : 𝓢(Vel d, ℂ)) : MemLp (fun v ↦ ‖v‖ * ‖φ v‖) 2 := by
  obtain ⟨C, -, hC⟩ := φ.decay 1 0
  have hb (v : Vel d) : ‖v‖ * ‖φ v‖ ≤ C := by simpa using hC v
  have hm : AEStronglyMeasurable (fun v : Vel d ↦ ‖v‖ * ‖φ v‖) :=
    (continuous_norm.mul φ.continuous.norm).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  refine ((φ.integrable_pow_mul volume 1).const_mul C).mono'
    (hm.norm.pow 2) (ae_of_all _ fun v ↦ ?_)
  have h0 : 0 ≤ ‖v‖ * ‖φ v‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h0, pow_one]
  nlinarith [hb v]

/-- The transport derivative `∂ₜχ + v·∇ₓχ` in time-space coordinates. -/
private theorem fderiv_timeSpaceEquiv_one (χ : 𝓢(TimeSpace d, ℂ)) (z : TimeSpace d)
    (v : Vel d) : fderiv ℝ χ z (timeSpaceEquiv (1, v)) =
      ∑ i, fderiv ℝ χ z (EuclideanSpace.single i 1) * velocityWeight i v := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Option (Fin d)) ℝ).sum_repr (timeSpaceEquiv (1, v))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  cases i <;> simp [velocityWeight, mul_comm]

/-- The product `θ(t) χ(t, x) φ(v)`, in the coordinates `(t, x, v)`. -/
private def tensorTest (θ : ℝ → ℝ) (χ : 𝓢(TimeSpace d, ℂ)) (φ : 𝓢(Vel d, ℂ))
    (p : ℝ × (Vel d × Vel d)) : ℂ :=
  (θ p.1 : ℂ) * χ (timeSpaceEquiv (p.1, p.2.1)) * φ p.2.2

/-- The transport derivative of `tensorTest`, `(∂ₜ + v·∇ₓ)(θ χ φ)`. -/
private def tensorTestDeriv (θ : ℝ → ℝ) (χ : 𝓢(TimeSpace d, ℂ)) (φ : 𝓢(Vel d, ℂ))
    (p : ℝ × (Vel d × Vel d)) : ℂ :=
  (((deriv θ p.1 : ℝ) : ℂ) * χ (timeSpaceEquiv (p.1, p.2.1)) +
    θ p.1 * fderiv ℝ χ (timeSpaceEquiv (p.1, p.2.1)) (timeSpaceEquiv (1, p.2.2))) * φ p.2.2

variable {θ : ℝ → ℝ} {χ : 𝓢(TimeSpace d, ℂ)} {φ : 𝓢(Vel d, ℂ)}

/-- If `θ` is differentiable, then the Fréchet derivative of `tensorTest θ χ φ` at `p` is `fderiv ℝ
(tensorTest θ χ φ) p` and `fderiv ℝ (tensorTest θ χ φ) p (1, (p.2.2, 0))` equals `tensorTestDeriv
θ χ φ p`. -/
private theorem hasFDerivAt_tensorTest (hθ : Differentiable ℝ θ) (p : ℝ × (Vel d × Vel d)) :
    HasFDerivAt (tensorTest θ χ φ) (fderiv ℝ (tensorTest θ χ φ) p) p ∧
      fderiv ℝ (tensorTest θ χ φ) p (1, (p.2.2, 0)) = tensorTestDeriv θ χ φ p := by
  have h1 : HasFDerivAt (fun p : ℝ × (Vel d × Vel d) ↦ (θ p.1 : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ θ p.1).comp
        (ContinuousLinearMap.fst ℝ ℝ (Vel d × Vel d)))) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p
      (((hθ p.1).hasFDerivAt).comp p hasFDerivAt_fst)
  have h2 := (χ.differentiableAt.hasFDerivAt).comp p
    (timeSpaceEquiv.hasFDerivAt.comp p (hasFDerivAt_fst.prodMk hasFDerivAt_snd.fst))
  have h3 : HasFDerivAt (fun p : ℝ × (Vel d × Vel d) ↦ φ p.2.2)
      ((fderiv ℝ φ p.2.2).comp ((ContinuousLinearMap.snd ℝ (Vel d) (Vel d)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Vel d × Vel d)))) p :=
    (φ.differentiableAt.hasFDerivAt).comp p hasFDerivAt_snd.snd
  have H : HasFDerivAt (tensorTest θ χ φ) _ p := (h1.mul h2).mul h3
  refine ⟨H.differentiableAt.hasFDerivAt, ?_⟩
  rw [H.fderiv]
  simp [tensorTestDeriv]
  ring

/-- If `θ` is smooth, then `tensorTest θ χ φ` is smooth. -/
private theorem contDiff_tensorTest (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (tensorTest θ χ φ) := by
  have h₁ : ContDiff ℝ ∞ (fun p : ℝ × (Vel d × Vel d) ↦ (θ p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hθ.comp contDiff_fst)
  have hp : ContDiff ℝ ∞ (fun p : ℝ × (Vel d × Vel d) ↦ (p.1, p.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have h₂ : ContDiff ℝ ∞ (fun p : ℝ × (Vel d × Vel d) ↦ χ (timeSpaceEquiv (p.1, p.2.1))) :=
    (χ.smooth ⊤).comp ((timeSpaceEquiv (d := d)).contDiff.comp hp)
  have h₃ : ContDiff ℝ ∞ (fun p : ℝ × (Vel d × Vel d) ↦ φ p.2.2) :=
    (φ.smooth ⊤).comp (contDiff_snd.comp contDiff_snd)
  exact (h₁.mul h₂).mul h₃

/-- If `θ` is differentiable, then `transportAdjoint (fun p ↦ (tensorTest θ χ φ p).re) p` equals
`(-tensorTestDeriv θ χ φ p).re`. -/
private theorem transportAdjoint_re_tensorTest (hθ : Differentiable ℝ θ) (p : ℝ × (Vel d × Vel d)) :
    transportAdjoint (fun p ↦ (tensorTest θ χ φ p).re) p = (-tensorTestDeriv θ χ φ p).re := by
  obtain ⟨H, hD⟩ := hasFDerivAt_tensorTest (χ := χ) (φ := φ) hθ p
  have Hre : HasFDerivAt (fun p ↦ (tensorTest θ χ φ p).re) _ p :=
    Complex.reCLM.hasFDerivAt.comp p H
  rw [transportAdjoint_eq_fderiv Hre.differentiableAt, Hre.fderiv]
  simp [hD]

/-- If `θ` is differentiable, then `transportAdjoint (fun p ↦ (tensorTest θ χ φ p).im) p` equals
`(-tensorTestDeriv θ χ φ p).im`. -/
private theorem transportAdjoint_im_tensorTest (hθ : Differentiable ℝ θ) (p : ℝ × (Vel d × Vel d)) :
    transportAdjoint (fun p ↦ (tensorTest θ χ φ p).im) p = (-tensorTestDeriv θ χ φ p).im := by
  obtain ⟨H, hD⟩ := hasFDerivAt_tensorTest (χ := χ) (φ := φ) hθ p
  have Him : HasFDerivAt (fun p ↦ (tensorTest θ χ φ p).im) _ p :=
    Complex.imCLM.hasFDerivAt.comp p H
  rw [transportAdjoint_eq_fderiv Him.differentiableAt, Him.fderiv]
  simp [hD]

/-! ### Square integrability of the tensor test functions -/

/-- `(timeSpaceVelEquiv q).1` equals `q.1 none`. -/
private theorem timeSpaceVelEquiv_fst (q : TimeSpace d × Vel d) :
    (timeSpaceVelEquiv q).1 = q.1 none :=
  rfl

/-- `(timeSpaceVelEquiv q).2.2` equals `q.2`. -/
private theorem timeSpaceVelEquiv_snd_snd (q : TimeSpace d × Vel d) :
    (timeSpaceVelEquiv q).2.2 = q.2 :=
  rfl

/-- `timeSpaceEquiv ((timeSpaceVelEquiv q).1, (timeSpaceVelEquiv q).2.1)` equals `q.1`. -/
private theorem timeSpaceEquiv_timeSpaceVelEquiv (q : TimeSpace d × Vel d) :
    timeSpaceEquiv ((timeSpaceVelEquiv q).1, (timeSpaceVelEquiv q).2.1) = q.1 := by
  simp [timeSpaceVelEquiv_apply]

/-- `g(t) ξ(t, x)` is square integrable for `ξ` Schwartz and `g` continuous, vanishing outside
`(0, T)`. -/
private theorem memLp_ofReal_mul {g : ℝ → ℝ} (hg : Continuous g)
    (hgT : ∀ t, t ∉ Ioo 0 T → g t = 0) (ξ : 𝓢(TimeSpace d, ℂ)) :
    MemLp (fun z : TimeSpace d ↦ (g (z none) : ℂ) * ξ z) 2 := by
  obtain ⟨C, hC⟩ := exists_bound_of_vanish hg hgT
  refine (ξ.memLp 2 two_ne_zero).of_le_mul (c := C) ((Complex.continuous_ofReal.comp
    (hg.comp (EuclideanSpace.proj none).continuous)).aestronglyMeasurable.mul
      ξ.continuous.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

/-- If `θ` is continuous and `∀ t, θ t ≠ 0 → t ∈ Ioo 0 T`, then `tensorTest θ χ φ` belongs to $L^2$
with respect to `μT`. -/
private theorem memLp_tensorTest (hθ : Continuous θ) (hθT : ∀ t, θ t ≠ 0 → t ∈ Ioo 0 T) :
    MemLp (tensorTest θ χ φ) 2 μT := by
  refine memLp_restrict_of_comp ?_
  have h := (memLp_ofReal_mul hθ (fun t ht ↦ eq_zero_of_notMem_Ioo hθT ht) χ).mul_prod
    ENNReal.ofNat_ne_top (φ.memLp 2 two_ne_zero)
  refine (show (fun q : TimeSpace d × Vel d ↦ tensorTest θ χ φ (timeSpaceVelEquiv q)) =
      fun q ↦ (θ (q.1 none) : ℂ) * χ q.1 * φ q.2 from funext fun q ↦ ?_) ▸ h
  rw [tensorTest, timeSpaceEquiv_timeSpaceVelEquiv]
  rfl

/-- If `θ` is continuous and `∀ t, θ t ≠ 0 → t ∈ Ioo 0 T`, then the map `fun p ↦ ‖p.2.2‖ *
‖tensorTest θ χ φ p‖` belongs to $L^2$ with respect to `μT`. -/
private theorem memLp_norm_mul_tensorTest (hθ : Continuous θ)
    (hθT : ∀ t, θ t ≠ 0 → t ∈ Ioo 0 T) :
    MemLp (fun p ↦ ‖p.2.2‖ * ‖tensorTest θ χ φ p‖) 2 μT := by
  refine memLp_restrict_of_comp ?_
  have h := (memLp_ofReal_mul hθ (fun t ht ↦ eq_zero_of_notMem_Ioo hθT ht)
    χ).norm.mul_prod ENNReal.ofNat_ne_top (memLp_norm_mul_norm φ)
  refine (show (fun q : TimeSpace d × Vel d ↦
      ‖(timeSpaceVelEquiv q).2.2‖ * ‖tensorTest θ χ φ (timeSpaceVelEquiv q)‖) =
      fun q ↦ ‖(θ (q.1 none) : ℂ) * χ q.1‖ * (‖q.2‖ * ‖φ q.2‖) from funext fun q ↦ ?_) ▸ h
  rw [tensorTest, timeSpaceEquiv_timeSpaceVelEquiv]
  change ‖q.2‖ * ‖(θ (q.1 none) : ℂ) * χ q.1 * φ q.2‖ = _
  rw [norm_mul (_ * _)]
  ring

/-- `θ'(t) χ(t, x) φ(v)`. -/
private theorem memLp_deriv_mul (hθ : ContDiff ℝ ∞ θ) (hθT : ∀ t, θ t ≠ 0 → t ∈ Ioo 0 T) :
    MemLp (fun p : ℝ × (Vel d × Vel d) ↦
      ((deriv θ p.1 : ℝ) : ℂ) * χ (timeSpaceEquiv (p.1, p.2.1)) * φ p.2.2) 2 μT := by
  refine memLp_restrict_of_comp ?_
  have h := (memLp_ofReal_mul (hθ.continuous_deriv (by simp))
    (fun t ht ↦ deriv_eq_zero_of_notMem_Ioo (hθ.differentiable (by simp)) hθT ht) χ).mul_prod
      ENNReal.ofNat_ne_top (φ.memLp 2 two_ne_zero)
  refine (show (fun q : TimeSpace d × Vel d ↦
      ((deriv θ (timeSpaceVelEquiv q).1 : ℝ) : ℂ) * χ (timeSpaceEquiv ((timeSpaceVelEquiv q).1,
        (timeSpaceVelEquiv q).2.1)) * φ (timeSpaceVelEquiv q).2.2) =
      fun q ↦ ((deriv θ (q.1 none) : ℝ) : ℂ) * χ q.1 * φ q.2 from funext fun q ↦ ?_) ▸ h
  rw [timeSpaceEquiv_timeSpaceVelEquiv]
  rfl

/-- If `θ` is smooth and `∀ t, θ t ≠ 0 → t ∈ Ioo 0 T`, then `tensorTestDeriv θ χ φ` belongs to
$L^2$ with respect to `μT`. -/
private theorem memLp_tensorTestDeriv (hθ : ContDiff ℝ ∞ θ)
    (hθT : ∀ t, θ t ≠ 0 → t ∈ Ioo 0 T) : MemLp (tensorTestDeriv θ χ φ) 2 μT := by
  have hsum : MemLp (fun p : ℝ × (Vel d × Vel d) ↦ ((θ p.1 : ℝ) : ℂ) *
      fderiv ℝ χ (timeSpaceEquiv (p.1, p.2.1)) (timeSpaceEquiv (1, p.2.2)) * φ p.2.2) 2 μT := by
    refine memLp_restrict_of_comp ?_
    have h := memLp_finsetSum' Finset.univ fun i _ ↦
      (memLp_ofReal_mul hθ.continuous (fun t ht ↦ eq_zero_of_notMem_Ioo hθT ht)
        (∂_{EuclideanSpace.single i (1 : ℝ)} χ)).mul_prod ENNReal.ofNat_ne_top
          (memLp_velocityWeight_mul φ i)
    refine (show (fun q : TimeSpace d × Vel d ↦
        ((θ (timeSpaceVelEquiv q).1 : ℝ) : ℂ) * fderiv ℝ χ (timeSpaceEquiv
          ((timeSpaceVelEquiv q).1, (timeSpaceVelEquiv q).2.1))
            (timeSpaceEquiv (1, (timeSpaceVelEquiv q).2.2)) * φ (timeSpaceVelEquiv q).2.2) =
        ∑ i, fun q ↦ ((θ (q.1 none) : ℝ) : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} χ) q.1 *
          (velocityWeight i q.2 * φ q.2) from funext fun q ↦ ?_) ▸ h
    rw [timeSpaceEquiv_timeSpaceVelEquiv, fderiv_timeSpaceEquiv_one, Finset.sum_apply,
      Finset.mul_sum, Finset.sum_mul, timeSpaceVelEquiv_fst, timeSpaceVelEquiv_snd_snd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    ring
  have hfun : ((fun p : ℝ × (Vel d × Vel d) ↦
      ((deriv θ p.1 : ℝ) : ℂ) * χ (timeSpaceEquiv (p.1, p.2.1)) * φ p.2.2) +
      fun p ↦ ((θ p.1 : ℝ) : ℂ) *
        fderiv ℝ χ (timeSpaceEquiv (p.1, p.2.1)) (timeSpaceEquiv (1, p.2.2)) * φ p.2.2) =
      tensorTestDeriv θ χ φ := by
    funext p
    simp only [tensorTestDeriv, Pi.add_apply]
    ring
  rw [← hfun]
  exact (memLp_deriv_mul hθ hθT).add hsum

/-! ### The bridge -/

/-- **Free transport weak solutions are whole-space Bouchut inputs.** Let `f` be a weak solution
of `∂ₜ f + v·∇ₓ f = S` on `(0, T)` (`LinearCauchy.IsWeakSolution` with no collision term), with
`f` and `S` square integrable on `(0, T) × ℝᵈ × ℝᵈ`, and let `θ` be smooth with support in `(0, T)`.
Then the zero extensions of `θ f` and `θ S + θ' f`, complexified and placed in
`L²_{t,x}(L²_v)` by `toTimeSpaceLp`, satisfy `IsWeakWholeSpaceTransport`. The cutoff vanishes
near `t = 0`, so the initial datum `f₀` does not enter. -/
theorem isWeakWholeSpaceTransport_of_isWeakSolution
    (hsol : IsWeakSolution volume (fun _ _ _ ↦ 0) S f₀ f T)
    (hf : MemLp (fun q : ℝ × (Vel d × Vel d) ↦ f q.1 q.2) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hS : MemLp (fun q : ℝ × (Vel d × Vel d) ↦ S q.1 q.2) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθT : ∀ t, θ t ≠ 0 → t ∈ Ioo 0 T) :
    IsWeakWholeSpaceTransport (toTimeSpaceLp fun q ↦ ((θ q.1 * f q.1 q.2 : ℝ) : ℂ))
      (toTimeSpaceLp fun q ↦ ((θ q.1 * S q.1 q.2 + deriv θ q.1 * f q.1 q.2 : ℝ) : ℂ)) := by
  have hθ0 (t : ℝ) (ht : t ∉ Ioo 0 T) : θ t = 0 := eq_zero_of_notMem_Ioo hθT ht
  have hθ'0 (t : ℝ) (ht : t ∉ Ioo 0 T) : deriv θ t = 0 :=
    deriv_eq_zero_of_notMem_Ioo (hθ.differentiable (by simp)) hθT ht
  have hθ'c : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  have hmul {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, t ∉ Ioo 0 T → g t = 0)
      {F : ℝ → Vel d × Vel d → ℝ} (hF : MemLp (fun q : ℝ × (Vel d × Vel d) ↦ F q.1 q.2) 2 μT) :
      MemLp (fun q : ℝ × (Vel d × Vel d) ↦ g q.1 * F q.1 q.2) 2 μT := by
    obtain ⟨C, hC⟩ := exists_bound_of_vanish hg hg0
    refine hF.of_le_mul (c := C)
      ((hg.comp continuous_fst).aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  set U : ℝ × (Vel d × Vel d) → ℂ := fun q ↦ ((θ q.1 * f q.1 q.2 : ℝ) : ℂ) with hUdef
  set W : ℝ × (Vel d × Vel d) → ℂ :=
    fun q ↦ ((θ q.1 * S q.1 q.2 + deriv θ q.1 * f q.1 q.2 : ℝ) : ℂ) with hWdef
  have hU0 (q : ℝ × (Vel d × Vel d)) (hq : q.1 ∉ Ioo 0 T) : U q = 0 := by
    simp [U, hθ0 _ hq]
  have hW0 (q : ℝ × (Vel d × Vel d)) (hq : q.1 ∉ Ioo 0 T) : W q = 0 := by
    simp [W, hθ0 _ hq, hθ'0 _ hq]
  have hUT : MemLp U 2 μT := (hmul hθ.continuous hθ0 hf).ofReal
  have hWT : MemLp W 2 μT := ((hmul hθ.continuous hθ0 hS).add (hmul hθ'c hθ'0 hf)).ofReal
  have hu : MemLp (fun q : TimeSpace d × Vel d ↦
      U ((timeSpaceEquiv.symm q.1).1, ((timeSpaceEquiv.symm q.1).2, q.2))) 2 :=
    (memLp_of_restrict hUT hU0).comp_measurePreserving measurePreserving_timeSpaceVelEquiv
  have hw : MemLp (fun q : TimeSpace d × Vel d ↦
      W ((timeSpaceEquiv.symm q.1).1, ((timeSpaceEquiv.symm q.1).2, q.2))) 2 :=
    (memLp_of_restrict hWT hW0).comp_measurePreserving measurePreserving_timeSpaceVelEquiv
  rw [toTimeSpaceLp, dite_eq_left hu, toTimeSpaceLp, dite_eq_left hw]
  refine isWeakWholeSpaceTransport_of_integral_eq hu hw fun χ φ ↦ ?_
  -- the weak formulation for the real and imaginary parts of `θ χ φ`
  have hΨ := memLp_tensorTest (χ := χ) (φ := φ) hθ.continuous hθT
  have hΨv := memLp_norm_mul_tensorTest (χ := χ) (φ := φ) hθ.continuous hθT
  have hA := memLp_tensorTestDeriv (χ := χ) (φ := φ) hθ hθT
  have hΨT (p : ℝ × (Vel d × Vel d)) (hp : tensorTest θ χ φ p ≠ 0) : p.1 ∈ Ioo 0 T :=
    hθT _ fun h ↦ hp (by simp [tensorTest, h])
  have hvre : MemLp (fun p ↦ ‖p.2.2‖ * (tensorTest θ χ φ p).re) 2 μT :=
    hΨv.of_le_mul (c := 1) ((continuous_norm.comp (continuous_snd.comp continuous_snd)).mul
      (Complex.continuous_re.comp (contDiff_tensorTest hθ).continuous)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [one_mul, norm_mul, norm_mul, norm_norm, norm_norm]
        gcongr
        exact Complex.abs_re_le_norm _)
  have hvim : MemLp (fun p ↦ ‖p.2.2‖ * (tensorTest θ χ φ p).im) 2 μT :=
    hΨv.of_le_mul (c := 1) ((continuous_norm.comp (continuous_snd.comp continuous_snd)).mul
      (Complex.continuous_im.comp (contDiff_tensorTest hθ).continuous)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [one_mul, norm_mul, norm_mul, norm_norm, norm_norm]
        gcongr
        exact Complex.abs_im_le_norm _)
  have hre := integral_transportAdjoint_eq hsol hf hS (ψ := fun p ↦ (tensorTest θ χ φ p).re)
    (Complex.reCLM.contDiff.comp (contDiff_tensorTest hθ))
    (fun p hp ↦ hΨT p fun h ↦ hp (by simp [h])) hΨ.re hvre
    (by rw [funext (transportAdjoint_re_tensorTest (hθ.differentiable (by simp)))]; exact hA.neg.re)
  have him := integral_transportAdjoint_eq hsol hf hS (ψ := fun p ↦ (tensorTest θ χ φ p).im)
    (Complex.imCLM.contDiff.comp (contDiff_tensorTest hθ))
    (fun p hp ↦ hΨT p fun h ↦ hp (by simp [h])) hΨ.im hvim
    (by rw [funext (transportAdjoint_im_tensorTest (hθ.differentiable (by simp)))]; exact hA.neg.im)
  rw [funext (transportAdjoint_re_tensorTest (hθ.differentiable (by simp)))] at hre
  rw [funext (transportAdjoint_im_tensorTest (hθ.differentiable (by simp)))] at him
  have i1 : Integrable (fun q ↦ (f q.1 q.2 : ℂ) * -tensorTestDeriv θ χ φ q) μT :=
    hf.ofReal.integrable_mul hA.neg
  have i2 : Integrable (fun q ↦ (S q.1 q.2 : ℂ) * tensorTest θ χ φ q) μT :=
    hS.ofReal.integrable_mul hΨ
  have i3 : Integrable (fun q ↦ (f q.1 q.2 : ℂ) * (((deriv θ q.1 : ℝ) : ℂ) *
      χ (timeSpaceEquiv (q.1, q.2.1)) * φ q.2.2)) μT :=
    hf.ofReal.integrable_mul (memLp_deriv_mul hθ hθT)
  have hcomb : ∫ q, (f q.1 q.2 : ℂ) * -tensorTestDeriv θ χ φ q ∂μT =
      ∫ q, (S q.1 q.2 : ℂ) * tensorTest θ χ φ q ∂μT := by
    rw [← integral_re_add_im i1, ← integral_re_add_im i2]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, RCLike.I_to_complex]
    rw [hre, him]
  -- both sides in the coordinates `(t, x, v)`
  have hL : ∫ q : TimeSpace d × Vel d, χ q.1 * φ q.2 *
      W ((timeSpaceEquiv.symm q.1).1, ((timeSpaceEquiv.symm q.1).2, q.2)) =
      ∫ p, χ (timeSpaceEquiv (p.1, p.2.1)) * φ p.2.2 * W p ∂μT := by
    rw [integral_restrict_of_vanish fun p hp ↦ by simp [hW0 p hp],
      ← measurePreserving_timeSpaceVelEquiv.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    simp only [timeSpaceEquiv_timeSpaceVelEquiv]
    rfl
  have hR : ∫ q : TimeSpace d × Vel d, (∑ i, fderiv ℝ χ q.1 (EuclideanSpace.single i 1) *
      Option.elim i 1 (fun j ↦ (q.2 j : ℂ))) * φ q.2 *
        U ((timeSpaceEquiv.symm q.1).1, ((timeSpaceEquiv.symm q.1).2, q.2)) =
      ∫ p, fderiv ℝ χ (timeSpaceEquiv (p.1, p.2.1)) (timeSpaceEquiv (1, p.2.2)) * φ p.2.2 * U p
        ∂μT := by
    rw [integral_restrict_of_vanish fun p hp ↦ by simp [hU0 p hp],
      ← measurePreserving_timeSpaceVelEquiv.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    simp only [timeSpaceEquiv_timeSpaceVelEquiv, fderiv_timeSpaceEquiv_one,
      timeSpaceVelEquiv_snd_snd]
    rfl
  rw [hL, hR]
  calc ∫ p, χ (timeSpaceEquiv (p.1, p.2.1)) * φ p.2.2 * W p ∂μT
      = ∫ p, ((S p.1 p.2 : ℂ) * tensorTest θ χ φ p + (f p.1 p.2 : ℂ) *
          (((deriv θ p.1 : ℝ) : ℂ) * χ (timeSpaceEquiv (p.1, p.2.1)) * φ p.2.2)) ∂μT := by
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        simp only [W, tensorTest]
        push_cast
        ring
    _ = ∫ p, (f p.1 p.2 : ℂ) * -tensorTestDeriv θ χ φ p ∂μT + ∫ p, (f p.1 p.2 : ℂ) *
          (((deriv θ p.1 : ℝ) : ℂ) * χ (timeSpaceEquiv (p.1, p.2.1)) * φ p.2.2) ∂μT := by
        rw [integral_add i2 i3, hcomb]
    _ = ∫ p, -(fderiv ℝ χ (timeSpaceEquiv (p.1, p.2.1)) (timeSpaceEquiv (1, p.2.2)) *
          φ p.2.2 * U p) ∂μT := by
        rw [← integral_add i1 i3]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        simp only [U, tensorTestDeriv]
        push_cast
        ring
    _ = _ := integral_neg _

/-- **Bouchut's estimate for weak solutions of free transport.** For `f`, `S`, `θ` as in
`isWeakWholeSpaceTransport_of_isWeakSolution` and `s ≥ 0`, the cut-off solution `θ f` gains
`s/(1+s)` spatial derivatives from `s` velocity derivatives and the source `θ S + θ' f`, in
squared homogeneous `L²` seminorms. -/
theorem wholeSpaceSpatialEnergy_le_of_isWeakSolution
    (hsol : IsWeakSolution volume (fun _ _ _ ↦ 0) S f₀ f T)
    (hf : MemLp (fun q : ℝ × (Vel d × Vel d) ↦ f q.1 q.2) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hS : MemLp (fun q : ℝ × (Vel d × Vel d) ↦ S q.1 q.2) 2
      ((volume.restrict (Ioo 0 T)).prod volume))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθT : ∀ t, θ t ≠ 0 → t ∈ Ioo 0 T)
    {s : ℝ} (hs : 0 ≤ s)
    (hv : wholeSpaceVelocityEnergy s (toTimeSpaceLp fun q ↦ ((θ q.1 * f q.1 q.2 : ℝ) : ℂ)) ≠ ⊤) :
    wholeSpaceSpatialEnergy (s / (1 + s))
        (toTimeSpaceLp fun q ↦ ((θ q.1 * f q.1 q.2 : ℝ) : ℂ)) ≤
      11 * (wholeSpaceVelocityEnergy s
          (toTimeSpaceLp fun q ↦ ((θ q.1 * f q.1 q.2 : ℝ) : ℂ)) ^ (1 / (1 + s)) *
        (‖toTimeSpaceLp fun q ↦ ((θ q.1 * S q.1 q.2 + deriv θ q.1 * f q.1 q.2 : ℝ) : ℂ)‖ₑ ^ 2 :
          ℝ≥0∞) ^ (s / (1 + s))) :=
  wholeSpaceSpatialEnergy_le_of_weakTransport hs
    (isWeakWholeSpaceTransport_of_isWeakSolution hsol hf hS hθ hθT) hv

end KineticTheory.AveragingLemma
