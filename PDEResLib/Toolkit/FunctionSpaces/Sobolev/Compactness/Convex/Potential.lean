import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.OscillationEstimate
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungENNReal
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# The potential estimate on convex sets

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `μ` and `F` a
real Banach space. On a convex open set `Ω` of diameter at most `D`, a `C¹` function is controlled
pointwise by the Riesz potential of order `1` of its differential (Gilbarg–Trudinger,
Lemma 7.16):
`‖ψ(x) - ψ(y)‖` integrated over `y ∈ Ω` is at most `(Dⁿ/n) ∫_Ω ‖Dψ(z)‖ ‖x - z‖^{1-n} dz`.
With Young's inequality (`PDEResLib.eLpNorm_lintegral_mul_sub_le`,
`Toolkit/MeasureTheory/Convolution/YoungENNReal.lean`) this gives `L^q` bounds for every
`q < p* = np/(n - p)`; the passage to Sobolev functions is in
`Sobolev/Compactness/Convex/RellichLq.lean`.

## Main results

* `PDEResLib.lintegral_enorm_sub_le_of_convex`: **the potential estimate**
  `∫_Ω ‖ψ(y) - ψ(x)‖ dy ≤ (Dⁿ/n) ∫_Ω ‖Dψ(z)‖ ‖z - x‖^{1-n} dz`.
* `PDEResLib.enorm_le_of_contDiffOn_of_convex`: the pointwise bound
  `‖ψ(x)‖ ≤ |Ω|⁻¹ ∫_Ω ‖ψ‖ + |Ω|⁻¹ (Dⁿ/n) (k_D * 1_Ω‖Dψ‖)(x)`,
  `k_D(w) = 1_{B̄(0,D)}(w) ‖w‖^{1-n}`.
* `PDEResLib.eLpNorm_indicator_closedBall_enorm_rpow_lt_top`: `k_D ∈ L^r` for `(n - 1) r < n`.
* `PDEResLib.eLpNorm_le_of_contDiffOn_of_convex`: `‖ψ‖_{L^q(Ω)} ≤ |Ω|^{1/q-1/p} ‖ψ‖_{Lᵖ(Ω)} +
  |Ω|⁻¹ (Dⁿ/n) ‖k_D‖_{L^r} ‖Dψ‖_{Lᵖ(Ω)}` for `1/p + 1/r = 1 + 1/q`.

## Implementation notes

* The potential estimate is the convex case of the Riesz-potential estimate on star-shaped sets
  (`PDEResLib.setLIntegral_enorm_sub_le_riesz_of_starShaped`).
* Everything is basis-free: balls are those of the norm of `E`, and the constants involve the
  Haar measure of the unit ball only. No extension operator and no regularity of `∂Ω` are used.
-/

open MeasureTheory Set Filter Metric Module
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### The potential estimate on convex sets -/

section Potential

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Potential estimate on convex sets**: let `Ω ⊆ E` be a convex open set contained in the closed
ball `B(x, D)` around a point `x ∈ Ω`, and `ψ` a `C¹` function on `Ω`. Then
`∫_Ω ‖ψ(y) - ψ(x)‖ dy ≤ (Dⁿ/n) ∫_Ω ‖Dψ(z)‖ ‖z - x‖^{1-n} dz`, `n = dim E`. -/
theorem lintegral_enorm_sub_le_of_convex [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {ψ : E → F} (hψ : ContDiffOn ℝ 1 ψ Ω) {x : E} (hx : x ∈ Ω) {D : ℝ}
    (hΩD : Ω ⊆ closedBall x D) :
    ∫⁻ y in Ω, ‖ψ y - ψ x‖ₑ ∂μ ≤ ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
      ∫⁻ z in Ω, ‖fderiv ℝ ψ z‖ₑ * ‖z - x‖ₑ ^ (1 - (finrank ℝ E : ℝ)) ∂μ := by
  refine (setLIntegral_enorm_sub_le_riesz_of_starShaped hΩ hψ hΩ.measurableSet subset_rfl
    (fun y hy t ht ↦ hΩc.add_smul_sub_mem hx hy ht)
    fun y hy ↦ mem_closedBall_iff_norm.1 (hΩD hy)).trans_eq ?_
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [div_eq_mul_inv, ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg,
    Nat.cast_sub finrank_pos, Nat.cast_one, neg_sub]

/-! ### `L^q` bounds for `C¹` functions -/

variable (μ) in
/-- The truncated Riesz kernel `1_{B̄(0,D)}(w) ‖w‖^{1-n}`, `n = dim E`, lies in `L^r` for
`(n - 1) r < n`. -/
theorem eLpNorm_indicator_closedBall_enorm_rpow_lt_top (D : ℝ) {r : ℝ} (hr : 0 < r)
    (hrn : ((finrank ℝ E : ℝ) - 1) * r < finrank ℝ E) :
    eLpNorm ((closedBall (0 : E) D).indicator fun w ↦ ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ)))
      (ENNReal.ofReal r) μ < ⊤ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top
      (((measurable_eNorm.pow_const _).indicator measurableSet_closedBall).aestronglyMeasurable),
    ENNReal.toReal_ofReal hr.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  calc ∫⁻ w, ‖(closedBall (0 : E) D).indicator
        (fun w ↦ ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ))) w‖ₑ ^ r ∂μ
      = ∫⁻ w in closedBall (0 : E) D, ‖w‖ₑ ^ ((1 - (finrank ℝ E : ℝ)) * r) ∂μ := by
        rw [← lintegral_indicator measurableSet_closedBall]
        congr 1
        funext w
        by_cases hw : w ∈ closedBall (0 : E) D
        · simp [hw, ← ENNReal.rpow_mul]
        · simp [hw, ENNReal.zero_rpow_of_pos hr]
    _ ≤ ∫⁻ w in ball (0 : E) (D + 1), ‖w‖ₑ ^ ((1 - (finrank ℝ E : ℝ)) * r) ∂μ :=
        lintegral_mono_set (closedBall_subset_ball (by linarith))
    _ < ⊤ := lintegral_ball_norm_rpow_lt_top μ (by nlinarith)

/-- **Pointwise potential bound for `C¹` functions on bounded convex sets**: let `Ω` be a convex
open set of diameter at most `D` and of positive measure and `ψ` a `C¹` function on `Ω`. For
`x ∈ Ω`, `‖ψ(x)‖ ≤ |Ω|⁻¹ ∫_Ω ‖ψ‖ + |Ω|⁻¹ (Dⁿ/n) ∫ k_D(t) G(x - t) dt`, where
`G = 1_Ω ‖Dψ‖`, `k_D(w) = 1_{B̄(0,D)}(w) ‖w‖^{1-n}` and `n = dim E`. -/
theorem enorm_le_of_contDiffOn_of_convex [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {D : ℝ} (hΩD : ∀ x ∈ Ω, Ω ⊆ closedBall x D)
    (hΩ0 : μ Ω ≠ 0) {ψ : E → F} (hψ : ContDiffOn ℝ 1 ψ Ω) {x : E} (hx : x ∈ Ω) :
    ‖ψ x‖ₑ ≤ (μ Ω)⁻¹ * ∫⁻ y in Ω, ‖ψ y‖ₑ ∂μ + (μ Ω)⁻¹ *
      ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) * ∫⁻ t,
        (closedBall (0 : E) D).indicator (fun w ↦ ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ))) t *
          Ω.indicator (fun z ↦ ‖fderiv ℝ ψ z‖ₑ) (x - t) ∂μ := by
  set n := finrank ℝ E
  set m := μ Ω with hm
  obtain ⟨x₀, hx₀⟩ : Ω.Nonempty := nonempty_of_measure_ne_zero hΩ0
  have hmt : m ≠ ⊤ := ((measure_mono (hΩD x₀ hx₀)).trans_lt measure_closedBall_lt_top).ne
  set k : E → ℝ≥0∞ := (closedBall (0 : E) D).indicator fun w ↦ ‖w‖ₑ ^ (1 - (n : ℝ)) with hk
  set G : E → ℝ≥0∞ := Ω.indicator fun z ↦ ‖fderiv ℝ ψ z‖ₑ with hG
  set A := ∫⁻ y in Ω, ‖ψ y‖ₑ ∂μ with hA
  set c := ENNReal.ofReal (D ^ n / n) with hc
  set Y : E → ℝ≥0∞ := fun x ↦ ∫⁻ t, k t * G (x - t) ∂μ with hY
  have hψm : AEStronglyMeasurable ψ (μ.restrict Ω) :=
    hψ.continuousOn.aestronglyMeasurable hΩ.measurableSet
  change ‖ψ x‖ₑ ≤ m⁻¹ * A + m⁻¹ * c * Y x
  have hI : ∫⁻ z in Ω, ‖fderiv ℝ ψ z‖ₑ * ‖z - x‖ₑ ^ (1 - (n : ℝ)) ∂μ ≤ Y x := by
    change _ ≤ ∫⁻ t, k t * G (x - t) ∂μ
    rw [← lintegral_sub_left_eq_self (fun t ↦ k t * G (x - t)) x,
      ← lintegral_indicator hΩ.measurableSet]
    refine lintegral_mono fun z ↦ ?_
    simp only [sub_sub_cancel]
    by_cases hz : z ∈ Ω
    · have hxz : x - z ∈ closedBall (0 : E) D := by
        rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]
        exact hΩD x hx hz
      simp [hk, hG, hz, hxz, eNorm_sub_rev z x, mul_comm]
    · simp [hz]
  have h : ‖ψ x‖ₑ * m ≤ A + c * Y x := by
    calc ‖ψ x‖ₑ * m = ∫⁻ _ in Ω, ‖ψ x‖ₑ ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in Ω, (‖ψ y‖ₑ + ‖ψ y - ψ x‖ₑ) ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          calc ‖ψ x‖ₑ = ‖ψ y - (ψ y - ψ x)‖ₑ := by rw [sub_sub_cancel]
            _ ≤ _ := eNorm_sub_le
      _ = A + ∫⁻ y in Ω, ‖ψ y - ψ x‖ₑ ∂μ := lintegral_add_left' hψm.eNorm _
      _ ≤ A + c * Y x := by
          gcongr
          exact (lintegral_enorm_sub_le_of_convex hΩ hΩc hψ hx (hΩD x hx)).trans
            (mul_le_mul' le_rfl hI)
  have h' := (ENNReal.le_div_iff_mul_le (Or.inl hΩ0) (Or.inl hmt)).2 h
  rwa [ENNReal.div_eq_inv_mul, mul_add, ← mul_assoc] at h'

/-- **`L^q` bound for `C¹` functions on bounded convex sets**: let `Ω` be a convex open set of
diameter at most `D` and of positive measure, `ψ` a `C¹` function on `Ω`, and `1 ≤ p ≤ q`,
`1 ≤ r` with `1/p + 1/r = 1 + 1/q`. Then
`‖ψ‖_{L^q(Ω)} ≤ |Ω|^{1/q - 1/p} ‖ψ‖_{Lᵖ(Ω)} + |Ω|⁻¹ (Dⁿ/n) ‖k_D‖_{L^r} ‖Dψ‖_{Lᵖ(Ω)}`, where
`k_D(w) = 1_{B̄(0,D)}(w) ‖w‖^{1-n}` is the truncated Riesz kernel and `n = dim E`. -/
theorem eLpNorm_le_of_contDiffOn_of_convex [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {D : ℝ} (hΩD : ∀ x ∈ Ω, Ω ⊆ closedBall x D)
    (hΩ0 : μ Ω ≠ 0) {ψ : E → F} (hψ : ContDiffOn ℝ 1 ψ Ω) {p q r : ℝ} (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hpq : p ≤ q) (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    eLpNorm ψ (ENNReal.ofReal q) (μ.restrict Ω) ≤
      μ Ω ^ (1 / q - 1 / p) * eLpNorm ψ (ENNReal.ofReal p) (μ.restrict Ω) +
      (μ Ω)⁻¹ * ENNReal.ofReal (D ^ finrank ℝ E / finrank ℝ E) *
        eLpNorm ((closedBall (0 : E) D).indicator fun w ↦ ‖w‖ₑ ^ (1 - (finrank ℝ E : ℝ)))
          (ENNReal.ofReal r) μ * eLpNorm (fderiv ℝ ψ) (ENNReal.ofReal p) (μ.restrict Ω) := by
  set n := finrank ℝ E
  set m := μ Ω with hm
  obtain ⟨x₀, hx₀⟩ : Ω.Nonempty := nonempty_of_measure_ne_zero hΩ0
  have hmt : m ≠ ⊤ := ((measure_mono (hΩD x₀ hx₀)).trans_lt measure_closedBall_lt_top).ne
  set k : E → ℝ≥0∞ := (closedBall (0 : E) D).indicator fun w ↦ ‖w‖ₑ ^ (1 - (n : ℝ)) with hk
  set G : E → ℝ≥0∞ := Ω.indicator fun z ↦ ‖fderiv ℝ ψ z‖ₑ with hG
  set A := ∫⁻ y in Ω, ‖ψ y‖ₑ ∂μ with hA
  set c := ENNReal.ofReal (D ^ n / n) with hc
  set Y : E → ℝ≥0∞ := fun x ↦ ∫⁻ t, k t * G (x - t) ∂μ with hY
  have hkm : Measurable k := (measurable_id.eNorm.pow_const _).indicator measurableSet_closedBall
  have hGm : Measurable G := (measurable_fderiv ℝ ψ).eNorm.indicator hΩ.measurableSet
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hψm : AEStronglyMeasurable ψ (μ.restrict Ω) :=
    hψ.continuousOn.aestronglyMeasurable hΩ.measurableSet
  -- the pointwise bound
  have hpt : ∀ x ∈ Ω, ‖ψ x‖ₑ ≤ m⁻¹ * A + m⁻¹ * c * Y x := fun x hx ↦
    enorm_le_of_contDiffOn_of_convex hΩ hΩc hΩD hΩ0 hψ hx
  have hYm : Measurable Y :=
    ((hkm.comp measurable_snd).mul
      (hGm.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'
  have hm1 : m⁻¹ * c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hΩ0) ENNReal.ofReal_ne_top
  -- the constant term
  have hconst : eLpNorm (fun _ : E ↦ m⁻¹ * A) (ENNReal.ofReal q) (μ.restrict Ω) ≤
      m ^ (1 / q - 1 / p) * eLpNorm ψ (ENNReal.ofReal p) (μ.restrict Ω) := by
    have hA1 : A ≤ eLpNorm ψ (ENNReal.ofReal p) (μ.restrict Ω) * m ^ (1 - 1 / p) := by
      have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal p)
        (by simpa using hp) hψm
      rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop), Measure.restrict_apply_univ,
        ENNReal.toReal_ofReal hp0.le] at this
      simpa using this
    have hμ0 : μ.restrict Ω ≠ 0 := by
      rwa [Ne, Measure.restrict_eq_zero]
    rw [eLpNorm_const _ (by simpa using hq0) hμ0, Measure.restrict_apply_univ, eNorm_eq_self,
      ENNReal.toReal_ofReal hq0.le]
    calc m⁻¹ * A * m ^ (1 / q)
        ≤ m⁻¹ * (eLpNorm ψ (ENNReal.ofReal p) (μ.restrict Ω) * m ^ (1 - 1 / p)) * m ^ (1 / q) := by
          gcongr
      _ = (m ^ (-1 : ℝ) * m ^ (1 - 1 / p) * m ^ (1 / q)) *
            eLpNorm ψ (ENNReal.ofReal p) (μ.restrict Ω) := by
          rw [ENNReal.rpow_neg_one]; ring
      _ = _ := by
          rw [← ENNReal.rpow_add _ _ hΩ0 hmt, ← ENNReal.rpow_add _ _ hΩ0 hmt]
          congr 2
          ring
  -- the potential term, by Young's inequality
  have hpot : eLpNorm (fun x ↦ m⁻¹ * c * Y x) (ENNReal.ofReal q) (μ.restrict Ω) ≤
      m⁻¹ * c * eLpNorm k (ENNReal.ofReal r) μ *
        eLpNorm (fderiv ℝ ψ) (ENNReal.ofReal p) (μ.restrict Ω) := by
    rw [eLpNorm_const_mul_ennreal hm1 (f := Y) (by fun_prop) (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top,
      mul_assoc (m⁻¹ * c)]
    gcongr
    have hG' : eLpNorm G (ENNReal.ofReal p) μ = eLpNorm (fderiv ℝ ψ) (ENNReal.ofReal p)
        (μ.restrict Ω) := by
      rw [hG, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet,
        eLpNorm_eNorm _
        ((hψ.continuousOn_fderiv_of_isOpen hΩ le_rfl).aestronglyMeasurable hΩ.measurableSet)]
    rw [← hG']
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_lintegral_mul_sub_le hkm.aemeasurable hGm.aemeasurable hp hr hq0 hpqr)
  calc eLpNorm ψ (ENNReal.ofReal q) (μ.restrict Ω)
      ≤ eLpNorm (fun x ↦ m⁻¹ * A + m⁻¹ * c * Y x) (ENNReal.ofReal q) (μ.restrict Ω) := by
        refine eLpNorm_mono_eNorm_ae (by fun_prop) ((ae_restrict_iff' hΩ.measurableSet).2
          (Eventually.of_forall fun x hx ↦ ?_))
        rw [eNorm_eq_self]
        exact hpt x hx
    _ ≤ eLpNorm (fun _ : E ↦ m⁻¹ * A) (ENNReal.ofReal q) (μ.restrict Ω) +
          eLpNorm (fun x ↦ m⁻¹ * c * Y x) (ENNReal.ofReal q) (μ.restrict Ω) :=
        eLpNorm_add_le (by simpa using (by linarith : (1 : ℝ) ≤ q))
    _ ≤ _ := add_le_add hconst hpot

end Potential

end PDEResLib
