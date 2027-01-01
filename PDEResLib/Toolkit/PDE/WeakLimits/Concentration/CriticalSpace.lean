import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothCutoffGlobalExtension
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Basic

/-!
# The space `D^{1,p}` of the critical Sobolev inequality

Let `1 ≤ p < n` and `1/q = 1/p - 1/n`. The functions `u ∈ L^q(E; F)` with weak gradient in `Lᵖ` form
the largest space in which the inequality `‖u‖_{L^q} ≤ S ‖Du‖_{Lᵖ}` makes sense. It is invariant
under the scaling which preserves both norms and it contains the extremal functions, which need not
belong to `Lᵖ`.

## Main definitions

* `PDEResLib.MemD1 μ p q u`: `u ∈ L^q` has a weak gradient in `Lᵖ`.

## Main results

* `PDEResLib.exists_seq_cutoff`: cutoff functions `χ_k`, equal to `1` on `B(0, k+1)`, with
  `‖Dχ_k ⊗ u‖_{Lᵖ} ≤ C ‖u‖_{L^q(|x| ≥ k+1)}`.
* `PDEResLib.MemD1.memWkp_smul`: `φ u ∈ W^{1,p}` for `φ ∈ C_c^∞` and `u ∈ D^{1,p}`.
* `PDEResLib.MemD1.eLpNorm_le`: a Sobolev inequality on `W^{1,p}` holds on `D^{1,p}` with the same
  constant.
* `PDEResLib.MemWkp.memD1`: `W^{1,p} ⊆ D^{1,p}`.
-/

open MeasureTheory Set Filter Topology TopologicalSpace Metric Module
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `u ∈ D^{1,p}(E; F)`: `u ∈ L^q` has a weak gradient in `Lᵖ`. The exponent `q` is meant to be the
Sobolev exponent, `1/q = 1/p - 1/n`. -/
def MemD1 (μ : Measure E) (p q : ℝ≥0∞) (u : E → F) : Prop :=
  MemLp u q μ ∧ ∃ Du : E → E →L[ℝ] F, HasWeakFDeriv μ ⊤ u Du ∧ MemLp Du p μ

namespace MemD1

variable {p q : ℝ≥0∞} {u v : E → F}

/-- Functions in `D^{1,p}` are in `L^q`. -/
theorem memLp (hu : MemD1 μ p q u) : MemLp u q μ := hu.1

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- The weak gradient, as a weak differential. -/
theorem hasWeakFDeriv (hu : MemD1 μ p q u) : HasWeakFDeriv μ ⊤ u (weakFDeriv μ ⊤ u) := by
  obtain ⟨-, Du, hD, -⟩ := hu
  exact hD.congr_ae (EventuallyEq.refl _ _) hD.weakFDeriv_ae_eq.symm

/-- The weak gradient is in `Lᵖ`. -/
theorem memLp_weakFDeriv (hu : MemD1 μ p q u) : MemLp (weakFDeriv μ ⊤ u) p μ := by
  obtain ⟨-, Du, hD, hp⟩ := hu
  have := hD.weakFDeriv_ae_eq
  rw [Opens.coe_top, Measure.restrict_univ] at this
  exact (memLp_congr_ae this).2 hp

/-- `D^{1,p}` is closed under differences. -/
theorem sub (hu : MemD1 μ p q u) (hv : MemD1 μ p q v) : MemD1 μ p q (u - v) :=
  ⟨hu.memLp.sub hv.memLp, _, hu.hasWeakFDeriv.sub hv.hasWeakFDeriv,
    hu.memLp_weakFDeriv.sub hv.memLp_weakFDeriv⟩

/-- `D^{1,p}` is closed under multiplication by constants. -/
theorem const_smul (hu : MemD1 μ p q u) (c : ℝ) : MemD1 μ p q (c • u) :=
  ⟨hu.memLp.const_smul c, _, hu.hasWeakFDeriv.const_smul c, hu.memLp_weakFDeriv.const_smul c⟩

/-- The gradient of a difference. -/
theorem weakFDeriv_sub_ae_eq (hu : MemD1 μ p q u) (hv : MemD1 μ p q v) :
    weakFDeriv μ ⊤ (u - v) =ᵐ[μ] weakFDeriv μ ⊤ u - weakFDeriv μ ⊤ v := by
  have := (hu.hasWeakFDeriv.sub hv.hasWeakFDeriv).weakFDeriv_ae_eq
  rwa [Opens.coe_top, Measure.restrict_univ] at this

/-- The product rule for the gradient of `φ u`. -/
theorem weakFDeriv_smul_ae_eq (hu : MemD1 μ p q u) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    weakFDeriv μ ⊤ (fun x ↦ φ x • u x) =ᵐ[μ]
      fun x ↦ φ x • weakFDeriv μ ⊤ u x + (fderiv ℝ φ x).smulRight (u x) := by
  have := (hu.hasWeakFDeriv.contDiff_smul hφ).weakFDeriv_ae_eq
  rwa [Opens.coe_top, Measure.restrict_univ] at this

end MemD1

variable [FiniteDimensional ℝ E] [BorelSpace E]

omit [CompleteSpace F] in
/-- `Dφ ⊗ u` is measurable for smooth `φ`. -/
theorem aestronglyMeasurable_fderiv_smulRight {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {u : E → F}
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x ↦ (fderiv ℝ φ x).smulRight (u x)) μ :=
  (StrongDual.smulRightL ℝ E F).aestronglyMeasurable_comp₂
    (hφ.continuous_fderiv (by simp)).aestronglyMeasurable hu

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `φ w ∈ Lᵖ` for `φ ∈ C_c` and `w ∈ Lᵖ`. -/
private theorem memLp_continuous_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : ℝ≥0∞} {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {w : E → G}
    (hw : MemLp w p μ) : MemLp (fun x ↦ φ x • w x) p μ := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  refine hw.of_le_mul (c := C) (hφ.aestronglyMeasurable.smul hw.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [norm_smul]
  gcongr
  exact hC x

omit [CompleteSpace F] in
/-- For `φ ∈ C_c^∞` there is a constant `C < ∞` with `‖Dφ ⊗ u‖_{Lᵖ} ≤ C ‖u‖_{Lᵖ(supp φ)}`. -/
theorem exists_eLpNorm_fderiv_smulRight_le {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (p : ℝ≥0∞) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : E → F,
      AEStronglyMeasurable u μ → eLpNorm (fun x ↦ (fderiv ℝ φ x).smulRight (u x)) p μ ≤
        C * eLpNorm u p (μ.restrict (tsupport φ)) := by
  obtain ⟨M, hM⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hφc.fderiv ℝ)
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_ne_top, fun u hu ↦ ?_⟩
  have hm := aestronglyMeasurable_fderiv_smulRight hφ hu
  rw [← eLpNorm_restrict_eq_of_support_subset hm fun x hx ↦
    support_fderiv_subset ℝ fun h : fderiv ℝ φ x = 0 ↦ hx (by simp [h])]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.restrict (.of_forall fun x ↦ ?_) p
  rw [ContinuousLinearMap.norm_smulRight_apply]
  gcongr
  exact hM x

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- If `f` vanishes outside a compact set and `|f| ≤ C |u|` with `u ∈ L^q`, then `f ∈ Lᵖ` for
`p ≤ q`. -/
theorem MemLp.of_support_subset_isCompact [IsFiniteMeasureOnCompacts μ] {G H : Type*}
    [NormedAddCommGroup G] [NormedAddCommGroup H] {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p ≤ q)
    {u : E → G} (hu : MemLp u q μ) {f : E → H} (hf : AEStronglyMeasurable f μ) {K : Set E}
    (hK : IsCompact K) (hfK : Function.support f ⊆ K) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖u x‖) :
    MemLp f p μ := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have h1 : MemLp f p (μ.restrict K) :=
    ((hu.of_le_mul hf hC).restrict K).mono_exponent hpq
  rw [memLp_iff_eLpNorm_of_ne_zero hp0, ← eLpNorm_restrict_eq_of_support_subset hf hfK]
  exact h1.eLpNorm_lt_top

/-- `φ u ∈ W^{1,p}` for `φ ∈ C_c^∞` and `u ∈ D^{1,p}`. -/
theorem MemD1.memWkp_smul [IsFiniteMeasureOnCompacts μ] {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p ≤ q)
    {u : E → F} (hu : MemD1 μ p q u) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) : MemWkp μ ⊤ p 1 (fun x ↦ φ x • u x) := by
  have hum := hu.memLp.aestronglyMeasurable
  have hK : IsFiniteMeasure (μ.restrict (tsupport φ)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hφc.measure_lt_top⟩
  obtain ⟨M, hM, hD⟩ := exists_eLpNorm_fderiv_smulRight_le (F := F) (μ := μ) hφ hφc p
  refine memWkp_one_iff.2 ⟨?_, _, hu.hasWeakFDeriv.contDiff_smul hφ, ?_⟩ <;>
    rw [Opens.coe_top, Measure.restrict_univ]
  · have hm : AEStronglyMeasurable (fun x ↦ φ x • u x) μ :=
      hφ.continuous.aestronglyMeasurable.smul hum
    rw [memLp_iff_eLpNorm_of_ne_zero hp0, ← eLpNorm_restrict_eq_of_support_subset hm
      ((Function.support_smul_subset_left φ u).trans (subset_tsupport φ))]
    exact (memLp_continuous_smul hφ.continuous hφc
      ((hu.memLp.restrict _).mono_exponent hpq)).eLpNorm_lt_top
  · refine MemLp.add (f := fun x ↦ φ x • weakFDeriv μ ⊤ u x)
      (g := fun x ↦ (fderiv ℝ φ x).smulRight (u x))
      (memLp_continuous_smul hφ.continuous hφc hu.memLp_weakFDeriv) ?_
    exact (memLp_iff_eLpNorm_of_ne_zero hp0).2 ((hD u hum).trans_lt (ENNReal.mul_lt_top hM.lt_top
      ((hu.memLp.restrict _).mono_exponent hpq).eLpNorm_lt_top))

/-- `D^{1,p}` is closed under multiplication by functions in `C_c^∞`. -/
theorem MemD1.smul_cutoff [IsFiniteMeasureOnCompacts μ] {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p ≤ q)
    {u : E → F} (hu : MemD1 μ p q u) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) : MemD1 μ p q (fun x ↦ φ x • u x) := by
  have h1 := (hu.memWkp_smul hp0 hpq hφ hφc).memLp_weakFDeriv le_rfl
  rw [Opens.coe_top, Measure.restrict_univ] at h1
  exact ⟨memLp_continuous_smul hφ.continuous hφc hu.memLp, _,
    (hu.memWkp_smul hp0 hpq hφ hφc).hasWeakFDeriv_weakFDeriv le_rfl, h1⟩

/-- The estimate behind the localisations: `‖D(φ u)‖_{Lᵖ} ≤ ‖φ Du‖_{Lᵖ} + ‖Dφ ⊗ u‖_{Lᵖ}`. -/
theorem MemD1.eLpNorm_weakFDeriv_smul_le {p q : ℝ≥0∞} (hp : 1 ≤ p) {u : E → F}
    (hu : MemD1 μ p q u) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    eLpNorm (weakFDeriv μ ⊤ fun x ↦ φ x • u x) p μ ≤
      eLpNorm (fun x ↦ φ x • weakFDeriv μ ⊤ u x) p μ +
        eLpNorm (fun x ↦ (fderiv ℝ φ x).smulRight (u x)) p μ := by
  rw [eLpNorm_congr_ae (hu.weakFDeriv_smul_ae_eq hφ)]
  exact eLpNorm_add_le (f := fun x ↦ φ x • weakFDeriv μ ⊤ u x)
    (g := fun x ↦ (fderiv ℝ φ x).smulRight (u x)) hp

/-- The Sobolev exponent is larger than `p`. -/
theorem lt_of_inv_eq_sub {p q : ℝ≥0} {n : ℕ} (hp : 1 ≤ p) (hn : 0 < n) (hq0 : 0 < q)
    (hq : (q : ℝ)⁻¹ = p⁻¹ - (n : ℝ)⁻¹) : p < q := by
  have hp0 : (0 : ℝ) < p := one_pos.trans_le hp
  have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  rw [← NNReal.coe_lt_coe]
  have hq0' : (0 : ℝ) < q := hq0
  have h1 : (q : ℝ)⁻¹ < (p : ℝ)⁻¹ := by rw [hq]; push_cast; linarith
  exact (inv_lt_inv₀ hq0' hp0).1 h1

variable [μ.IsAddHaarMeasure] {p q : ℝ≥0}

/-- **Scaling-invariant cutoff functions**: if `1/q = 1/p - 1/n`, there are `χ_k ∈ C_c^∞(E)` with
values in `[0, 1]`, equal to `1` on `B(0, k+1)` and supported in `B(0, 2(k+1))`, such that
`‖Dχ_k ⊗ u‖_{Lᵖ} ≤ C ‖u‖_{L^q(|x| ≥ k+1)}` with `C` independent of `k` and `u`. -/
theorem exists_seq_cutoff (hpq : p ≤ q) (hn : 0 < finrank ℝ E)
    (hq : (q : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] : ∃ χ : ℕ → E → ℝ, (∀ k, ContDiff ℝ ∞ (χ k)) ∧
      (∀ k, HasCompactSupport (χ k)) ∧ (∀ k x, χ k x ∈ Icc (0 : ℝ) 1) ∧
      (∀ k : ℕ, ∀ x ∈ ball (0 : E) (k + 1), χ k x = 1) ∧
      (∀ k : ℕ, tsupport (χ k) ⊆ ball 0 (2 * (k + 1))) ∧
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ) (u : E → F), AEStronglyMeasurable u μ →
        eLpNorm (fun x ↦ (fderiv ℝ (χ k) x).smulRight (u x)) p μ ≤
          C * eLpNorm u q (μ.restrict (ball 0 (k + 1))ᶜ) := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have : Nontrivial E := Module.finrank_pos_iff.1 hn
  obtain ⟨χ, hχ, hχc, hχs, hχ1, hχI⟩ := exists_smooth_cutoff (isCompact_closedBall (0 : E) 1)
    (isOpen_ball : IsOpen (ball (0 : E) 2)) (closedBall_subset_ball one_lt_two)
  obtain ⟨M, hM⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχc.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set c : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹ with hc
  have hc0 (k : ℕ) : 0 < c k := by simp only [hc]; positivity
  have hscale (k : ℕ) (r : ℝ) (x : E) : c k • x ∈ ball 0 r ↔ x ∈ ball 0 (r * (k + 1)) := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hc0 k).le, hc,
      inv_mul_lt_iff₀ (by positivity), mul_comm]
  have hs (k : ℕ) : ContDiff ℝ ∞ fun x ↦ χ (c k • x) := hχ.comp (contDiff_const_smul _)
  have h1 (k : ℕ) (x : E) (hx : x ∈ ball (0 : E) (k + 1)) : χ (c k • x) = 1 := by
    refine hχ1 (ball_subset_closedBall ((hscale k 1 x).2 ?_))
    rwa [one_mul]
  have hsupp (k : ℕ) : tsupport (fun x ↦ χ (c k • x)) ⊆ ball 0 (2 * (k + 1)) := by
    intro x hx
    rw [← hscale k 2]
    refine hχs ?_
    have h2 := tsupport_comp_subset_preimage χ (f := fun x : E ↦ c k • x) (continuous_const_smul _)
    exact h2 hx
  refine ⟨fun k x ↦ χ (c k • x), hs, fun k ↦ hχc.comp_smul (hc0 k).ne', fun k x ↦ hχI _, h1, hsupp,
    ENNReal.ofReal (2 * M) * μ (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹, ?_, fun k u hu ↦ ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
  set A : Set E := ball 0 (2 * (k + 1)) \ ball 0 (k + 1) with hA
  have hm := aestronglyMeasurable_fderiv_smulRight (hs k) hu
  have hd (x : E) : fderiv ℝ (fun x ↦ χ (c k • x)) x = c k • fderiv ℝ χ (c k • x) :=
    fderiv_comp_smul _
  have hsA : Function.support (fun x ↦ (fderiv ℝ (fun x ↦ χ (c k • x)) x).smulRight (u x)) ⊆ A := by
    intro x hx
    have h0 : fderiv ℝ (fun x ↦ χ (c k • x)) x ≠ 0 := fun h0 ↦ hx (by simp [h0])
    refine ⟨hsupp k (support_fderiv_subset ℝ h0), fun hx1 ↦ h0 ?_⟩
    have : (fun x ↦ χ (c k • x)) =ᶠ[𝓝 x] fun _ ↦ 1 :=
      eventually_of_mem (isOpen_ball.mem_nhds hx1) fun y hy ↦ h1 k y hy
    rw [this.fderiv_eq, fderiv_fun_const]
  have hAc : A ⊆ (ball 0 (k + 1))ᶜ := fun x hx ↦ hx.2
  have hAm : μ A ≤ ENNReal.ofReal ((2 * (k + 1)) ^ finrank ℝ E) * μ (ball 0 1) := by
    refine (measure_mono sdiff_subset).trans ?_
    rw [Measure.addHaar_ball _ _ (by positivity)]
  have hexp : 1 / ((p : ℝ≥0∞).toReal) - 1 / ((q : ℝ≥0∞).toReal) = (finrank ℝ E : ℝ)⁻¹ := by
    rw [ENNReal.coe_toReal, ENNReal.coe_toReal, one_div, one_div, hq]
    push_cast
    ring
  calc eLpNorm (fun x ↦ (fderiv ℝ (fun x ↦ χ (c k • x)) x).smulRight (u x)) p μ
      = eLpNorm (fun x ↦ (fderiv ℝ (fun x ↦ χ (c k • x)) x).smulRight (u x)) p (μ.restrict A) :=
        (eLpNorm_restrict_eq_of_support_subset hm hsA).symm
    _ ≤ ENNReal.ofReal (c k * M) * eLpNorm u p (μ.restrict A) := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.restrict (.of_forall fun x ↦ ?_) p
        rw [ContinuousLinearMap.norm_smulRight_apply, hd, norm_smul,
          Real.norm_of_nonneg (hc0 k).le]
        gcongr
        exact hM _
    _ ≤ ENNReal.ofReal (c k * M) * (eLpNorm u q (μ.restrict A) *
          (μ.restrict A) univ ^ (1 / (p : ℝ≥0∞).toReal - 1 / (q : ℝ≥0∞).toReal)) := by
        gcongr
        exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by exact_mod_cast hpq) hu.restrict
    _ ≤ ENNReal.ofReal (c k * M) * (eLpNorm u q (μ.restrict (ball 0 (k + 1))ᶜ) *
          (ENNReal.ofReal (2 * (k + 1)) * μ (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹)) := by
        gcongr
        rw [hexp, Measure.restrict_apply_univ]
        refine (ENNReal.rpow_le_rpow hAm (by positivity)).trans (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_inv_cancel₀ (by exact_mod_cast hn.ne'), Real.rpow_one]
    _ = ENNReal.ofReal (c k * M) * ENNReal.ofReal (2 * (k + 1)) *
          μ (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹ * eLpNorm u q (μ.restrict (ball 0 (k + 1))ᶜ) := by ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (hc0 k).le hM0)]
        congr 3
        simp only [hc]
        field_simp

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [NormedSpace ℝ F]
  [CompleteSpace F] in
/-- The `L^q` norm of `u ∈ L^q` outside `B(0, k+1)` tends to zero. -/
theorem tendsto_eLpNorm_restrict_ball_compl (hq0 : 0 < q) {u : E → F} (hu : MemLp u q μ) :
    Tendsto (fun k : ℕ ↦ eLpNorm u q (μ.restrict (ball 0 (k + 1))ᶜ)) atTop (𝓝 0) := by
  have hfin : IsFiniteMeasure (μ.withDensity fun x ↦ ‖u x‖ₑ ^ (q : ℝ)) :=
    isFiniteMeasure_withDensity (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (by exact_mod_cast hq0.ne') ENNReal.coe_ne_top hu.eLpNorm_lt_top).ne
  have h1 := tendsto_measure_iInter_atTop (μ := μ.withDensity fun x ↦ ‖u x‖ₑ ^ (q : ℝ))
    (s := fun k : ℕ ↦ (ball (0 : E) (k + 1))ᶜ) (fun k ↦ measurableSet_ball.compl.nullMeasurableSet)
    (fun i j hij ↦ compl_subset_compl.2 (ball_subset_ball (by gcongr))) ⟨0, measure_ne_top _ _⟩
  rw [← compl_iUnion, iUnion_ball_nat_succ, compl_univ, measure_empty] at h1
  have h2 := (ENNReal.continuous_rpow_const (y := 1 / (q : ℝ))).tendsto 0 |>.comp h1
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  refine h2.congr fun k ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, withDensity_apply _ measurableSet_ball.compl,
    eLpNorm_nnreal_eq_lintegral hq0.ne' hu.aestronglyMeasurable.restrict]

/-- **The Sobolev inequality on `D^{1,p}`**: an inequality `‖w‖_{L^q} ≤ S ‖Dw‖_{Lᵖ}` for
`w ∈ W^{1,p}` holds with the same constant for `u ∈ D^{1,p}`. -/
theorem MemD1.eLpNorm_le (hp : 1 ≤ p) (hpq : p ≤ q) (hn : 0 < finrank ℝ E)
    (hq : (q : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) {S : ℝ≥0∞} (hS0 : S ≠ ⊤)
    (hS : ∀ w : E → F, MemWkp μ ⊤ p 1 w → eLpNorm w q μ ≤ S * eLpNorm (weakFDeriv μ ⊤ w) p μ)
    {u : E → F} (hu : MemD1 μ p q u) : eLpNorm u q μ ≤ S * eLpNorm (weakFDeriv μ ⊤ u) p μ := by
  have hp0 : 0 < p := one_pos.trans_le hp
  obtain ⟨χ, hχ, hχc, hχI, hχ1, -, C, hC, hest⟩ := exists_seq_cutoff (μ := μ) hpq hn hq F
  have hum := hu.memLp.aestronglyMeasurable
  have h1 : eLpNorm u q μ ≤ liminf (fun k ↦ eLpNorm (fun x ↦ χ k x • u x) q μ) atTop := by
    refine Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun k ↦ (hχ k).continuous.aestronglyMeasurable.smul hum) u hum (.of_forall fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with k hk
    have : (N : ℝ) ≤ k := by exact_mod_cast hk
    change u x = χ k x • u x
    rw [hχ1 k x (by rw [mem_ball_zero_iff]; linarith), one_smul]
  have h2 (k : ℕ) : eLpNorm (fun x ↦ χ k x • u x) q μ ≤ S * (eLpNorm (weakFDeriv μ ⊤ u) p μ +
      C * eLpNorm u q (μ.restrict (ball 0 (k + 1))ᶜ)) := by
    refine (hS _ (hu.memWkp_smul (by exact_mod_cast hp0.ne') (by exact_mod_cast hpq) (hχ k)
      (hχc k))).trans ?_
    gcongr
    refine (hu.eLpNorm_weakFDeriv_smul_le (by exact_mod_cast hp) (hχ k)).trans ?_
    gcongr
    · refine eLpNorm_mono_ae ((hχ k).continuous.aestronglyMeasurable.smul
        hu.memLp_weakFDeriv.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (hχI k x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχI k x).2
    · exact hest k u hum
  have h3 := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_restrict_ball_compl (hp0.trans_le hpq)
    hu.memLp) (a := C) (.inr hC)
  rw [mul_zero] at h3
  have h4 := ENNReal.Tendsto.const_mul (h3.const_add (eLpNorm (weakFDeriv μ ⊤ u) p μ)) (a := S)
    (.inr hS0)
  rw [add_zero] at h4
  exact h1.trans ((liminf_le_liminf (.of_forall h2)).trans h4.liminf_eq.le)

variable [FiniteDimensional ℝ F]

/-- The Sobolev inequality on `W^{1,p}`, for the weak gradient and Mathlib's constant. -/
theorem MemWkp.eLpNorm_le_weakFDeriv (hp : 1 ≤ p) (hn : 0 < finrank ℝ E)
    (hq : (q : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) {w : E → F} (hw : MemWkp μ ⊤ p 1 w) :
    eLpNorm w q μ ≤ SNormLESNormFDerivOfEqConst F μ p * eLpNorm (weakFDeriv μ ⊤ w) p μ := by
  rw [eLpNorm_weakFDeriv]
  exact hw.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq hp hn hq

/-- `W^{1,p} ⊆ D^{1,p}`, by the Sobolev inequality. -/
theorem MemWkp.memD1 (hp : 1 ≤ p) (hn : 0 < finrank ℝ E) (hq0 : q ≠ 0)
    (hq : (q : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) {w : E → F} (hw : MemWkp μ ⊤ p 1 w) :
    MemD1 μ p q w := by
  have hD : MemLp (weakFDeriv μ ⊤ w) p μ := by
    have := hw.memLp_weakFDeriv le_rfl
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast hq0)).2 ?_, _,
    hw.hasWeakFDeriv_weakFDeriv le_rfl, hD⟩
  exact (hw.eLpNorm_le_weakFDeriv hp hn hq).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hD.eLpNorm_lt_top)

end PDEResLib
