import PDEResLib.Toolkit.FunctionSpaces.BMO.Commutators.Bounded
import PDEResLib.Toolkit.FunctionSpaces.BMO.Riesz

/-!
# Commutators of Riesz transforms with functions of bounded mean oscillation

For `b ∈ BMO(ℝⁿ)`, the commutator `[b, R_j] f = b R_j f - R_j (b f)` with a Riesz transform
satisfies `‖[b, R_j] f‖_p ≤ C ‖b‖_BMO ‖f‖_p` for `1 < p < ∞` (Coifman–Rochberg–Weiss). The library
defines `R_j` on `L²`, so the estimate is stated for `f` and `b f` in `L¹ ∩ L²`; bounded functions
of compact support satisfy this for every `b ∈ BMO`, because `b` is locally in every `L^q`.

## Main results

* `BMO.integrable_fourierInv_truncRiesz`: the truncated Riesz kernels are integrable;
* `BMO.exists_lintegral_rpow_commutator_riesz_le`: the bound for the commutator with `R_j`;
* `BMO.MemBMO.memLp_cube`: a `BMO` function is in `L^q` of every cube, `1 ≤ q < ∞`;
* `BMO.MemBMO.memLp_mul`: `b f ∈ L^q` for `b ∈ BMO` and `f` bounded with bounded support;
* `BMO.exists_eLpNorm_commutator_riesz_le`: the bound for bounded `f` of bounded support.
-/

open MeasureTheory Set Filter Topology ConvolutionL2 FourierMultiplierL2 AnnularCutoff
open scoped ENNReal NNReal FourierTransform ContDiff

noncomputable section

namespace BMO

variable {n : ℕ}

/-- The truncated Riesz kernels are integrable, being Schwartz functions. -/
theorem integrable_fourierInv_truncRiesz {η : ℝ → ℝ} (hη : IsProfile η) (j : Fin n) {ε : ℝ}
    (hε : 0 < ε) : Integrable (𝓕⁻ (truncRiesz η j ε)) := by
  set φ := (hasCompactSupport_truncRiesz hη j hε).toSchwartzMap (contDiff_truncRiesz hη j hε)
  have h : 𝓕⁻ (truncRiesz η j ε) = (𝓕⁻ φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) := by
    rw [SchwartzMap.fourierInv_coe]
    rfl
  rw [h]
  exact (𝓕⁻ φ).integrable

/-- **The commutator of a `BMO` function with a Riesz transform** is bounded on `Lᵖ`, `1 < p < ∞`:
`∫ |b R_j f - R_j (b f)|ᵖ ≤ C ‖b‖ᵖ_BMO ∫ |f|ᵖ`, for `f` and `g = b f` in `L¹ ∩ L²`. -/
theorem exists_lintegral_rpow_commutator_riesz_le (hn : 0 < n) {p : ℝ} (hp : 1 < p) (j : Fin n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ b : EuclideanSpace ℝ (Fin n) → ℂ, MemBMO b →
      AEStronglyMeasurable b volume →
      ∀ f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))), Integrable f → Integrable g →
      (g =ᵐ[volume] fun x ↦ b x * f x) →
        ∫⁻ x, ‖b x * riesz j f x - riesz j g x‖ₑ ^ p ≤ C * seminorm b ^ p * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨η, hη⟩ := CZLaplacianSchwartz.exists_isProfile
  obtain ⟨A, hA⟩ := kernelBounds_truncRiesz hη j
  obtain ⟨B, -, hB⟩ := norm_truncRiesz_le hη j
  obtain ⟨C, hC, hCZ⟩ := exists_lintegral_rpow_commutator_le hn hp A B
  refine ⟨C, hC, fun b hb hbm f g hf hg hfg ↦ ?_⟩
  set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hεlim : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  let s : ℕ → BoundedSymbol (EuclideanSpace ℝ (Fin n)) := fun k ↦
    ⟨truncRiesz η j (ε k), (contDiff_truncRiesz hη j (hε k)).continuous.measurable, B, hB (ε k)⟩
  have hsint : ∀ k, Integrable (s k).m := fun k ↦ integrable_truncRiesz hη j (hε k)
  have hconv (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      Tendsto (fun k ↦ multiplier (s k) h) atTop (𝓝 (riesz j h)) :=
    tendsto_multiplier s (rieszSymbol j) (fun k ξ ↦ hB _ ξ)
      (fun ξ ↦ (tendsto_truncRiesz hη j ξ).comp hεlim) h
  -- almost everywhere convergence along a subsequence
  obtain ⟨φ, hφ, hφf⟩ := (tendstoInMeasure_of_tendsto_Lp (hconv f)).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hψg⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hconv g).comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have hbf : Integrable fun x ↦ b x * f x := hg.congr hfg
  set u : ℕ → EuclideanSpace ℝ (Fin n) → ℂ := fun k ↦ commutator (𝓕⁻ (s (φ (ψ k))).m) b f
  have hu_le (k : ℕ) : ∫⁻ x, ‖u k x‖ₑ ^ p ≤ C * seminorm b ^ p * ∫⁻ x, ‖f x‖ₑ ^ p :=
    hCZ _ (hsint _) (hB _) (hA _ (hε _)).1 (integrable_fourierInv_truncRiesz hη j (hε _))
      (hA _ (hε _)).2 b hb hbm f hf hbf
  have hu_meas (k : ℕ) : AEStronglyMeasurable (u k) volume :=
    (hbm.mul (CZKernel.continuous_conv_fourierInv (hsint _) hf).aestronglyMeasurable).sub
      (CZKernel.continuous_conv_fourierInv (hsint _) hbf).aestronglyMeasurable
  have hlim : ∀ᵐ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (b x * riesz j f x - riesz j g x)) := by
    have h1 : ∀ᵐ x, ∀ k, conv (𝓕⁻ (s k).m) f x = multiplier (s k) f x :=
      ae_all_iff.2 fun k ↦ conv_ae_eq_multiplier (s k) (hsint k) f hf
    have h2 : ∀ᵐ x, ∀ k, conv (𝓕⁻ (s k).m) g x = multiplier (s k) g x :=
      ae_all_iff.2 fun k ↦ conv_ae_eq_multiplier (s k) (hsint k) g hg
    filter_upwards [h1, h2, hφf, hψg] with x hx1 hx2 hx3 hx4
    refine Tendsto.congr (fun k ↦ ?_)
      (((hx3.comp hψ.tendsto_atTop).const_mul (b x)).sub hx4)
    simp only [u, commutator, Function.comp_apply]
    rw [← conv_congr_right hfg, hx1, hx2]
  calc ∫⁻ x, ‖b x * riesz j f x - riesz j g x‖ₑ ^ p
      = ∫⁻ x, liminf (fun k ↦ ‖u k x‖ₑ ^ p) atTop :=
        lintegral_congr_ae (hlim.mono fun x hx ↦
          (((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp hx.eNorm).liminf_eq.symm)
    _ ≤ liminf (fun k ↦ ∫⁻ x, ‖u k x‖ₑ ^ p) atTop :=
        lintegral_liminf_le' fun k ↦ (hu_meas k).eNorm.pow_const p
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hu_le)

/-! ### Bounded functions of bounded support -/

/-- A `BMO` function is in `L^q` of every cube, for `1 ≤ q < ∞`. -/
theorem MemBMO.memLp_cube {b : EuclideanSpace ℝ (Fin n) → ℂ} (hb : MemBMO b) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqt : q ≠ ⊤) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    MemLp b q (volume.restrict (cube c r)) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hq1 : 1 ≤ q.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hqt hq
  have : IsFiniteMeasure (volume.restrict (cube c r)) :=
    isFiniteMeasure_restrict.2 (volume_cube_ne_top c r)
  obtain ⟨C, hC, h⟩ := exists_lintegral_sub_average_rpow_le n hq1
  have h1 := h b hb c r hr 0
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h1
  set a := ⨍ y in cube c r, b y
  have hm : AEStronglyMeasurable b (volume.restrict (cube c r)) :=
    (hb.integrableOn_cube c r).aestronglyMeasurable
  have h2 : MemLp (fun x ↦ b x - a) q (volume.restrict (cube c r)) := by
    refine (memLp_iff_eLpNorm_of_ne_zero hq0).2 <|
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (f := fun x ↦ b x - a) hq0 hqt
      (hm.sub aestronglyMeasurable_const)).2 (h1.trans_lt ?_)
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) hb.seminorm_ne_top))
      (volume_cube_ne_top c r).lt_top
  have h3 := MemLp.add h2 (memLp_const a)
  rwa [show ((fun x ↦ b x - a) + fun _ ↦ a) = b from funext fun x ↦ by simp] at h3

/-- The product of a `BMO` function and a bounded function supported in a cube is in `L^q`. -/
theorem MemBMO.memLp_mul {b f : EuclideanSpace ℝ (Fin n) → ℂ} (hb : MemBMO b)
    (hf : AEStronglyMeasurable f volume) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hsupp : ∀ x ∉ cube c r, f x = 0)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) : MemLp (fun x ↦ b x * f x) q volume := by
  have h1 : MemLp (fun x ↦ f x * b x) q (volume.restrict (cube c r)) := by
    refine MemLp.of_le_mul (c := M) (hb.memLp_cube hq hqt c hr)
      (hf.restrict.mul (hb.integrableOn_cube c r).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul]
    gcongr
    exact hM x
  have h2 : (fun x ↦ b x * f x) = (cube c r).indicator fun x ↦ f x * b x := by
    funext x
    by_cases hx : x ∈ cube c r
    · rw [indicator_of_mem hx, mul_comm]
    · rw [indicator_of_notMem hx, hsupp x hx, mul_zero]
  rw [h2]
  exact (memLp_indicator_iff_restrict (measurableSet_cube c r).nullMeasurableSet).2 h1

/-- **The theorem of Coifman, Rochberg and Weiss for the Riesz transforms**: for `1 < p < ∞`,
`‖b R_j f - R_j (b f)‖_p ≤ C ‖b‖_BMO ‖f‖_p` for `b ∈ BMO` and bounded `f` of bounded support. -/
theorem exists_eLpNorm_commutator_riesz_le (hn : 0 < n) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤)
    (j : Fin n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ b f : EuclideanSpace ℝ (Fin n) → ℂ, MemBMO b →
      AEStronglyMeasurable b volume → AEStronglyMeasurable f volume →
      ∀ M : ℝ, (∀ x, ‖f x‖ ≤ M) → ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      (∀ x ∉ cube c r, f x = 0) →
      ∀ (hf2 : MemLp f 2 volume) (hbf : MemLp (fun x ↦ b x * f x) 2 volume),
        eLpNorm (fun x ↦ b x * riesz j (hf2.toLp f) x - riesz j (hbf.toLp _) x) p volume ≤
          C * seminorm b * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hpt hp
  have hP : 0 < p.toReal := by linarith
  obtain ⟨C, hC, h⟩ := exists_lintegral_rpow_commutator_riesz_le hn hp1 j
  refine ⟨C ^ (1 / p.toReal), ENNReal.rpow_ne_top_of_nonneg (by positivity) hC,
    fun b f hb hbm hf M hM c r hr hsupp hf2 hbf ↦ ?_⟩
  have hbf1 : Integrable fun x ↦ b x * f x :=
    memLp_one_iff_integrable.1 (hb.memLp_mul hf hM hr hsupp le_rfl ENNReal.one_ne_top)
  have hf1 : Integrable f := by
    have : IsFiniteMeasure (volume.restrict (cube c r)) :=
      isFiniteMeasure_restrict.2 (volume_cube_ne_top c r)
    have h1 : IntegrableOn f (cube c r) :=
      Measure.integrableOn_of_bounded (volume_cube_ne_top c r) hf (ae_of_all _ hM)
    exact h1.integrable_of_forall_notMem_eq_zero hsupp
  have h2 := h b hb hbm (hf2.toLp f) (hbf.toLp _) (hf1.congr hf2.coeFn_toLp.symm)
    (hbf1.congr hbf.coeFn_toLp.symm) (by
      filter_upwards [hbf.coeFn_toLp, hf2.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2])
  rw [lintegral_congr_ae (hf2.coeFn_toLp.mono fun x hx ↦
    show ‖hf2.toLp f x‖ₑ ^ p.toReal = ‖f x‖ₑ ^ p.toReal by rw [hx])] at h2
  have hmeas : AEStronglyMeasurable
      (fun x ↦ b x * riesz j (hf2.toLp f) x - riesz j (hbf.toLp _) x) volume :=
    (hbm.mul (Lp.aestronglyMeasurable _)).sub (Lp.aestronglyMeasurable _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf]
  refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hP.ne', ENNReal.rpow_one]

end BMO
