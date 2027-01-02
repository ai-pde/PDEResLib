import PDEResLib.Toolkit.FunctionSpaces.BMO.Commutators.Bounded
import PDEResLib.Toolkit.FunctionSpaces.BMO.Riesz

/-!
# Commutators of Riesz transforms with functions of bounded mean oscillation

For `b ∈ BMO(ℝⁿ)`, the commutator `[b, R_j] f = b R_j f - R_j (b f)` with a Riesz transform
satisfies `‖[b, R_j] f‖_p ≤ C ‖b‖_BMO ‖f‖_p` for `1 < p < ∞` (Coifman–Rochberg–Weiss). The library
defines `R_j` on `L²`, so the estimate is stated for `f` and `b f` in `L¹ ∩ L²`; bounded functions
of compact support satisfy this for every `b ∈ BMO`, because `b` is locally in every `L^q`.

## Main results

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

/-- **The commutator of a `BMO` function with a Riesz transform** is bounded on `Lᵖ`, `1 < p < ∞`:
`∫ |b R_j f - R_j (b f)|ᵖ ≤ C ‖b‖ᵖ_BMO ∫ |f|ᵖ`, for `f` and `g = b f` in `L¹ ∩ L²`. -/
theorem exists_lintegral_rpow_commutator_riesz_le (hn : 0 < n) {p : ℝ} (hp : 1 < p) (j : Fin n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ b : EuclideanSpace ℝ (Fin n) → ℂ, MemBMO b →
      AEStronglyMeasurable b volume →
      ∀ f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))), Integrable f → Integrable g →
      (g =ᵐ[volume] fun x ↦ b x * f x) →
        ∫⁻ x, ‖b x * riesz j f x - riesz j g x‖ₑ ^ p ≤ C * seminorm b ^ p * ∫⁻ x, ‖f x‖ₑ ^ p := by
  obtain ⟨A, B, s, hs, hconv⟩ := exists_seq_multiplier_tendsto_riesz j
  obtain ⟨C, hC, hCZ⟩ := exists_lintegral_rpow_commutator_le hn hp A B
  refine ⟨C, hC, fun b hb hbm f g hf hg hfg ↦ ?_⟩
  -- almost everywhere convergence along a subsequence
  obtain ⟨φ, hφ, hφf⟩ := (tendstoInMeasure_of_tendsto_Lp (hconv f)).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hψg⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hconv g).comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have hbf : Integrable fun x ↦ b x * f x := hg.congr hfg
  set u : ℕ → EuclideanSpace ℝ (Fin n) → ℂ := fun k ↦ commutator (𝓕⁻ (s (φ (ψ k))).m) b f
  have hu_le (k : ℕ) : ∫⁻ x, ‖u k x‖ₑ ^ p ≤ C * seminorm b ^ p * ∫⁻ x, ‖f x‖ₑ ^ p := by
    obtain ⟨hB, hi, hi', hd, hk⟩ := hs (φ (ψ k))
    exact hCZ _ hi (hB ▸ (s _).norm_le) hd hi' hk b hb hbm f hf hbf
  have hu_meas (k : ℕ) : AEStronglyMeasurable (u k) volume :=
    (hbm.mul (CZKernel.continuous_conv_fourierInv (hs _).2.1 hf).aestronglyMeasurable).sub
      (CZKernel.continuous_conv_fourierInv (hs _).2.1 hbf).aestronglyMeasurable
  have hlim : ∀ᵐ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (b x * riesz j f x - riesz j g x)) := by
    filter_upwards [ae_all_iff.2 fun k ↦ conv_ae_eq_multiplier (s k) (hs k).2.1 f hf,
      ae_all_iff.2 fun k ↦ conv_ae_eq_multiplier (s k) (hs k).2.1 g hg, hφf, hψg]
      with x hx1 hx2 hx3 hx4
    refine Tendsto.congr (fun k ↦ ?_)
      (((hx3.comp hψ.tendsto_atTop).const_mul (b x)).sub hx4)
    simp only [u, commutator, Function.comp_apply]
    rw [← conv_congr_right hfg, hx1, hx2]
  exact PDEResLib.lintegral_le_of_tendsto (l := atTop) (fun k ↦ (hu_meas k).eNorm.pow_const p)
    (hlim.mono fun x hx ↦ ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp hx.eNorm)
    (.of_forall hu_le)

/-! ### Bounded functions of bounded support -/

/-- A `BMO` function is in `L^q` of every cube, for `1 ≤ q < ∞`. -/
theorem MemBMO.memLp_cube {b : EuclideanSpace ℝ (Fin n) → ℂ} (hb : MemBMO b) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqt : q ≠ ⊤) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    MemLp b q (volume.restrict (cube c r)) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hq1 : 1 ≤ q.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hqt hq
  have : IsFiniteMeasure (volume.restrict (cube c r)) :=
    isFiniteMeasure_restrict.2 (volume_cube_ne_top c r)
  obtain ⟨C, hC, h⟩ := exists_lintegral_sub_average_rpow_le n hq1
  have h1 := h b hb c r hr 0
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h1
  set a := ⨍ y in cube c r, b y
  have hm : AEStronglyMeasurable (fun x ↦ b x - a) (volume.restrict (cube c r)) :=
    (hb.integrableOn_cube c r).aestronglyMeasurable.sub aestronglyMeasurable_const
  have h2 : MemLp (fun x ↦ b x - a) q (volume.restrict (cube c r)) := by
    refine (memLp_iff_eLpNorm_of_ne_zero hq0).2 <|
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hqt hm).2 (h1.trans_lt ?_)
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) hb.seminorm_ne_top))
      (volume_cube_ne_top c r).lt_top
  simpa [Pi.add_def] using h2.add (memLp_const a)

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
    by_cases hx : x ∈ cube c r <;> simp [hx, hsupp, mul_comm]
  rw [h2]
  exact (memLp_indicator_iff_restrict (measurableSet_cube c r).nullMeasurableSet).2 h1

/-- An inequality `∫ |f|^p ≤ C S^p ∫ |g|^p` in terms of norms: `‖f‖_p ≤ C^{1/p} S ‖g‖_p`. -/
theorem eLpNorm_le_of_lintegral_rpow_le {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : α → E} {g : α → F} {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpt : p ≠ ⊤) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) {C S : ℝ≥0∞}
    (h : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ ≤ C * S ^ p.toReal * ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ) :
    eLpNorm f p μ ≤ C ^ (1 / p.toReal) * S * eLpNorm g p μ := by
  have hP := ENNReal.toReal_pos hp0 hpt
  rw [← ENNReal.rpow_le_rpow_iff hP, ENNReal.mul_rpow_of_nonneg _ _ hP.le,
    ENNReal.mul_rpow_of_nonneg _ _ hP.le, ← ENNReal.rpow_mul, one_div_mul_cancel hP.ne',
    ENNReal.rpow_one, PDEResLib.eLpNorm_rpow_toReal_eq_lintegral hp0 hpt hf,
    PDEResLib.eLpNorm_rpow_toReal_eq_lintegral hp0 hpt hg]
  exact h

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
  have hp1 : 1 < p.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hpt hp
  obtain ⟨C, hC, h⟩ := exists_lintegral_rpow_commutator_riesz_le hn hp1 j
  refine ⟨C ^ (1 / p.toReal), ENNReal.rpow_ne_top_of_nonneg (by positivity) hC,
    fun b f hb hbm hf M hM c r hr hsupp hf2 hbf ↦ ?_⟩
  have hbf1 : Integrable fun x ↦ b x * f x :=
    memLp_one_iff_integrable.1 (hb.memLp_mul hf hM hr hsupp le_rfl ENNReal.one_ne_top)
  have hf1 : Integrable f :=
    (Measure.integrableOn_of_bounded (volume_cube_ne_top c r) hf
      (ae_of_all _ hM)).integrable_of_forall_notMem_eq_zero hsupp
  have h2 := h b hb hbm (hf2.toLp f) (hbf.toLp _) (hf1.congr hf2.coeFn_toLp.symm)
    (hbf1.congr hbf.coeFn_toLp.symm) (by
      filter_upwards [hbf.coeFn_toLp, hf2.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2])
  refine (eLpNorm_le_of_lintegral_rpow_le hp0 hpt ((hbm.mul (Lp.aestronglyMeasurable _)).sub
    (Lp.aestronglyMeasurable _)) (Lp.aestronglyMeasurable _) h2).trans_eq ?_
  rw [eLpNorm_congr_ae hf2.coeFn_toLp]

end BMO
