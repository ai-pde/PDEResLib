import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import PDEResLib.Toolkit.MeasureTheory.RadonMeasures.WeakConvergence

/-!
# Sequential compactness of bounded sets of measures

A sequence of measures on a finite-dimensional space with bounded total masses has a subsequence
which converges vaguely, that is, tested with continuous functions of compact support. Mass may be
lost at infinity, so the total mass of the limit is at most the bound for the masses.

## Main results

* `PDEResLib.exists_subseq_tendsto_integral_of_measure_univ_le`: the compactness theorem.
-/

open MeasureTheory Set Filter Topology TopologicalSpace Metric Distributions
open scoped ENNReal CompactlySupported

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Vague compactness**: measures `ρₙ` on a finite-dimensional space with `ρₙ(E) ≤ C < ∞` have a
subsequence with `∫ f dρₙ → ∫ f dm` for every continuous `f` of compact support, where
`m(E) ≤ C`. -/
theorem exists_subseq_tendsto_integral_of_measure_univ_le {ρ : ℕ → Measure E} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hρ : ∀ n, ρ n univ ≤ C) :
    ∃ (φ : ℕ → ℕ) (m : Measure E), StrictMono φ ∧ m univ ≤ C ∧
      ∀ f : E → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun n ↦ ∫ x, f x ∂ρ (φ n)) atTop (𝓝 (∫ x, f x ∂m)) := by
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have hfin (n : ℕ) : IsFiniteMeasure (ρ n) := ⟨(hρ n).trans_lt hC.lt_top⟩
  set M := C.toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hMC : ENNReal.ofReal M = C := ENNReal.ofReal_toReal hC
  have hreal (n : ℕ) : (ρ n).real univ ≤ M := ENNReal.toReal_mono hC (hρ n)
  -- a bound for the difference of two integrals
  have hdiff (n : ℕ) {f g : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
      (hg : Continuous g) (hgc : HasCompactSupport g) {ε : ℝ} (h : ∀ x, ‖g x - f x‖ ≤ ε) :
      |∫ x, g x ∂ρ n - ∫ x, f x ∂ρ n| ≤ ε * M := by
    have hε : 0 ≤ ε := (norm_nonneg _).trans (h 0)
    rw [← integral_sub (hg.integrable_of_hasCompactSupport hgc)
      (hf.integrable_of_hasCompactSupport hfc), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (.of_forall h)).trans ?_
    gcongr
    exact hreal n
  have hone (n : ℕ) {f : E → ℝ} (h : ∀ x, ‖f x‖ ≤ 1) : ∫ x, f x ∂ρ n ≤ M := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (.of_forall h)).trans ?_
    rw [one_mul]
    exact hreal n
  -- the functionals on test functions
  let Λ : ℕ → 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ := fun n ↦
    { toFun := fun Φ ↦ ∫ x, Φ x ∂ρ n
      map_add' := fun Φ Ψ ↦ integral_add
        (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport)
        (Ψ.continuous.integrable_of_hasCompactSupport Ψ.hasCompactSupport)
      map_smul' := fun c Φ ↦ integral_const_mul c _ }
  have hΛ (n : ℕ) : functionalMass (Λ n) (⊤ : Opens E) ≤ ENNReal.ofReal M := by
    refine functionalMass_le_iff.2 fun Φ _ hΦ ↦ ENNReal.ofReal_le_ofReal ?_
    exact hone n hΦ
  obtain ⟨L, φ, hφ, hL, -⟩ := exists_subseq_tendsto_functional hM0 hΛ
  -- the limit exists for every continuous function of compact support
  have hlim (f : C_c(E, ℝ)) : ∃ b, Tendsto (fun n ↦ ∫ x, f x ∂ρ (φ n)) atTop (𝓝 b) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
    obtain ⟨Φ, hΦ⟩ := exists_testFunction_dist_le (Ω := ⊤) f.continuous f.hasCompactSupport
      (subset_univ _) (ε := ε / (4 * (M + 1))) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (hL Φ).cauchySeq (ε / 4) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hεM : ε / (4 * (M + 1)) * M ≤ ε / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1 (k : ℕ) : |∫ x, Φ x ∂ρ (φ k) - ∫ x, f x ∂ρ (φ k)| ≤ ε / 4 :=
      (hdiff (φ k) f.continuous f.hasCompactSupport Φ.continuous Φ.hasCompactSupport hΦ).trans hεM
    have h2 : |∫ x, Φ x ∂ρ (φ n) - ∫ x, Φ x ∂ρ (φ N)| < ε / 4 := hN n hn
    have h3 := h1 n
    have h4 := h1 N
    rw [Real.dist_eq]
    rw [abs_lt] at h2 ⊢
    rw [abs_le] at h3 h4
    constructor <;> linarith
  choose b hb using hlim
  have hint (f : C_c(E, ℝ)) (n : ℕ) : Integrable f (ρ n) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let B : C_c(E, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := b
      map_add' := fun f g ↦ by
        refine tendsto_nhds_unique (hb (f + g)) (((hb f).add (hb g)).congr fun n ↦ ?_)
        exact (integral_add (hint f _) (hint g _)).symm
      map_smul' := fun c f ↦ by
        refine tendsto_nhds_unique (hb (c • f)) (((hb f).const_mul c).congr fun n ↦ ?_)
        exact (integral_const_mul c _).symm }
  let P : C_c(E, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ B fun f hf ↦
    ge_of_tendsto' (hb f) fun n ↦ integral_nonneg fun x ↦ hf x
  have hP (f : C_c(E, ℝ)) : ∫ x, f x ∂RealRMK.rieszMeasure P = b f :=
    RealRMK.integral_rieszMeasure P f
  refine ⟨φ, RealRMK.rieszMeasure P, hφ, ?_, fun f hf hfc ↦ ?_⟩
  · have hreg : (RealRMK.rieszMeasure P).Regular := inferInstance
    rw [isOpen_univ.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K _ ↦ iSup_le fun hK ↦ ?_
    obtain ⟨χ, hχd, hχc, -, hχ1, hχI⟩ := exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hK
      isOpen_univ (subset_univ K)
    let f : C_c(E, ℝ) := ⟨⟨χ, hχd.continuous⟩, hχc⟩
    have h1 : b f ≤ M := by
      refine le_of_tendsto' (hb f) fun n ↦ hone (φ n) (f := χ) fun x ↦ ?_
      rw [Real.norm_of_nonneg (hχI x).1]
      exact (hχI x).2
    calc RealRMK.rieszMeasure P K = ∫⁻ x, K.indicator 1 x ∂RealRMK.rieszMeasure P :=
          (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (χ x) ∂RealRMK.rieszMeasure P := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ K
          · simp [hx, hχ1 hx]
          · simp [hx]
      _ = ENNReal.ofReal (∫ x, χ x ∂RealRMK.rieszMeasure P) :=
          (ofReal_integral_eq_lintegral_ofReal
            (hχd.continuous.integrable_of_hasCompactSupport hχc)
            (.of_forall fun x ↦ (hχI x).1)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal ((hP f).trans_le h1)
      _ = C := hMC
  · have h1 := hb ⟨⟨f, hf⟩, hfc⟩
    rw [← hP] at h1
    exact h1

end PDEResLib
