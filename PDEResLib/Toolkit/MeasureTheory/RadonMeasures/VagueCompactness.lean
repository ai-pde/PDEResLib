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
  have hfin (n : ℕ) : IsFiniteMeasure (ρ n) := ⟨(hρ n).trans_lt hC.lt_top⟩
  -- the functionals on test functions, whose measures are `ρₙ`
  let Λ : ℕ → 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ := fun n ↦
    { toFun := fun Φ ↦ ∫ x, Φ x ∂ρ n
      map_add' := fun Φ Ψ ↦ integral_add
        (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport)
        (Ψ.continuous.integrable_of_hasCompactSupport Ψ.hasCompactSupport)
      map_smul' := fun c Φ ↦ integral_const_mul c _ }
  have hν (n : ℕ) : functionalMeasure (Λ n) = ρ n := by
    simpa using functionalMeasure_eq_withDensity (L := Λ n) (m := ρ n) (g := fun _ ↦ (1 : ℝ))
      (integrable_const _).integrableOn fun Φ ↦ by simp [Λ]
  have hσ (n : ℕ) : functionalDensity (Λ n) =ᵐ[ρ n] fun _ ↦ 1 := by
    have : IsFiniteMeasure (functionalMeasure (Λ n)) := hν n ▸ hfin n
    have h := functionalDensity_ae_eq (L := Λ n) (g := fun _ ↦ 1) (integrable_const _) fun Φ ↦ by
      simp [hν, Λ]
    rwa [hν] at h
  have hΛ (n : ℕ) : functionalMass (Λ n) (⊤ : Opens E) ≤ ENNReal.ofReal C.toReal := by
    rw [← functionalMeasure_univ, hν, ENNReal.ofReal_toReal hC]
    exact hρ n
  obtain ⟨L, φ, hφ, hL, -⟩ := exists_subseq_tendsto_functional ENNReal.toReal_nonneg hΛ
  have hlim (f : C_c(E, ℝ)) : ∃ b, Tendsto (fun n ↦ ∫ x, f x ∂ρ (φ n)) atTop (𝓝 b) := by
    refine ⟨_, (tendsto_integral_inner_functionalDensity hL (fun n ↦ hΛ (φ n)) f.continuous
      f.hasCompactSupport (subset_univ _)).congr fun n ↦ ?_⟩
    rw [hν]
    exact integral_congr_ae ((hσ _).mono fun x hx ↦ by simp [hx])
  choose b hb using hlim
  have hint (f : C_c(E, ℝ)) (n : ℕ) : Integrable f (ρ n) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let P : C_c(E, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := b
      map_add' := fun f g ↦ tendsto_nhds_unique (hb (f + g)) <|
        ((hb f).add (hb g)).congr fun n ↦ (integral_add (hint f _) (hint g _)).symm
      map_smul' := fun c f ↦ tendsto_nhds_unique (hb (c • f)) <|
        ((hb f).const_mul c).congr fun n ↦ (integral_const_mul c _).symm }
    fun f hf ↦ ge_of_tendsto' (hb f) fun n ↦ integral_nonneg fun x ↦ hf x
  refine ⟨φ, RealRMK.rieszMeasure P, hφ, ?_, fun f hf hfc ↦ ?_⟩
  · rw [isOpen_univ.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K _ ↦ iSup_le fun hK ↦ ?_
    obtain ⟨χ, hχd, hχc, -, hχ1, hχI⟩ := exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hK
      isOpen_univ (subset_univ K)
    let f : C_c(E, ℝ) := ⟨⟨χ, hχd.continuous⟩, hχc⟩
    refine (RealRMK.rieszMeasure_le_of_eq_one P (f := f) (fun x ↦ (hχI x).1) hK
      fun x hx ↦ hχ1 hx).trans (ENNReal.ofReal_le_of_le_toReal (le_of_tendsto' (hb f) fun n ↦ ?_))
    calc ∫ x, χ x ∂ρ (φ n) ≤ ∫ _, 1 ∂ρ (φ n) :=
          integral_mono (hint f _) (integrable_const _) fun x ↦ (hχI x).2
      _ ≤ C.toReal := by simpa [measureReal_def] using ENNReal.toReal_mono hC (hρ _)
  · rw [show ∫ x, f x ∂RealRMK.rieszMeasure P = b ⟨⟨f, hf⟩, hfc⟩ from
      RealRMK.integral_rieszMeasure P ⟨⟨f, hf⟩, hfc⟩]
    exact hb ⟨⟨f, hf⟩, hfc⟩

end PDEResLib
