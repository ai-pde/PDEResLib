import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareL2

/-!
# Sublinearity and Chebyshev bounds for the Littlewood–Paley square function

Elementary pointwise properties of `Sf = (∑_k |P_k f|²)^{1/2}` (`LittlewoodPaleySquare.squareFunction`):

* `proj_add`: `P_k (f + g) = P_k f + P_k g` for integrable `f, g`;
* `squareFunction_le_tsum_enorm`: `Sf ≤ ∑_k |P_k f|` (`ℓ² ⊆ ℓ¹`);
* `squareFunction_le_add`: `S(g + b) ≤ Sg + Sb` (Minkowski in `ℓ²(ℤ)`, from `ENNReal.lintegral_Lp_add_le`
  for the counting measure);
* `measurable_squareFunction`;
* `volume_lt_squareFunction_le`: the Chebyshev bound `|{Sf > λ}| ≤ A ‖f‖₂² / λ²` from the `L²` estimate
  `IsSmoothDecomposition.lintegral_squareFunction_sq_le`.
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

noncomputable section

namespace LittlewoodPaleySquare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The integrand of `P_k f (x)` is integrable. -/
theorem integrable_proj_integrand (ψ : 𝓢(V, ℂ)) (k : ℤ) {f : V → ℂ} (hf : Integrable f) (x : V) :
    Integrable (fun y => dilatedKernel ψ k (x - y) * f y) :=
  hf.bdd_mul (c := SchwartzMap.seminorm ℂ 0 0 (dilatedKernel ψ k))
    ((dilatedKernel ψ k).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => SchwartzMap.norm_le_seminorm ℂ _ _)

/-- `P_k (f + g) = P_k f + P_k g`. -/
theorem proj_add (ψ : 𝓢(V, ℂ)) (k : ℤ) {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g)
    (x : V) : proj ψ k (f + g) x = proj ψ k f x + proj ψ k g x := by
  simp only [proj, Pi.add_apply, mul_add]
  exact integral_add (integrable_proj_integrand ψ k hf x) (integrable_proj_integrand ψ k hg x)

/-- `Sf ≤ ∑_k |P_k f|`: the `ℓ²` norm is at most the `ℓ¹` norm. -/
theorem squareFunction_le_tsum_enorm (ψ : 𝓢(V, ℂ)) (f : V → ℂ) (x : V) :
    squareFunction ψ f x ≤ ∑' k : ℤ, ‖proj ψ k f x‖ₑ := by
  rw [squareFunction]
  have h : ∑' k : ℤ, ‖proj ψ k f x‖ₑ ^ 2 ≤ (∑' k : ℤ, ‖proj ψ k f x‖ₑ) ^ 2 := by
    rw [pow_two, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [pow_two]
    gcongr
    exact ENNReal.le_tsum (f := fun k : ℤ => ‖proj ψ k f x‖ₑ) k
  calc (∑' k : ℤ, ‖proj ψ k f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
      ≤ ((∑' k : ℤ, ‖proj ψ k f x‖ₑ) ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = ∑' k : ℤ, ‖proj ψ k f x‖ₑ := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **Minkowski**: `S(g + b) ≤ Sg + Sb` pointwise, for integrable `g, b`. -/
theorem squareFunction_le_add (ψ : 𝓢(V, ℂ)) {f g b : V → ℂ} (hfgb : ∀ x, f x = g x + b x)
    (hg : Integrable g) (hb : Integrable b) (x : V) :
    squareFunction ψ f x ≤ squareFunction ψ g x + squareFunction ψ b x := by
  have hf : f = g + b := funext hfgb
  subst hf
  set a : ℤ → ℝ≥0∞ := fun k => ‖proj ψ k g x‖ₑ with ha
  set c : ℤ → ℝ≥0∞ := fun k => ‖proj ψ k b x‖ₑ with hc
  have h1 : ∀ k, ‖proj ψ k (g + b) x‖ₑ ≤ a k + c k := fun k => by
    rw [proj_add ψ k hg hb]; exact enorm_add_le _ _
  have key := ENNReal.lintegral_Lp_add_le (μ := (Measure.count : Measure ℤ)) (p := 2)
    (measurable_of_countable a).aemeasurable (measurable_of_countable c).aemeasurable one_le_two
  simp only [lintegral_count, Pi.add_apply] at key
  have e2 : ∀ u : ℝ≥0∞, u ^ 2 = u ^ (2 : ℝ) := fun u => (ENNReal.rpow_two u).symm
  calc squareFunction ψ (g + b) x
      = (∑' k : ℤ, ‖proj ψ k (g + b) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [squareFunction]; simp only [e2]
    _ ≤ (∑' k : ℤ, (a k + c k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        gcongr with k
        exact h1 k
    _ ≤ (∑' k : ℤ, a k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + (∑' k : ℤ, c k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := key
    _ = squareFunction ψ g x + squareFunction ψ b x := by
        simp only [squareFunction, e2, ha, hc]

/-- `Sf` is measurable for integrable `f`. -/
theorem measurable_squareFunction (ψ : 𝓢(V, ℂ)) {f : V → ℂ} (hf : Integrable f) :
    Measurable (squareFunction ψ f) := by
  unfold squareFunction
  exact (Measurable.tsum fun k =>
    (continuous_proj_of_integrable ψ k hf).measurable.enorm.pow_const 2).pow_const _

/-- **Chebyshev**: `|{Sf > λ}| ≤ A ‖f‖₂² / λ²` for a smooth decomposition. -/
theorem IsSmoothDecomposition.volume_lt_squareFunction_le {ψ : 𝓢(V, ℂ)}
    (h : IsSmoothDecomposition ψ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : V → ℂ, Integrable f → ∀ l : ℝ, 0 < l →
      volume {x | ENNReal.ofReal l < squareFunction ψ f x} ≤
        ENNReal.ofReal A * (∫⁻ x, ‖f x‖ₑ ^ 2) / ENNReal.ofReal l ^ 2 := by
  obtain ⟨A, hA0, hA⟩ := h.lintegral_squareFunction_sq_le
  refine ⟨A, hA0, fun f hf l hl => ?_⟩
  have hmeas : AEMeasurable (fun x => squareFunction ψ f x ^ 2) volume :=
    ((measurable_squareFunction ψ hf).pow_const 2).aemeasurable
  have hsub : {x | ENNReal.ofReal l < squareFunction ψ f x} ⊆
      {x | ENNReal.ofReal l ^ 2 ≤ squareFunction ψ f x ^ 2} := fun x hx => by
    have hx' : ENNReal.ofReal l ≤ squareFunction ψ f x := le_of_lt hx
    show ENNReal.ofReal l ^ 2 ≤ squareFunction ψ f x ^ 2
    gcongr
  have hl0 : ENNReal.ofReal l ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hl).ne'
  have hlt : ENNReal.ofReal l ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  calc volume {x | ENNReal.ofReal l < squareFunction ψ f x}
      ≤ volume {x | ENNReal.ofReal l ^ 2 ≤ squareFunction ψ f x ^ 2} := measure_mono hsub
    _ ≤ (∫⁻ x, squareFunction ψ f x ^ 2) / ENNReal.ofReal l ^ 2 :=
        meas_ge_le_lintegral_div hmeas hl0 hlt
    _ ≤ ENNReal.ofReal A * (∫⁻ x, ‖f x‖ₑ ^ 2) / ENNReal.ofReal l ^ 2 :=
        ENNReal.div_le_div_right (hA f hf) _

end LittlewoodPaleySquare

end
