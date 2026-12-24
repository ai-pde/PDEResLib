import PDEResLib.HyperbolicEquations.SymmetricSystems.Quasilinear.LocalExistence.Continuity

/-!
# The Lipschitz norm `‖∇U‖_∞` of a field

`lipNorm hs v = sup_x ‖D U(x)‖` for the pointwise values `U` of `v ∈ Hˢ`, `s > n/2 + 1` (finite by
`Hˢ ⊂ C¹_b`). This is the quantity in the Beale–Kato–Majda continuation criterion (`BKM.lean`).

## Main statements

* `exists_lipNorm_le` — `‖∇U‖_∞ ≤ C ‖v‖_{Hˢ}`;
* `lipNorm_incl` — independent of the Sobolev level;
* `IsSolutionOn.continuousOn_lipNorm` — continuous in time along solutions.
-/

open MeasureTheory Set Filter Topology PDEResLib PDEResLib.BesselPotentialSpace
open scoped ENNReal

noncomputable section

namespace HyperbolicEquations.Quasilinear

variable {n m : ℕ} {s : ℝ}

/-- `‖∇U‖_∞` for the pointwise values `U` of `v`. -/
def lipNorm (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s) : ℝ≥0∞ :=
  eLpNorm (fun x => fderiv ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) v) x) ⊤ volume

/-- `‖DU(x)‖ ≤ C ‖v‖`. -/
private theorem norm_fderiv_pointwise_le (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] s)
    (x : Sp n) :
    ‖fderiv ℝ (pointwise n m (half_lt_of_half_add_one_lt hs) v) x‖ ≤
      (sobolevEmbeddingConst (Sp n) (s - 1)).toReal * (2 * Real.pi) * ‖v‖ := by
  have hK : 0 ≤ (sobolevEmbeddingConst (Sp n) (s - 1)).toReal * (2 * Real.pi) * ‖v‖ := by
    have := (sobolevEmbeddingConst (Sp n) (s - 1)).toReal_nonneg
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun e => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [fderiv_pointwise_apply hs v x e i, Real.norm_eq_abs]
  have hr : (n : ℝ) / 2 < s - 1 := by linarith
  calc |(toZeroAtInfty (E := Sp n) ℂ (finrank_lt (n := n) hr) (lineDerivCLM ℂ e (component i v)) x).re|
      ≤ (sobolevEmbeddingConst (Sp n) (s - 1)).toReal * ‖lineDerivCLM ℂ e (component i v)‖ :=
        abs_re_toZeroAtInfty_le hr _ x
    _ ≤ (sobolevEmbeddingConst (Sp n) (s - 1)).toReal * (2 * Real.pi * ‖e‖ * ‖component i v‖) :=
        mul_le_mul_of_nonneg_left (norm_lineDerivCLM_le _ _) ENNReal.toReal_nonneg
    _ ≤ (sobolevEmbeddingConst (Sp n) (s - 1)).toReal * (2 * Real.pi * ‖e‖ * ‖v‖) := by
        gcongr
        exact norm_component_le v i
    _ = (sobolevEmbeddingConst (Sp n) (s - 1)).toReal * (2 * Real.pi) * ‖v‖ * ‖e‖ := by ring

/-- If `(n : ℝ) / 2 + 1 < s`, then there exists `C : ℝ` such that `C` is nonnegative and for every
`v : 𝐇[n, m] s`, `lipNorm hs v` is bounded above by the nonnegative extended-real value of `C *
‖v‖`. -/
theorem exists_lipNorm_le (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : 𝐇[n, m] s, lipNorm hs v ≤ ENNReal.ofReal (C * ‖v‖) := by
  refine ⟨(sobolevEmbeddingConst (Sp n) (s - 1)).toReal * (2 * Real.pi), ?_, fun v => ?_⟩
  · have := (sobolevEmbeddingConst (Sp n) (s - 1)).toReal_nonneg
    positivity
  rw [lipNorm, eLpNorm_exponent_top
    ((contDiff_pointwise hs v).continuous_fderiv one_ne_zero).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => norm_fderiv_pointwise_le hs v x)

/-- Assume `(n : ℝ) / 2 + 1 < s₀`, `(n : ℝ) / 2 + 1 < s`, and `s₀ ≤ s`. Then `lipNorm hs₀
(inclusion _ h v)` equals `lipNorm hs v`. -/
theorem lipNorm_incl {s₀ : ℝ} (hs₀ : (n : ℝ) / 2 + 1 < s₀) (hs : (n : ℝ) / 2 + 1 < s)
    (h : s₀ ≤ s) (v : 𝐇[n, m] s) : lipNorm hs₀ (inclusion _ h v) = lipNorm hs v := by
  unfold lipNorm
  rw [pointwise_incl]

/-- `eLpNormEssSup (f + g) μ` is bounded above by `eLpNormEssSup f μ + eLpNormEssSup g μ`. -/
private theorem eLpNormEssSup_add_le_of_normed {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] (f g : α → E) :
    eLpNormEssSup (f + g) μ ≤ eLpNormEssSup f μ + eLpNormEssSup g μ :=
  eLpNormEssSup_add_le

/-- `lipNorm v ≤ lipNorm v' + C ‖v − v'‖`. -/
private theorem lipNorm_le_add (hs : (n : ℝ) / 2 + 1 < s) (v v' : 𝐇[n, m] s) :
    lipNorm hs v ≤ lipNorm hs v' + ENNReal.ofReal
      ((sobolevEmbeddingConst (Sp n) (s - 1)).toReal * (2 * Real.pi) * ‖v - v'‖) := by
  have h0 : (n : ℝ) / 2 < s := half_lt_of_half_add_one_lt hs
  have hsub : pointwise n m h0 v = pointwise n m h0 v' + pointwise n m h0 (v - v') := by
    funext x i
    simp only [pointwise, Pi.add_apply, map_sub, ZeroAtInftyContinuousMap.coe_sub, Pi.sub_apply,
      Complex.sub_re]
    ring
  have hD : fderiv ℝ (pointwise n m h0 v) =
      fderiv ℝ (pointwise n m h0 v') + fderiv ℝ (pointwise n m h0 (v - v')) := by
    funext x
    rw [hsub, Pi.add_apply]
    exact fderiv_add ((contDiff_pointwise hs v').differentiable one_ne_zero x)
      ((contDiff_pointwise hs (v - v')).differentiable one_ne_zero x)
  have hb := eLpNormEssSup_le_of_ae_bound (μ := volume)
    (ae_of_all _ fun x => norm_fderiv_pointwise_le hs (v - v') x)
  unfold lipNorm
  rw [eLpNorm_exponent_top ((contDiff_pointwise hs v).continuous_fderiv one_ne_zero).aestronglyMeasurable,
    eLpNorm_exponent_top ((contDiff_pointwise hs v').continuous_fderiv one_ne_zero).aestronglyMeasurable,
    hD]
  exact (eLpNormEssSup_add_le_of_normed _ _).trans (add_le_add le_rfl hb)

/-- `v ↦ ‖∇U‖_∞` is Lipschitz on `Hˢ`. -/
private theorem lipschitzWith_lipNorm (hs : (n : ℝ) / 2 + 1 < s) :
    LipschitzWith (Real.toNNReal ((sobolevEmbeddingConst (Sp n) (s - 1)).toReal * (2 * Real.pi)))
      (fun v : 𝐇[n, m] s => (lipNorm hs v).toReal) := by
  refine LipschitzWith.of_le_add_mul' _ fun v v' => ?_
  obtain ⟨C, -, hC⟩ := exists_lipNorm_le (m := m) hs
  have hne : lipNorm hs v' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC v')
  have hK : 0 ≤ (sobolevEmbeddingConst (Sp n) (s - 1)).toReal * (2 * Real.pi) * ‖v - v'‖ := by
    have := (sobolevEmbeddingConst (Sp n) (s - 1)).toReal_nonneg
    positivity
  rw [dist_eq_norm]
  calc (lipNorm hs v).toReal
      ≤ (lipNorm hs v' + ENNReal.ofReal
          ((sobolevEmbeddingConst (Sp n) (s - 1)).toReal * (2 * Real.pi) * ‖v - v'‖)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne, ENNReal.ofReal_ne_top⟩)
          (lipNorm_le_add hs v v')
    _ = _ := by rw [ENNReal.toReal_add hne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hK]

/-- If `IsSolutionOn a hs T w`, then `fun t => (lipNorm hs (w t : 𝐇[n, m] s)).toReal` is
continuous on `Icc 0 T`. -/
theorem IsSolutionOn.continuousOn_lipNorm {a : AffineCoeff n m} {hs : (n : ℝ) / 2 + 1 < s}
    {T : ℝ} {w : ℝ → 𝐇ᵣ[n, m] s} (h : IsSolutionOn a hs T w) :
    ContinuousOn (fun t => (lipNorm hs (w t : 𝐇[n, m] s)).toReal) (Icc 0 T) :=
  (lipschitzWith_lipNorm hs).continuous.comp_continuousOn
    (continuous_subtype_val.comp_continuousOn h.continuousOn)

end HyperbolicEquations.Quasilinear

end
