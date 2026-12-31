import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Leibniz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic

/-!
# Nonnegative test functions

Nonnegative Sobolev functions, cut off inside an open set, are limits of nonnegative test functions.
This extends the weak formulation of an elliptic inequality from smooth test functions to
functions such as `η² (u − k)₊`.

## Main results

* `exists_testFunction_nonneg_tendsto`: for `g ≥ 0` in `W^{1,p}(E)` and a smooth cutoff `χ ≥ 0` with
  compact support in `Ω`, the product `χ g` is a limit in `W^{1,p}(Ω)` of nonnegative test
  functions.

## Implementation notes

The approximations are `χ (ρ_ε ⋆ g)`: mollification keeps the sign, and the cutoff keeps the
support inside `Ω`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapters 7 and 8.
-/

open MeasureTheory TopologicalSpace Filter Set
open scoped Distributions ENNReal Topology Convolution ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} {g χ : E → ℝ}

/-- **Nonnegative approximation**: if `g ≥ 0` is in `W^{1,p}(E)`, `1 ≤ p < ∞`, and `χ ≥ 0` is smooth
with compact support in `Ω`, then nonnegative test functions on `Ω` converge to `χ g` in `Lᵖ(Ω)`,
with their differentials converging to the weak differential of `χ g`. -/
theorem exists_testFunction_nonneg_tendsto (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hg : MemWkp μ ⊤ p 1 g)
    (hg0 : ∀ x, 0 ≤ g x) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ Ω) (hχ0 : ∀ x, 0 ≤ χ x) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ), (∀ n x, 0 ≤ φ n x) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ φ n x - χ x * g x) p (μ.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ fderiv ℝ (φ n) x -
        weakFDeriv μ Ω (fun x ↦ χ x * g x) x) p (μ.restrict Ω)) atTop (𝓝 0) := by
  set ρ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  set G : ℕ → E → ℝ := fun n ↦ (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g
  have hGs (n : ℕ) : ContDiff ℝ ∞ (G n) := hg.contDiff_normed_convolution hp (ρ n)
  have hG0 (n : ℕ) (x : E) : 0 ≤ G n x :=
    integral_nonneg fun t ↦ mul_nonneg ((ρ n).nonneg_normed t) (hg0 _)
  have hD := hg.hasWeakFDeriv_weakFDeriv le_rfl
  set Dg := weakFDeriv μ ⊤ g
  have hgL : MemLp g p μ := by simpa using hg.memLp
  have hDL : MemLp Dg p μ := by simpa using hg.memLp_weakFDeriv le_rfl
  have hGD (n : ℕ) (x : E) : fderiv ℝ (G n) x =
      ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Dg) x :=
    hD.fderiv_normed_convolution (ρ n) (by simp)
  have h0 : Tendsto (fun n ↦ eLpNorm (G n - g) p μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_normed_convolution_sub hρ hp hp' hgL
  have h1 : Tendsto (fun n ↦ eLpNorm (fderiv ℝ (G n) - Dg) p μ) atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_normed_convolution_sub hρ hp hp' hDL).congr fun n ↦ ?_
    rw [← funext (hGD n)]
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hDχ : Continuous (fderiv ℝ χ) := hχ1.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨M', hM'⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous hDχ
  have hGm (n : ℕ) : AEStronglyMeasurable (G n - g) (μ.restrict Ω) :=
    ((hGs n).continuous.aestronglyMeasurable.sub hgL.aestronglyMeasurable).restrict
  have hDm (n : ℕ) : AEStronglyMeasurable (fderiv ℝ (G n) - Dg) (μ.restrict Ω) :=
    (((hGs n).continuous_fderiv (by simp)).aestronglyMeasurable.sub
      hDL.aestronglyMeasurable).restrict
  have hzero {a b : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (ha : Tendsto a atTop (𝓝 0))
      (hb : ∀ n, b n ≤ c * a n) : Tendsto b atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul ha (.inr hc)) (fun _ ↦ zero_le) hb
  have hA : Tendsto (fun n ↦ eLpNorm (fun x ↦ χ x * (G n - g) x) p (μ.restrict Ω)) atTop
      (𝓝 0) := by
    refine hzero (c := ENNReal.ofReal M) ENNReal.ofReal_ne_top h0 fun n ↦ ?_
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hχ.continuous.aestronglyMeasurable.mul (hGm n)) (ae_of_all _ fun x ↦ ?_) p).trans
      (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hB : Tendsto (fun n ↦ eLpNorm (fun x ↦ χ x • (fderiv ℝ (G n) - Dg) x) p
      (μ.restrict Ω)) atTop (𝓝 0) := by
    refine hzero (c := ENNReal.ofReal M) ENNReal.ofReal_ne_top h1 fun n ↦ ?_
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hχ.continuous.aestronglyMeasurable.smul (hDm n)) (ae_of_all _ fun x ↦ ?_) p).trans
      (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    rw [Pi.smul_apply', norm_smul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hC : Tendsto (fun n ↦ eLpNorm (fun x ↦ (G n - g) x • fderiv ℝ χ x) p
      (μ.restrict Ω)) atTop (𝓝 0) := by
    refine hzero (c := ENNReal.ofReal M') ENNReal.ofReal_ne_top h0 fun n ↦ ?_
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hGm n).smul hDχ.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_) p).trans
      (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    rw [Pi.smul_apply', norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM' x) (norm_nonneg _)
  refine ⟨fun n ↦ ⟨fun x ↦ χ x * G n x, hχ.mul (hGs n), hχc.mul_right,
    (tsupport_mul_subset_left).trans hχΩ⟩, fun n x ↦ mul_nonneg (hχ0 x) (hG0 n x), ?_, ?_⟩
  · refine hA.congr fun n ↦ ?_
    congr 1
    funext x
    exact mul_sub _ _ _
  · have hW := (hD.mono (le_top : Ω ≤ ⊤)).weakFDeriv_smul_of_contDiffOn hχ1.contDiffOn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hB.add hC) (fun _ ↦ zero_le) fun n ↦ ?_
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_add_le hp)
    filter_upwards [hW] with x hx
    have hf : fderiv ℝ (fun x ↦ χ x * G n x) x = χ x • fderiv ℝ (G n) x + G n x • fderiv ℝ χ x :=
      fderiv_fun_mul (hχ1.differentiable one_ne_zero x) ((hGs n).differentiable (by simp) x)
    change fderiv ℝ (fun x ↦ χ x * G n x) x - _ = _
    simp only [smul_eq_mul] at hx
    rw [hf, hx]
    ext v
    simp
    ring

end EllipticRegularity
