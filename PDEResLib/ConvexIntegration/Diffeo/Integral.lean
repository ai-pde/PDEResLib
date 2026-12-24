import PDEResLib.ConvexIntegration.Diffeo.Basic
import PDEResLib.ConvexIntegration.Torus.LpNorm

/-!
# Integrals and `L^p` norms on the torus are invariant under volume-preserving diffeomorphisms

For `Φ : SDiff ι` and a periodic function `f`,

  `∫_{𝕋} f(Φ x) dx = ∫_{𝕋} f(x) dx`,   `‖f ∘ Φ‖_{L^p(𝕋)} = ‖f‖_{L^p(𝕋)}`  (`p < ∞`).

This is the first half of Lemma 3.3 of Modena–Székelyhidi (2019) and the change of variables used
throughout their Section 3. The proof is a fundamental-domain argument: `Φ` preserves Lebesgue
measure on `ℝ^ι` (`SDiff.measurePreserving`), so `∫_{cube} f ∘ Φ = ∫_{Φ(cube)} f`, and
`Φ(cube) = Ψ⁻¹(cube)` is again a fundamental domain of `ℤ^ι` because `Ψ` commutes with the lattice
(`SDiff.isAddFundamentalDomain_preimage_cube`, from Mathlib's
`IsAddFundamentalDomain.preimage_of_equiv`); integrals of periodic functions over fundamental
domains agree. It generalizes the translation and dilation invariance of `Torus/Basic.lean` and
`Torus/LpNorm.lean`.

Main declarations:

* `SDiff.setLIntegral_cube_comp`, `SDiff.integral_comp`, `SDiff.eLpNorm_comp`: the invariances;
* `SDiff.integral_mul_comp`: `∫ f · (g ∘ Φ) = ∫ (f ∘ Ψ) · g`, the form used to reduce the
  `Φ`-versions of the oscillation lemmas to the `Φ = id` ones;
* `SDiff.supNorm_comp`, `SDiff.supNorm_fderiv_comp_le`, `SDiff.eLpNorm_fderiv_comp_le`:
  `‖f ∘ Φ‖_{C⁰} = ‖f‖_{C⁰}`, `‖D(f ∘ Φ)‖_{C⁰} ≤ ‖Df‖_{C⁰} ‖DΦ‖_{C⁰}` and
  `‖D(f ∘ Φ)‖_{L^p} ≤ ‖DΦ‖_{C⁰} ‖Df‖_{L^p}` (Lemma 3.3 for `k = 1`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Torus

namespace SDiff

variable {ι : Type*} [Fintype ι] (Φ : SDiff ι)

/-- `Φ(cube) = Ψ⁻¹(cube)` is a fundamental domain of the lattice. -/
theorem isAddFundamentalDomain_preimage_cube :
    IsAddFundamentalDomain (lattice ι) (Φ.invFun ⁻¹' cube ι) volume :=
  isAddFundamentalDomain_cube.preimage_of_equiv Φ.measurePreserving_invFun.quasiMeasurePreserving
    Function.bijective_id fun z x => Φ.symm.apply_vadd z x

/-- `Φ ⁻¹' (Φ.invFun ⁻¹' cube ι)` equals `cube ι`. -/
theorem preimage_preimage_cube : Φ ⁻¹' (Φ.invFun ⁻¹' cube ι) = cube ι := by
  ext x; simp

/-- **Invariance of the lower Lebesgue integral**: `∫⁻_{𝕋} f ∘ Φ = ∫⁻_{𝕋} f` for periodic `f`. -/
theorem setLIntegral_cube_comp {f : (ι → ℝ) → ℝ≥0∞} (hf : IsPeriodic f) :
    ∫⁻ x in cube ι, f (Φ x) = ∫⁻ x in cube ι, f x := by
  have h := Φ.measurePreserving.setLIntegral_comp_preimage_emb Φ.measurableEmbedding f
    (Φ.invFun ⁻¹' cube ι)
  rw [Φ.preimage_preimage_cube] at h
  rw [h]
  exact Φ.isAddFundamentalDomain_preimage_cube.setLIntegral_eq isAddFundamentalDomain_cube f
    hf.lattice_vadd

variable {E : Type*} [NormedAddCommGroup E]

/-- **Invariance of the integral**: `∫_{𝕋} f ∘ Φ = ∫_{𝕋} f` for periodic `f` (both sides vanish
when `f` is not integrable on the torus). -/
theorem integral_comp [NormedSpace ℝ E] {f : (ι → ℝ) → E} (hf : IsPeriodic f) :
    ∫ x, f (Φ x) ∂(vol ι) = ∫ x, f x ∂(vol ι) := by
  have h := Φ.measurePreserving.setIntegral_preimage_emb Φ.measurableEmbedding f
    (Φ.invFun ⁻¹' cube ι)
  rw [Φ.preimage_preimage_cube] at h
  rw [h]
  exact Φ.isAddFundamentalDomain_preimage_cube.setIntegral_eq isAddFundamentalDomain_cube
    hf.lattice_vadd

/-- **Invariance of the `L^p` norm** (Lemma 3.3, `k = 0`): `‖f ∘ Φ‖_{L^p} = ‖f‖_{L^p}` for
periodic `f` and `p < ∞`. -/
theorem eLpNorm_comp {f : (ι → ℝ) → E} (hf : IsPeriodic f) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    PDEResLib.eLpNormWithoutMeasurability (fun x => f (Φ x)) p (vol ι) =
      PDEResLib.eLpNormWithoutMeasurability f p (vol ι) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [PDEResLib.eLpNormWithoutMeasurability]
  simp only [PDEResLib.eLpNormWithoutMeasurability_eq_lintegral hp0 hp]
  congr 1
  exact Φ.setLIntegral_cube_comp (hf.comp' fun v => ‖v‖ₑ ^ p.toReal)

/-- Invariance of the Mathlib seminorm for a continuous periodic function. -/
theorem eLpNorm_comp_of_continuous {f : (ι → ℝ) → E} (hf : IsPeriodic f)
    (hc : Continuous f) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    eLpNorm (fun x => f (Φ x)) p (vol ι) = eLpNorm f p (vol ι) := by
  have hm : AEStronglyMeasurable (fun x => f (Φ x)) (vol ι) :=
    (hc.comp Φ.continuous).aestronglyMeasurable
  rw [← PDEResLib.eLpNormWithoutMeasurability_eq hm,
    ← PDEResLib.eLpNormWithoutMeasurability_eq hc.aestronglyMeasurable]
  exact Φ.eLpNorm_comp hf hp

/-- `∫ f · (g ∘ Φ) = ∫ (f ∘ Ψ) · g` for periodic `f`, `g`. -/
theorem integral_mul_comp {f g : (ι → ℝ) → ℝ} (hf : IsPeriodic f) (hg : IsPeriodic g) :
    ∫ x, f x * g (Φ x) ∂(vol ι) = ∫ y, f (Φ.invFun y) * g y ∂(vol ι) := by
  have h := Φ.integral_comp ((Φ.symm.isPeriodic_comp hf).mul hg)
  simpa using h

/-! ### Sup norms and derivatives of compositions -/

/-- `‖f ∘ Φ‖_{C⁰} = ‖f‖_{C⁰}`. -/
theorem supNorm_comp (f : (ι → ℝ) → E) : supNorm (fun x => f (Φ x)) = supNorm f :=
  Φ.surjective.iSup_comp fun y => ‖f y‖

variable [NormedSpace ℝ E]

/-- The chain rule `D(f ∘ Φ)(x) = Df(Φ x) ∘ DΦ(x)`. -/
theorem fderiv_comp_apply {f : (ι → ℝ) → E} (hf : Differentiable ℝ f) (x : ι → ℝ) :
    fderiv ℝ (fun x => f (Φ x)) x = (fderiv ℝ f (Φ x)).comp (fderiv ℝ Φ x) :=
  fderiv_comp x (hf (Φ x)) (Φ.differentiable x)

/-- `‖D(f ∘ Φ)(x)‖ ≤ ‖DΦ‖_{C⁰} ‖Df(Φ x)‖`. -/
theorem norm_fderiv_comp_le {f : (ι → ℝ) → E} (hf : Differentiable ℝ f) (x : ι → ℝ) :
    ‖fderiv ℝ (fun x => f (Φ x)) x‖ ≤ Φ.normD * ‖fderiv ℝ f (Φ x)‖ := by
  rw [Φ.fderiv_comp_apply hf x, mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (Φ.norm_fderiv_le x) (norm_nonneg _))

/-- `‖D(f ∘ Φ)‖_{C⁰} ≤ ‖Df‖_{C⁰} ‖DΦ‖_{C⁰}` for `C¹` periodic `f`. -/
theorem supNorm_fderiv_comp_le {f : (ι → ℝ) → E} (hf : IsPeriodic f) (hfc : ContDiff ℝ 1 f) :
    supNorm (fderiv ℝ fun x => f (Φ x)) ≤ supNorm (fderiv ℝ f) * Φ.normD := by
  have hd : Differentiable ℝ f := hfc.differentiable one_ne_zero
  refine supNorm_le (mul_nonneg (supNorm_nonneg _) Φ.normD_nonneg) fun x => ?_
  refine (Φ.norm_fderiv_comp_le hd x).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hf.fderiv.norm_le_supNorm (hfc.continuous_fderiv one_ne_zero) (Φ x)) Φ.normD_nonneg

/-- **Lemma 3.3, `k = 1`**: `‖D(f ∘ Φ)‖_{L^p} ≤ ‖DΦ‖_{C⁰} ‖Df‖_{L^p}` for `C¹` periodic `f`,
`p < ∞`. -/
theorem eLpNorm_fderiv_comp_le {f : (ι → ℝ) → E} (hf : IsPeriodic f) (hfc : ContDiff ℝ 1 f)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    eLpNorm (fderiv ℝ fun x => f (Φ x)) p (vol ι)
      ≤ ENNReal.ofReal Φ.normD * eLpNorm (fderiv ℝ f) p (vol ι) := by
  have hd : Differentiable ℝ f := hfc.differentiable one_ne_zero
  have hc := (hfc.comp (Φ.contDiff.of_le (by simp))).continuous_fderiv one_ne_zero
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := vol ι) hc.aestronglyMeasurable
    (Eventually.of_forall fun x => Φ.norm_fderiv_comp_le hd x) p
  rwa [Φ.eLpNorm_comp_of_continuous hf.fderiv (hfc.continuous_fderiv one_ne_zero) hp] at h

end SDiff

end Torus
