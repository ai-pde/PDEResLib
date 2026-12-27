import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Basic

/-!
# Hölder pairings with functions of `W₀^{1,p}(Ω)`

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `Ω ⊆ E` open (no boundedness or regularity), `1 ≤ p < n` and `p* = np/(n - p)`. Combining
Hölder's inequality with the Gagliardo–Nirenberg–Sobolev inequality
`‖v‖_{L^{p*}(Ω)} ≤ C ‖Dv‖_{Lᵖ(Ω)}` on `W₀^{1,p}(Ω)` gives the standard bounds for lower-order
terms with unbounded coefficients (for `p = 2`, `n ≥ 3`: data in `L^{2n/(n+2)}`, potentials in
`L^{n/2}`, drifts in `Lⁿ`):

* data: `‖f v‖_{L¹(Ω)} ≤ ‖f‖_{Lʳ(Ω)} C ‖Dv‖_{Lᵖ(Ω)}` for `1/r + 1/p* = 1`;
* potentials: `‖V u w‖_{L¹(Ω)} ≤ ‖V‖_{Lˢ(Ω)} (C ‖Du‖_{Lᵖ(Ω)}) (C ‖Dw‖_{Lᵖ(Ω)})` for
  `1/s + 2/p* = 1`;
* drifts: `‖Du(b) w‖_{L¹(Ω)} ≤ ‖b‖_{Lˢ(Ω)} ‖Du‖_{Lᵖ(Ω)} C ‖Dw‖_{Lᵖ(Ω)}` for
  `1/s + 1/p + 1/p* = 1`, `b : E → E` a vector field;
* the functional `v ↦ ∫_Ω f v` is an element of `H^{-1}(Ω)` for `f ∈ Lʳ(Ω)`, `1/r + 1/2* = 1`.

The constant `C` is Mathlib's Gagliardo–Nirenberg–Sobolev constant
`SNormLESNormFDerivOfEqConst F μ p`, independent of `Ω`.

## Main results

* `PDEResLib.MemWkpZero.eLpNorm_smul_le`, `PDEResLib.MemWkpZero.integrableOn_smul`: data.
* `PDEResLib.MemWkpZero.eLpNorm_mul_mul_le`: potentials.
* `PDEResLib.MemWkpZero.eLpNorm_weakFDeriv_apply_mul_le`: drifts.
* `PDEResLib.exists_h1Neg_eq_setIntegral`: `v ↦ ∫_Ω f v` as an element of `H^{-1}(Ω)`, with
  `‖ℓ‖ ≤ ‖f‖_{Lʳ(Ω)} C`.

## Implementation notes

The Hölder exponents are given by Mathlib's `ENNReal.HolderTriple` instances, so that Mathlib's
Hölder inequality `MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm` applies directly; the
Sobolev conjugate is `PDEResLib.sobolevConjugate`.
-/

open MeasureTheory Set Filter Topology Module TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p : ℝ≥0}

/-- **Data paired with `W₀^{1,p}(Ω; F)`**: for `1 ≤ p < n`, `1/r + 1/p* = 1`, `v ∈ W₀^{1,p}(Ω; F)`
and `f` a.e. strongly measurable on `Ω`, `‖f v‖_{L¹(Ω)} ≤ ‖f‖_{Lʳ(Ω)} C ‖Dv‖_{Lᵖ(Ω)}`. -/
theorem MemWkpZero.eLpNorm_smul_le {r : ℝ≥0∞}
    [ENNReal.HolderTriple r (sobolevConjugate (finrank ℝ E) p) 1] {v : E → F}
    (hv : MemWkpZero μ Ω p 1 v) (hp : 1 ≤ p) (hpn : p < finrank ℝ E) {f : E → ℝ}
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    eLpNorm (fun x => f x • v x) 1 (μ.restrict Ω) ≤ eLpNorm f r (μ.restrict Ω) *
      (SNormLESNormFDerivOfEqConst F μ p *
        eLpNorm (weakIteratedFDeriv μ Ω 1 v) p (μ.restrict Ω)) := by
  have hH := eLpNorm_smul_le_mul_eLpNorm (p := r)
    (q := (sobolevConjugate (finrank ℝ E) p : ℝ≥0∞)) (r := 1) hf hv.memLp.aestronglyMeasurable
  exact hH.trans (mul_le_mul_right
    (hv.eLpNorm_le_eLpNorm_weakIteratedFDeriv_sobolevConjugate hp hpn) _)

/-- Integrability of the pairing: for `f ∈ Lʳ(Ω)`, `1/r + 1/p* = 1`, and `v ∈ W₀^{1,p}(Ω; F)`,
`1 ≤ p < n`, the function `f v` is integrable on `Ω`. -/
theorem MemWkpZero.integrableOn_smul {r : ℝ≥0∞}
    [ENNReal.HolderTriple r (sobolevConjugate (finrank ℝ E) p) 1] {v : E → F}
    (hv : MemWkpZero μ Ω p 1 v) (hp : 1 ≤ p) (hpn : p < finrank ℝ E) {f : E → ℝ}
    (hf : MemLp f r (μ.restrict Ω)) : IntegrableOn (fun x => f x • v x) Ω μ := by
  refine memLp_one_iff_integrable.1 ?_
  refine (hv.eLpNorm_smul_le hp hpn hf.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_))
  exact (hv.memWkp.memLp_weakIteratedFDeriv le_rfl).eLpNorm_lt_top

/-- **Potentials paired with `W₀^{1,p}(Ω)`**: for `1 ≤ p < n`, `1/s + 1/p* = 1/t`,
`1/t + 1/p* = 1` (for `p = 2`: `s = n/2`), `u, w ∈ W₀^{1,p}(Ω)` and `V` a.e. strongly measurable
on `Ω`, `‖V u w‖_{L¹(Ω)} ≤ ‖V‖_{Lˢ(Ω)} (C ‖Du‖_{Lᵖ(Ω)}) (C ‖Dw‖_{Lᵖ(Ω)})`. -/
theorem MemWkpZero.eLpNorm_mul_mul_le {s t : ℝ≥0∞}
    [ENNReal.HolderTriple s (sobolevConjugate (finrank ℝ E) p) t]
    [ENNReal.HolderTriple t (sobolevConjugate (finrank ℝ E) p) 1] {u w : E → ℝ}
    (hu : MemWkpZero μ Ω p 1 u) (hw : MemWkpZero μ Ω p 1 w) (hp : 1 ≤ p)
    (hpn : p < finrank ℝ E) {V : E → ℝ} (hV : AEStronglyMeasurable V (μ.restrict Ω)) :
    eLpNorm (fun x => V x * u x * w x) 1 (μ.restrict Ω) ≤ eLpNorm V s (μ.restrict Ω) *
      (SNormLESNormFDerivOfEqConst ℝ μ p * eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω)) *
      (SNormLESNormFDerivOfEqConst ℝ μ p * eLpNorm (weakIteratedFDeriv μ Ω 1 w) p (μ.restrict Ω))
    := by
  set q : ℝ≥0∞ := (sobolevConjugate (finrank ℝ E) p : ℝ≥0∞)
  have h1 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := s) (q := q) (r := t)
    (fun a b : ℝ => a * b) 1 (continuous_fst.mul continuous_snd)
    hV hu.memLp.aestronglyMeasurable (ae_of_all _ fun x => by simp [norm_mul])
  have h2 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := t) (q := q) (r := 1)
    (fun a b : ℝ => a * b) 1 (continuous_fst.mul continuous_snd)
    (hV.mul hu.memLp.aestronglyMeasurable) hw.memLp.aestronglyMeasurable
    (ae_of_all _ fun x => by simp [norm_mul])
  rw [ENNReal.coe_one, one_mul] at h1 h2
  refine h2.trans ?_
  gcongr
  · exact h1.trans (mul_le_mul_right
      (hu.eLpNorm_le_eLpNorm_weakIteratedFDeriv_sobolevConjugate hp hpn) _)
  · exact hw.eLpNorm_le_eLpNorm_weakIteratedFDeriv_sobolevConjugate hp hpn

/-- **Drifts paired with `W₀^{1,p}(Ω)`**: for `1 ≤ p < n`, `1/s + 1/p = 1/t`, `1/t + 1/p* = 1`
(for `p = 2`: `s = n`), a vector field `b : E → E` a.e. strongly measurable on `Ω` and
`u, w ∈ W₀^{1,p}(Ω)`, `‖Du(b) w‖_{L¹(Ω)} ≤ ‖b‖_{Lˢ(Ω)} ‖Du‖_{Lᵖ(Ω)} C ‖Dw‖_{Lᵖ(Ω)}`. -/
theorem MemWkpZero.eLpNorm_weakFDeriv_apply_mul_le {s t : ℝ≥0∞}
    [ENNReal.HolderTriple s p t] [ENNReal.HolderTriple t (sobolevConjugate (finrank ℝ E) p) 1]
    {u w : E → ℝ} (hu : MemWkpZero μ Ω p 1 u) (hw : MemWkpZero μ Ω p 1 w) (hp : 1 ≤ p)
    (hpn : p < finrank ℝ E) {b : E → E} (hb : AEStronglyMeasurable b (μ.restrict Ω)) :
    eLpNorm (fun x => weakFDeriv μ Ω u x (b x) * w x) 1 (μ.restrict Ω) ≤
      eLpNorm b s (μ.restrict Ω) * eLpNorm (weakIteratedFDeriv μ Ω 1 u) p (μ.restrict Ω) *
        (SNormLESNormFDerivOfEqConst ℝ μ p *
          eLpNorm (weakIteratedFDeriv μ Ω 1 w) p (μ.restrict Ω)) := by
  set q : ℝ≥0∞ := (sobolevConjugate (finrank ℝ E) p : ℝ≥0∞)
  have hDu : AEStronglyMeasurable (weakFDeriv μ Ω u) (μ.restrict Ω) :=
    (hu.memWkp.memLp_weakFDeriv le_rfl).aestronglyMeasurable
  have hEval := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous
  have h1 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := s) (q := (p : ℝ≥0∞)) (r := t)
    (fun y (A : E →L[ℝ] ℝ) => A y) 1 (hEval.comp continuous_swap) hb hDu
    (ae_of_all _ fun x => by simpa [mul_comm] using (weakFDeriv μ Ω u x).le_opNorm (b x))
  have h2 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := t) (q := q) (r := 1)
    (fun a c : ℝ => a * c) 1 (continuous_fst.mul continuous_snd)
    (hEval.comp_aestronglyMeasurable (hDu.prodMk hb)) hw.memLp.aestronglyMeasurable
    (ae_of_all _ fun x => by simp [norm_mul])
  rw [ENNReal.coe_one, one_mul] at h1 h2
  refine h2.trans ?_
  gcongr
  · rw [← eLpNormWithoutMeasurability_eq
      (hu.memWkp.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable, ← eLpNorm_weakFDeriv,
      eLpNormWithoutMeasurability_eq hDu]
    exact h1
  · exact hw.eLpNorm_le_eLpNorm_weakIteratedFDeriv_sobolevConjugate hp hpn

section Bundled

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {ν : Measure E₂} [ν.IsAddHaarMeasure] {U : Opens E₂}

/-- **Data in `H^{-1}(Ω)`**: for `n > 2`, `1/r + 1/2* = 1` (`r = 2n/(n + 2)`) and `f ∈ Lʳ(Ω)`, any
open `Ω`, the functional `v ↦ ∫_Ω f v` is an element `ℓ` of `H^{-1}(Ω) = H¹₀(Ω)'` with
`‖ℓ‖ ≤ ‖f‖_{Lʳ(Ω)} C`. -/
theorem exists_h1Neg_eq_setIntegral {r : ℝ≥0∞}
    [ENNReal.HolderTriple r (sobolevConjugate (finrank ℝ E₂) 2) 1]
    (hn : (2 : ℝ≥0) < finrank ℝ E₂) {f : E₂ → ℝ} (hf : MemLp f r (ν.restrict U)) :
    ∃ ℓ : H1Neg ν U ℝ,
      (∀ v : H1Zero ν U ℝ, ℓ v = ∫ x in U, f x * (v : WkpSpace ν U 2 1 ℝ) x ∂ν) ∧
      ‖ℓ‖ ≤ (eLpNorm f r (ν.restrict U)).toReal * SNormLESNormFDerivOfEqConst ℝ ν 2 := by
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := rfl
  have hmem : ∀ v : H1Zero ν U ℝ, MemWkpZero ν U ((2 : ℝ≥0) : ℝ≥0∞) 1
      (v : WkpSpace ν U 2 1 ℝ) := fun v => by rw [h2]; exact mem_WkpZero_iff.1 v.2
  have hint : ∀ v : H1Zero ν U ℝ,
      IntegrableOn (fun x => f x * (v : WkpSpace ν U 2 1 ℝ) x) U ν := fun v => by
    simpa only [smul_eq_mul] using (hmem v).integrableOn_smul (r := r) (by norm_num) hn hf
  set C := SNormLESNormFDerivOfEqConst ℝ ν 2
  set L : H1Zero ν U ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∫ x in U, f x * (v : WkpSpace ν U 2 1 ℝ) x ∂ν
      map_add' := fun u v => by
        have hae : ((u + v : H1Zero ν U ℝ) : WkpSpace ν U 2 1 ℝ) =ᵐ[ν.restrict U]
            fun x => (u : WkpSpace ν U 2 1 ℝ) x + (v : WkpSpace ν U 2 1 ℝ) x :=
          Lp.coeFn_add (u : WkpSpace ν U 2 1 ℝ).toLp (v : WkpSpace ν U 2 1 ℝ).toLp
        rw [← integral_add (hint u) (hint v)]
        exact integral_congr_ae (hae.mono fun x hx => by simp only [hx, mul_add])
      map_smul' := fun c v => by
        have hae : ((c • v : H1Zero ν U ℝ) : WkpSpace ν U 2 1 ℝ) =ᵐ[ν.restrict U]
            fun x => c * (v : WkpSpace ν U 2 1 ℝ) x :=
          Lp.coeFn_smul c (v : WkpSpace ν U 2 1 ℝ).toLp
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (hae.mono fun x hx => by simp only [hx]; ring) }
  have hbound : ∀ v : H1Zero ν U ℝ,
      ‖L v‖ ≤ (eLpNorm f r (ν.restrict U)).toReal * C * ‖v‖ := by
    intro v
    have hD := (hmem v).memWkp.memLp_weakIteratedFDeriv (j := 1) le_rfl
    have hle := (hmem v).eLpNorm_smul_le (r := r) (by norm_num) hn hf.aestronglyMeasurable
    simp only [smul_eq_mul] at hle
    have hfin : eLpNorm f r (ν.restrict U) *
        (C * eLpNorm (weakIteratedFDeriv ν U 1 (v : WkpSpace ν U 2 1 ℝ)) (2 : ℝ≥0)
          (ν.restrict U)) ≠ ⊤ :=
      ENNReal.mul_ne_top hf.eLpNorm_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hD.eLpNorm_ne_top)
    have hnorm := WkpSpace.toReal_eLpNorm_le_norm (v : WkpSpace ν U 2 1 ℝ) (j := 1) le_rfl
    calc ‖L v‖ ≤ (∫⁻ x in U, ENNReal.ofReal ‖f x * (v : WkpSpace ν U 2 1 ℝ) x‖ ∂ν).toReal :=
          norm_integral_le_lintegral_norm _
      _ = (eLpNorm (fun x => f x * (v : WkpSpace ν U 2 1 ℝ) x) 1 (ν.restrict U)).toReal := by
          have hm : AEStronglyMeasurable (fun x => f x * (v : WkpSpace ν U 2 1 ℝ) x)
              (ν.restrict U) :=
            hf.aestronglyMeasurable.mul (hmem v).memLp.aestronglyMeasurable
          rw [eLpNorm_one_eq_lintegral_eNorm hm]
          simp_rw [ofReal_norm]
      _ ≤ (eLpNorm f r (ν.restrict U) * (C * eLpNorm (weakIteratedFDeriv ν U 1
            (v : WkpSpace ν U 2 1 ℝ)) (2 : ℝ≥0) (ν.restrict U))).toReal :=
          ENNReal.toReal_mono hfin hle
      _ = (eLpNorm f r (ν.restrict U)).toReal * C * (eLpNorm (weakIteratedFDeriv ν U 1
            (v : WkpSpace ν U 2 1 ℝ)) 2 (ν.restrict U)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, h2]; ring
      _ ≤ _ := by
          gcongr
          exact hnorm
  refine ⟨L.mkContinuous _ hbound, fun v => rfl, ?_⟩
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end Bundled

end PDEResLib
