import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.Basic
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.TestFunctions
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Zero

/-!
# Testing a weak inequality with Sobolev functions

The weak formulation of `−∇·(A ∇u) + b·∇u ≤ f − ∇·F` is stated for smooth test functions. Here it is
extended to the test functions `ψ w`, where `w ≥ 0` is in `H¹(Ω)` and `ψ ≥ 0` is smooth with compact
support in `Ω`.

## Main results

* `IsWeakSubsolution.integral_le_smul_of_embedding`: the weak inequality tested with `ψ w`, with the
  differential of `ψ w` written out as `ψ Dw + w Dψ`.
* `IsWeakSubsolution.integral_le_smul`: the case of square integrable data.
* `tendsto_integral_bilin`: continuity of integrals of bilinear expressions.

## Implementation notes

The data `F` is square integrable and `f ∈ L^q(Ω)`, where `W₀^{1,2}(Ω)` embeds in the dual space of
`L^q(Ω)`. Then both sides of the inequality are continuous in the test function for the norm of
`H¹(Ω)`, and the result follows from the approximation by nonnegative test functions,
`exists_testFunction_nonneg_tendsto`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory TopologicalSpace Filter Set
open scoped Distributions ENNReal NNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-- Integrals of a bounded bilinear expression are continuous in the first factor, for a
Hölder pair of exponents `r`, `q`. -/
theorem tendsto_integral_bilin {X V W : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r q : ℝ≥0∞} [ENNReal.HolderTriple r q 1]
    (L : V →L[ℝ] W →L[ℝ] ℝ) {h : X → W} (hh : MemLp h q ν) {φ : ℕ → X → V} {v : X → V}
    (hφ : ∀ n, MemLp (φ n) r ν) (hv : MemLp v r ν)
    (ht : Tendsto (fun n ↦ eLpNorm (fun x ↦ φ n x - v x) r ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, L (φ n x) (h x) ∂ν) atTop (𝓝 (∫ x, L (v x) (h x) ∂ν)) := by
  refine tendsto_integral_of_L1' _ (.of_forall fun n ↦
    memLp_one_iff_integrable.1 (L.memLp_of_bilin 1 (hφ n) hh)) ?_
  have hb (n : ℕ) : eLpNorm ((fun x ↦ L (φ n x) (h x)) - fun x ↦ L (v x) (h x)) 1 ν ≤
      ‖L‖₊ * eLpNorm (fun x ↦ φ n x - v x) r ν * eLpNorm h q ν := by
    have he : ((fun x ↦ L (φ n x) (h x)) - fun x ↦ L (v x) (h x)) =
        fun x ↦ L (φ n x - v x) (h x) := by
      funext x
      simp
    rw [he]
    exact eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a c ↦ L a c) ‖L‖₊ L.continuous₂
      ((hφ n).sub hv).aestronglyMeasurable hh.aestronglyMeasurable
      (ae_of_all _ fun x ↦ L.le_opNorm₂ _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hb
  have h1 := ENNReal.Tendsto.const_mul (a := (‖L‖₊ : ℝ≥0∞)) ht (.inr ENNReal.coe_ne_top)
  simpa using ENNReal.Tendsto.mul_const h1 (.inr hh.eLpNorm_ne_top)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E} {b : E → E} {f : E → ℝ}
  {F : E → E} {u w ψ : E → ℝ} {lam Lam B : ℝ}

/-- The flux `A ∇u` of an `H¹` function is square integrable. -/
theorem IsEllipticCoeff.memLp_flux (hA : IsEllipticCoeff Ω lam Lam A)
    (hu : MemWkp volume Ω 2 1 u) :
    MemLp (fun x ↦ A x (weakGrad Ω u x)) 2 (volume.restrict Ω) :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).memLp_of_bilin 2
    (memLp_top_of_bound hA.aestronglyMeasurable Lam hA.upper)
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (hu.memLp_weakFDeriv le_rfl))

/-- The drift term `b·∇u` of an `H¹` function is square integrable for a bounded drift. -/
theorem memLp_drift (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hu : MemWkp volume Ω 2 1 u) :
    MemLp (fun x ↦ weakFDeriv volume Ω u x (b x)) 2 (volume.restrict Ω) :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 2 (hu.memLp_weakFDeriv le_rfl)
    (memLp_top_of_bound hb B hB)

/-- **Testing a weak subsolution with `ψ w`**, where `w ≥ 0` is in `H¹(Ω)` and `ψ ≥ 0` is smooth
with compact support in `Ω`, for data `f ∈ L^q(Ω)` such that `W₀^{1,2}(Ω)` embeds in the dual space
`L^r(Ω)`. The differential of `ψ w` is `ψ Dw + w Dψ`. -/
theorem IsWeakSubsolution.integral_le_smul_of_embedding {r q : ℝ≥0∞} [ENNReal.HolderTriple r q 1]
    {S : ℝ≥0} (hS : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v r (volume.restrict Ω) ≤
      S * (eLpNorm v 2 (volume.restrict Ω) +
        eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω)))
    (h : IsWeakSubsolution Ω A b f F u)
    (hA : IsEllipticCoeff Ω lam Lam A) (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hf : MemLp f q (volume.restrict Ω))
    (hF : MemLp F 2 (volume.restrict Ω)) (hw : MemWkp volume Ω 2 1 w) (hw0 : ∀ x, 0 ≤ w x)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hψ0 : ∀ x, 0 ≤ ψ x) :
    ∫ x in Ω, ((ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x) (A x (weakGrad Ω u x)) +
        weakFDeriv volume Ω u x (b x) * (ψ x * w x)) ≤
      ∫ x in Ω, (f x * (ψ x * w x) +
        (ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x) (F x)) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  -- extend `ψ w` by zero and approximate it by nonnegative test functions
  set g : E → ℝ := (Ω : Set E).indicator fun x ↦ ψ x • w x
  have hg : MemWkp volume ⊤ 2 1 g :=
    hw.memWkp_indicator_contDiffOn_smul (by exact_mod_cast hψ1.contDiffOn) hψc hψΩ ⊤
  obtain ⟨χ, hχ, hχc, hχΩ, hχ1, hχI⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hψc Ω.isOpen hψΩ
  obtain ⟨φ, hφ0, hφ, hDφ⟩ := exists_testFunction_nonneg_tendsto one_le_two ENNReal.ofNat_ne_top
    hg (fun x ↦ indicator_nonneg (fun y _ ↦ mul_nonneg (hψ0 y) (hw0 y)) x) hχ hχc hχΩ
    fun x ↦ (hχI x).1
  have hv : (fun x ↦ χ x * g x) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ ψ x • w x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hgx : g x = ψ x • w x := indicator_of_mem hx _
    rw [hgx]
    by_cases hxψ : x ∈ tsupport ψ
    · rw [hχ1 hxψ, Pi.one_apply, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hxψ, zero_smul, mul_zero]
  have hDv : weakFDeriv volume Ω (fun x ↦ χ x * g x) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x := by
    filter_upwards [weakFDeriv_congr_ae hv, (hw.hasWeakFDeriv_weakFDeriv
      le_rfl).weakFDeriv_smul_of_contDiffOn hψ1.contDiffOn] with x h1 h2
    rw [h1, h2]
    ext y
    simp [mul_comm]
  have hW₀ : MemWkpZero volume Ω 2 1 fun x ↦ ψ x • w x :=
    hw.memWkpZero_contDiffOn_smul one_le_two ENNReal.ofNat_ne_top
      (by exact_mod_cast hψ1.contDiffOn) hψc hψΩ
  have hW : MemWkp volume Ω 2 1 fun x ↦ ψ x • w x := hW₀.memWkp
  have hvL : MemLp (fun x ↦ ψ x * w x) 2 (volume.restrict Ω) := hW.memLp
  have hDvL : MemLp (fun x ↦ ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x) 2
      (volume.restrict Ω) :=
    (hW.memLp_weakFDeriv le_rfl).ae_eq ((weakFDeriv_congr_ae hv).symm.trans hDv)
  have hφL (p : ℝ≥0∞) (n : ℕ) : MemLp (φ n) p (volume.restrict Ω) :=
    ((φ n).contDiff.continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport).restrict _
  have hDφL (n : ℕ) : MemLp (fderiv ℝ (φ n)) 2 (volume.restrict Ω) :=
    (((φ n).contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      ((φ n).hasCompactSupport.fderiv ℝ)).restrict _
  have ht := hφ.congr fun n ↦ eLpNorm_congr_ae (hv.mono fun x hx ↦
    show φ n x - χ x * g x = φ n x - ψ x * w x from congrArg (φ n x - ·) hx)
  have hDt := hDφ.congr fun n ↦ eLpNorm_congr_ae (hDv.mono fun x hx ↦
    show fderiv ℝ (φ n) x - _ = fderiv ℝ (φ n) x -
      (ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x) by rw [hx])
  -- convergence in the dual exponent, by the embedding
  have hvr : MemLp (fun x ↦ ψ x * w x) r (volume.restrict Ω) := by
    have hr0 : r ≠ 0 := by
      rintro rfl
      simpa using ENNReal.HolderTriple.inv_add_inv_eq_inv 0 q 1
    refine (memLp_iff_eLpNorm_of_ne_zero hr0).2 ((hS _ hW₀).trans_lt ?_)
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
      ⟨hW.memLp.eLpNorm_lt_top, (hW.memLp_weakFDeriv le_rfl).eLpNorm_lt_top⟩)
  have htr : Tendsto (fun n ↦ eLpNorm (fun x ↦ φ n x - ψ x * w x) r (volume.restrict Ω)) atTop
      (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ (S : ℝ≥0∞) * (eLpNorm (fun x ↦ φ n x - ψ x * w x) 2
        (volume.restrict Ω) + eLpNorm (fun x ↦ fderiv ℝ (φ n) x -
          (ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x)) 2 (volume.restrict Ω))) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ht.add hDt) (.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
      fun n ↦ (hS _ ((memWkpZero_testFunction (φ n)).sub hW₀)).trans_eq ?_
    congr 2
    refine eLpNorm_congr_ae ?_
    filter_upwards [((hasWeakFDeriv_of_contDiff (μ := volume) (Ω := Ω)
      ((φ n).contDiff.of_le (by simp))).sub (hW.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq,
      weakFDeriv_congr_ae hv, hDv] with x h1 h2 h3
    rw [h1, Pi.sub_apply, ← h2, h3]
  -- both sides are continuous in the test function
  have key {H : E → E} {c : E → ℝ} {r q : ℝ≥0∞} [ENNReal.HolderTriple r q 1]
      (hH : MemLp H 2 (volume.restrict Ω)) (hc : MemLp c q (volume.restrict Ω))
      (hvr : MemLp (fun x ↦ ψ x * w x) r (volume.restrict Ω))
      (htr : Tendsto (fun n ↦ eLpNorm (fun x ↦ φ n x - ψ x * w x) r (volume.restrict Ω)) atTop
        (𝓝 0)) :
      Tendsto (fun n ↦ ∫ x in Ω, (fderiv ℝ (φ n) x (H x) + φ n x * c x)) atTop
        (𝓝 (∫ x in Ω, ((ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x) (H x) +
          ψ x * w x * c x))) := by
    set L := ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)
    set P := ContinuousLinearMap.mul ℝ ℝ
    have hi {a : E → E →L[ℝ] ℝ} {s : E → ℝ} (ha : MemLp a 2 (volume.restrict Ω))
        (hs : MemLp s r (volume.restrict Ω)) :
        ∫ x in Ω, (a x (H x) + s x * c x) = (∫ x in Ω, L (a x) (H x)) + ∫ x in Ω, P (s x) (c x) :=
      integral_add (memLp_one_iff_integrable.1 (L.memLp_of_bilin 1 ha hH))
        (memLp_one_iff_integrable.1 (P.memLp_of_bilin 1 hs hc))
    rw [hi hDvL hvr]
    exact ((tendsto_integral_bilin L hH hDφL hDvL hDt).add
      (tendsto_integral_bilin P hc (hφL r) hvr htr)).congr fun n ↦
        (hi (hDφL n) (hφL r n)).symm
  have hl := key (hA.memLp_flux h.1) (memLp_drift hb hB h.1) hvL ht
  have hr := key hF hf hvr htr
  have hle := le_of_tendsto_of_tendsto' hl hr fun n ↦ by
    have := h.2 (φ n) (hφ0 n)
    simpa only [weakForm, dataForm, mul_comm, add_comm] using this
  simpa only [mul_comm, add_comm] using hle

/-- **Testing a weak subsolution with `ψ w`**, for square integrable data. -/
theorem IsWeakSubsolution.integral_le_smul (h : IsWeakSubsolution Ω A b f F u)
    (hA : IsEllipticCoeff Ω lam Lam A) (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hf : MemLp f 2 (volume.restrict Ω))
    (hF : MemLp F 2 (volume.restrict Ω)) (hw : MemWkp volume Ω 2 1 w) (hw0 : ∀ x, 0 ≤ w x)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hψ0 : ∀ x, 0 ≤ ψ x) :
    ∫ x in Ω, ((ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x) (A x (weakGrad Ω u x)) +
        weakFDeriv volume Ω u x (b x) * (ψ x * w x)) ≤
      ∫ x in Ω, (f x * (ψ x * w x) +
        (ψ x • weakFDeriv volume Ω w x + w x • fderiv ℝ ψ x) (F x)) :=
  h.integral_le_smul_of_embedding (r := 2) (q := 2) (S := 1) (fun v _ ↦ by simp) hA
    hb hB hf hF hw hw0 hψ hψc hψΩ hψ0

end EllipticRegularity
