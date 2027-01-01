import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.Basic
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.TestFunctions
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.LaplacianHessian
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Lattice.Zero

/-!
# Testing the weak formulation with functions in `H¹₀(Ω)`

The weak formulation of `−∇·(A ∇u) + b·∇u = f − ∇·F` is stated for smooth test functions with
compact support. Here it is extended to all test functions in `H¹₀(Ω)`.

## Main results

* `IsWeakSubsolution.integral_le_of_memWkpZero`: the weak inequality for subsolutions, tested with
  nonnegative functions in `H¹₀(Ω)`.
* `IsWeakSolution.integral_eq_of_memWkpZero`: the weak formulation for solutions, tested with
  functions in `H¹₀(Ω)`.
* `tendsto_integral_bilin`: continuity of integrals of bilinear expressions.

## Implementation notes

The data are `F ∈ L²(Ω)` and `f ∈ L^q(Ω)`, where `W₀^{1,2}(Ω)` embeds in the dual space `L^r(Ω)`.
Then both sides are continuous in the test function for the norm of `H¹(Ω)`. A nonnegative
`v ∈ H¹₀(Ω)` is the limit of the positive parts of test functions, and these are limits of
nonnegative test functions by `exists_testFunction_nonneg_tendsto`.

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
  exact tendsto_integral_bilin_of_tendsto_eLpNorm L hφ hv (fun _ ↦ hh) hh ht (by simp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E} {b : E → E} {f : E → ℝ}
  {F : E → E} {u v : E → ℝ} {lam Lam B : ℝ} {r q : ℝ≥0∞}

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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pairing of a square integrable functional with a square integrable vector field is
integrable. -/
theorem integrable_clm_apply {X : Type*} [MeasurableSpace X] {ν : Measure X} {L : X → E →L[ℝ] ℝ}
    {V : X → E} (hL : MemLp L 2 ν) (hV : MemLp V 2 ν) : Integrable (fun x ↦ L x (V x)) ν :=
  memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).memLp_of_bilin 1 hL hV)

/-- Functions in `H¹₀(Ω)` are in `L^r(Ω)`, by the embedding. -/
private theorem memLp_of_embedding [ENNReal.HolderTriple r q 1] {S : ℝ≥0}
    (hS : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v r (volume.restrict Ω) ≤
      S * (eLpNorm v 2 (volume.restrict Ω) +
        eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω)))
    (hv : MemWkpZero volume Ω 2 1 v) : MemLp v r (volume.restrict Ω) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simpa using ENNReal.HolderTriple.inv_add_inv_eq_inv 0 q 1
  refine (memLp_iff_eLpNorm_of_ne_zero hr0).2 ((hS _ hv).trans_lt ?_)
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
    ⟨hv.memLp.eLpNorm_lt_top, (hv.memWkp.memLp_weakFDeriv le_rfl).eLpNorm_lt_top⟩)

/-- Integrals `∫ ⟪∇w, H⟫ + w c` are continuous in `w ∈ H¹₀(Ω)`. -/
private theorem tendsto_integral_of_tendsto [ENNReal.HolderTriple r q 1] {S : ℝ≥0}
    (hS : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v r (volume.restrict Ω) ≤
      S * (eLpNorm v 2 (volume.restrict Ω) +
        eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω)))
    {H : E → E} {c : E → ℝ} (hH : MemLp H 2 (volume.restrict Ω))
    (hc : MemLp c q (volume.restrict Ω)) {w : ℕ → E → ℝ} (hw : ∀ n, MemWkpZero volume Ω 2 1 (w n))
    (hv : MemWkpZero volume Ω 2 1 v)
    (ht : Tendsto (fun n ↦ eLpNorm (fun x ↦ w n x - v x) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (hDt : Tendsto (fun n ↦ eLpNorm (fun x ↦ weakFDeriv volume Ω (w n) x - weakFDeriv volume Ω v x)
      2 (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in Ω, (weakFDeriv volume Ω (w n) x (H x) + w n x * c x)) atTop
      (𝓝 (∫ x in Ω, (weakFDeriv volume Ω v x (H x) + v x * c x))) := by
  have hL (w : E → ℝ) (hw : MemWkpZero volume Ω 2 1 w) : MemLp w r (volume.restrict Ω) :=
    memLp_of_embedding (q := q) hS hw
  have hD (w : E → ℝ) (hw : MemWkpZero volume Ω 2 1 w) :
      MemLp (weakFDeriv volume Ω w) 2 (volume.restrict Ω) := hw.memWkp.memLp_weakFDeriv le_rfl
  have htr : Tendsto (fun n ↦ eLpNorm (fun x ↦ w n x - v x) r (volume.restrict Ω)) atTop
      (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ (S : ℝ≥0∞) * (eLpNorm (fun x ↦ w n x - v x) 2
        (volume.restrict Ω) + eLpNorm (fun x ↦ weakFDeriv volume Ω (w n) x -
          weakFDeriv volume Ω v x) 2 (volume.restrict Ω))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ht.add hDt) (.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
      fun n ↦ (hS _ ((hw n).sub hv)).trans_eq ?_
    congr 2
    exact eLpNorm_congr_ae (((hw n).memWkp.hasWeakFDeriv_weakFDeriv le_rfl).sub
      (hv.memWkp.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq
  set L := ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)
  set P := ContinuousLinearMap.mul ℝ ℝ
  have hi (w : E → ℝ) (hw : MemWkpZero volume Ω 2 1 w) :
      ∫ x in Ω, (weakFDeriv volume Ω w x (H x) + w x * c x) =
        (∫ x in Ω, L (weakFDeriv volume Ω w x) (H x)) + ∫ x in Ω, P (w x) (c x) :=
    integral_add (integrable_clm_apply (hD w hw) hH)
      (memLp_one_iff_integrable.1 (P.memLp_of_bilin 1 (hL w hw) hc))
  rw [hi v hv]
  exact ((tendsto_integral_bilin L hH (fun n ↦ hD _ (hw n)) (hD v hv) hDt).add
    (tendsto_integral_bilin P hc (fun n ↦ hL _ (hw n)) (hL v hv) htr)).congr fun n ↦
      (hi _ (hw n)).symm

/-- The weak differential of a test function is its differential. -/
private theorem weakFDeriv_testFunction (φ : 𝓓(Ω, ℝ)) :
    weakFDeriv volume Ω φ =ᵐ[volume.restrict (Ω : Set E)] fderiv ℝ φ :=
  (hasWeakFDeriv_of_contDiff (φ.contDiff.of_le (by simp))).weakFDeriv_ae_eq

/-- The weak inequality tested with `w ∈ H¹₀(Ω)` is preserved under limits of `w` in `H¹(Ω)`. -/
private theorem integral_le_of_tendsto [ENNReal.HolderTriple r q 1] {S : ℝ≥0}
    (hS : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v r (volume.restrict Ω) ≤
      S * (eLpNorm v 2 (volume.restrict Ω) +
        eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω)))
    (hu : MemWkp volume Ω 2 1 u) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hf : MemLp f q (volume.restrict Ω))
    (hF : MemLp F 2 (volume.restrict Ω)) {w : ℕ → E → ℝ} (hw : ∀ n, MemWkpZero volume Ω 2 1 (w n))
    (hv : MemWkpZero volume Ω 2 1 v)
    (ht : Tendsto (fun n ↦ eLpNorm (fun x ↦ w n x - v x) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (hDt : Tendsto (fun n ↦ eLpNorm (fun x ↦ weakFDeriv volume Ω (w n) x - weakFDeriv volume Ω v x)
      2 (volume.restrict Ω)) atTop (𝓝 0))
    (h : ∀ n, ∫ x in Ω, (weakFDeriv volume Ω (w n) x (A x (weakGrad Ω u x)) +
        w n x * weakFDeriv volume Ω u x (b x)) ≤
      ∫ x in Ω, (weakFDeriv volume Ω (w n) x (F x) + w n x * f x)) :
    ∫ x in Ω, (weakFDeriv volume Ω v x (A x (weakGrad Ω u x)) +
        v x * weakFDeriv volume Ω u x (b x)) ≤
      ∫ x in Ω, (weakFDeriv volume Ω v x (F x) + v x * f x) :=
  le_of_tendsto_of_tendsto'
    (tendsto_integral_of_tendsto (r := 2) (q := 2) (S := 1) (fun v _ ↦ by simp) (hA.memLp_flux hu)
      (memLp_drift hb hB hu) hw hv ht hDt)
    (tendsto_integral_of_tendsto hS hF hf hw hv ht hDt) h

/-- The weak formulation with a test function, written with its weak differential. -/
private theorem integral_weakFDeriv_testFunction (H : E → E) (c : E → ℝ) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, (weakFDeriv volume Ω φ x (H x) + φ x * c x) =
      ∫ x in Ω, (fderiv ℝ φ x (H x) + φ x * c x) :=
  integral_congr_ae ((weakFDeriv_testFunction φ).mono fun x hx ↦ by simp only [hx])

/-- **Testing a weak subsolution with a nonnegative function in `H¹₀(Ω)`**, for data `f ∈ L^q(Ω)`
such that `W₀^{1,2}(Ω)` embeds in the dual space `L^r(Ω)`. -/
theorem IsWeakSubsolution.integral_le_of_memWkpZero [ENNReal.HolderTriple r q 1] {S : ℝ≥0}
    (hS : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v r (volume.restrict Ω) ≤
      S * (eLpNorm v 2 (volume.restrict Ω) +
        eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω)))
    (h : IsWeakSubsolution Ω A b f F u) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hf : MemLp f q (volume.restrict Ω))
    (hF : MemLp F 2 (volume.restrict Ω)) (hv : MemWkpZero volume Ω 2 1 v)
    (hv0 : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ v x) :
    ∫ x in Ω, (weakFDeriv volume Ω v x (A x (weakGrad Ω u x)) +
        v x * weakFDeriv volume Ω u x (b x)) ≤
      ∫ x in Ω, (weakFDeriv volume Ω v x (F x) + v x * f x) := by
  obtain ⟨-, φ, hφ, hDφ⟩ := memWkpZero_one_iff.1 hv
  have hφW (n : ℕ) : MemWkp volume Ω 2 1 (φ n) := (memWkpZero_testFunction (φ n)).memWkp
  -- the positive parts of the test functions converge to `v`
  set w : ℕ → E → ℝ := fun n x ↦ max (φ n x) 0 with hw
  have hwZ (n : ℕ) : MemWkpZero volume Ω 2 1 (w n) :=
    (memWkpZero_testFunction (φ n)).posPart one_le_two ENNReal.ofNat_ne_top
  have hvp : (fun x ↦ max (v x) 0) =ᵐ[volume.restrict (Ω : Set E)] v :=
    hv0.mono fun x hx ↦ max_eq_left hx
  have ht : Tendsto (fun n ↦ eLpNorm (fun x ↦ w n x - v x) 2 (volume.restrict Ω)) atTop (𝓝 0) :=
    (tendsto_eLpNorm_posPart_sub (fun n ↦ (hφW n).aestronglyMeasurable)
      hv.memWkp.aestronglyMeasurable hφ).congr fun n ↦ eLpNorm_congr_ae (hvp.mono fun x hx ↦
        congrArg (w n x - ·) hx)
  have hDt : Tendsto (fun n ↦ eLpNorm (fun x ↦ weakFDeriv volume Ω (w n) x -
      weakFDeriv volume Ω v x) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_weakFDeriv_posPart_sub one_le_two ENNReal.ofNat_ne_top hφW hv.memWkp hφ
      (hDφ.congr fun n ↦ eLpNorm_congr_ae ((weakFDeriv_testFunction (φ n)).mono fun x hx ↦
        ?_))).congr fun n ↦ eLpNorm_congr_ae ((weakFDeriv_congr_ae hvp).mono fun x hx ↦
        congrArg (weakFDeriv volume Ω (w n) x - ·) hx)
    exact congrArg (· - weakFDeriv volume Ω v x) hx.symm
  refine integral_le_of_tendsto hS h.1 hA hb hB hf hF hwZ hv ht hDt fun n ↦ ?_
  -- the positive part of a test function is a limit of nonnegative test functions
  obtain ⟨χ, hχ, hχc, hχΩ, hχ1, hχI⟩ := exists_contDiff_eqOn_one_tsupport_subset_mem_Icc
    (φ n).hasCompactSupport Ω.isOpen (φ n).tsupport_subset
  obtain ⟨θ, hθ0, hθ, hDθ⟩ := exists_testFunction_nonneg_tendsto one_le_two ENNReal.ofNat_ne_top
    (memWkp_testFunction (μ := volume) (Ω := ⊤) ⟨φ n, (φ n).contDiff, (φ n).hasCompactSupport,
      subset_univ _⟩).posPart (fun x ↦ le_max_right _ _) hχ hχc hχΩ fun x ↦ (hχI x).1
  have e : (fun x ↦ χ x * max (φ n x) 0) = w n := funext fun x ↦ by
    by_cases hx : x ∈ tsupport (φ n)
    · simp [hw, hχ1 hx]
    · simp [hw, image_eq_zero_of_notMem_tsupport hx]
  have hθZ (k : ℕ) : MemWkpZero volume Ω 2 1 (θ k) := memWkpZero_testFunction (θ k)
  refine integral_le_of_tendsto hS h.1 hA hb hB hf hF hθZ (hwZ n) (e ▸ hθ) ?_ fun k ↦ ?_
  · rw [← e]
    exact hDθ.congr fun k ↦ eLpNorm_congr_ae ((weakFDeriv_testFunction (θ k)).mono fun x hx ↦
      congrArg (· - _) hx.symm)
  · rw [integral_weakFDeriv_testFunction, integral_weakFDeriv_testFunction]
    simpa only [weakForm, dataForm, mul_comm, add_comm] using h.2 (θ k) (hθ0 k)

/-- **Testing a weak solution with a function in `H¹₀(Ω)`**, for data `f ∈ L^q(Ω)` such that
`W₀^{1,2}(Ω)` embeds in the dual space `L^r(Ω)`. -/
theorem IsWeakSolution.integral_eq_of_memWkpZero [ENNReal.HolderTriple r q 1] {S : ℝ≥0}
    (hS : ∀ v : E → ℝ, MemWkpZero volume Ω 2 1 v → eLpNorm v r (volume.restrict Ω) ≤
      S * (eLpNorm v 2 (volume.restrict Ω) +
        eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω)))
    (h : IsWeakSolution Ω A b f F u) (hA : IsEllipticCoeff Ω lam Lam A)
    (hb : AEStronglyMeasurable b (volume.restrict Ω))
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖b x‖ ≤ B) (hf : MemLp f q (volume.restrict Ω))
    (hF : MemLp F 2 (volume.restrict Ω)) (hv : MemWkpZero volume Ω 2 1 v) :
    ∫ x in Ω, (weakFDeriv volume Ω v x (A x (weakGrad Ω u x)) +
        v x * weakFDeriv volume Ω u x (b x)) =
      ∫ x in Ω, (weakFDeriv volume Ω v x (F x) + v x * f x) := by
  obtain ⟨-, φ, hφ, hDφ⟩ := memWkpZero_one_iff.1 hv
  have hDt : Tendsto (fun n ↦ eLpNorm (fun x ↦ weakFDeriv volume Ω (φ n) x -
      weakFDeriv volume Ω v x) 2 (volume.restrict Ω)) atTop (𝓝 0) :=
    hDφ.congr fun n ↦ eLpNorm_congr_ae ((weakFDeriv_testFunction (φ n)).mono fun x hx ↦
      congrArg (· - weakFDeriv volume Ω v x) hx.symm)
  have hφZ (n : ℕ) : MemWkpZero volume Ω 2 1 (φ n) := memWkpZero_testFunction (φ n)
  refine tendsto_nhds_unique
    (tendsto_integral_of_tendsto (r := 2) (q := 2) (S := 1) (fun v _ ↦ by simp) (hA.memLp_flux h.1)
      (memLp_drift hb hB h.1) hφZ hv hφ hDt)
    ((tendsto_integral_of_tendsto hS hF hf hφZ hv hφ hDt).congr fun n ↦ ?_)
  rw [integral_weakFDeriv_testFunction, integral_weakFDeriv_testFunction]
  simpa only [weakForm, dataForm, mul_comm, add_comm] using (h.2 (φ n)).symm

end EllipticRegularity
