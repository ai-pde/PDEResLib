import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.WeakInequality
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

## Implementation notes

The data are `F ∈ L²(Ω)` and `f ∈ L^q(Ω)`, where `W₀^{1,2}(Ω)` embeds in the dual space `L^r(Ω)`.
A nonnegative `v ∈ H¹₀(Ω)` is the limit of the positive parts of test functions, which are bounded
Sobolev functions with compact support in `Ω`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory TopologicalSpace Filter Set
open scoped Distributions ENNReal NNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : E → E →L[ℝ] E} {b : E → E} {f : E → ℝ}
  {F : E → E} {u v : E → ℝ} {lam Lam B : ℝ} {r q : ℝ≥0∞}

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
    integral_add (memLp_one_iff_integrable.1 (L.memLp_of_bilin 1 (hD w hw) hH))
      (memLp_one_iff_integrable.1 (P.memLp_of_bilin 1 (hL w hw) hc))
  rw [hi v hv]
  exact ((tendsto_integral_bilin L hH (fun n ↦ hD _ (hw n)) (hD v hv) hDt).add
    (tendsto_integral_bilin P hc (fun n ↦ hL _ (hw n)) (hL v hv) htr)).congr fun n ↦
      (hi _ (hw n)).symm

/-- The weak differential of a test function is its differential. -/
private theorem weakFDeriv_testFunction (φ : 𝓓(Ω, ℝ)) :
    weakFDeriv volume Ω φ =ᵐ[volume.restrict (Ω : Set E)] fderiv ℝ φ :=
  (hasWeakFDeriv_of_contDiff (φ.contDiff.of_le (by simp))).weakFDeriv_ae_eq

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
  refine le_of_tendsto_of_tendsto'
    (tendsto_integral_of_tendsto (r := 2) (q := 2) (S := 1) (fun v _ ↦ by simp) (hA.memLp_flux h.1)
      (memLp_drift hb hB h.1) hwZ hv ht hDt)
    (tendsto_integral_of_tendsto hS hF hf hwZ hv ht hDt) fun n ↦ ?_
  -- the inequality for the positive part of a test function
  obtain ⟨χ, hχ, hχc, hχΩ, hχ1, hχI⟩ := exists_contDiff_eqOn_one_tsupport_subset_mem_Icc
    (φ n).hasCompactSupport Ω.isOpen (φ n).tsupport_subset
  have hle := h.integral_le_smul_of_embedding hS hA hb hB hf hF (hwZ n).memWkp
    (fun x ↦ le_max_right _ _) hχ hχc hχΩ fun x ↦ (hχI x).1
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set E), χ x * w n x = w n x ∧
      χ x • weakFDeriv volume Ω (w n) x + w n x • fderiv ℝ χ x = weakFDeriv volume Ω (w n) x := by
    filter_upwards [(hwZ n).memWkp.ae_weakFDeriv_eq_zero_of_eq 0] with x hx
    by_cases hx0 : φ n x = 0
    · have hwx : w n x = 0 := by simp [hw, hx0]
      simp [hwx, hx hwx]
    · have hχ1' : χ =ᶠ[𝓝 x] 1 :=
        eventually_of_mem ((φ n).contDiff.continuous.isOpen_support.mem_nhds hx0) fun y hy ↦
          hχ1 (subset_tsupport _ hy)
      have hD : fderiv ℝ χ x = 0 := by
        rw [hχ1'.fderiv_eq]
        exact fderiv_const_apply 1
      simp [hχ1'.eq_of_nhds, hD]
  calc _ = _ := integral_congr_ae (hae.mono fun x hx ↦ by
        simp only [hx.1, hx.2, mul_comm (w n x)])
    _ ≤ _ := hle
    _ = _ := integral_congr_ae (hae.mono fun x hx ↦ by
        simp only [hx.1, hx.2, mul_comm (w n x), add_comm])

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
  refine Eq.trans ?_ ((h.2 (φ n)).symm.trans ?_)
  · exact integral_congr_ae ((weakFDeriv_testFunction (φ n)).mono fun x hx ↦ by
      simp only [hx, mul_comm (φ n x), add_comm])
  · exact integral_congr_ae ((weakFDeriv_testFunction (φ n)).mono fun x hx ↦ by
      simp only [hx, mul_comm (φ n x)])

end EllipticRegularity
