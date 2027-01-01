import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Leibniz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density

/-!
# Smooth multipliers on `W₀^{k,p}` and cutoff localization

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open,
`F` a real Banach space and `1 ≤ p < ∞`. This file shows that multiplication by a function
`ψ ∈ C^k(Ω)` with bounded derivatives preserves `W₀^{k,p}(Ω; F)`, and that cutting off a Sobolev
function with a compactly supported multiplier produces an element of `W₀^{k,p}(Ω; F)`.

## Main results

* `PDEResLib.MemWkpZero.contDiffOn_smul`: `ψ • f ∈ W₀^{k,p}(Ω; F)` for `f ∈ W₀^{k,p}(Ω; F)` and
  `ψ ∈ C^k(Ω)` with bounded derivatives up to order `k`.
* **Cutoff localization**: `PDEResLib.MemWkp.memWkpZero_contDiffOn_smul`: `ψ • f ∈ W₀^{k,p}(Ω; F)`
  for `f ∈ W^{k,p}(Ω; F)` and `ψ ∈ C^k(Ω)` with compact support in `Ω`; and
  `PDEResLib.MemWkp.memWkp_indicator_contDiffOn_smul`: the extension of `ψ • f` by zero is in
  `W^{k,p}(Ω'; F)` for every open `Ω'` and every `p`.

The ingredients on compactly supported Sobolev functions (`MemWkp.memWkpZero_of_ae_eq_zero`,
`MemWkp.memWkp_indicator_of_ae_eq_zero`) are in `Sobolev/Calculus/Approximation/Density.lean`,
the closedness of `W₀^{k,p}` (`memWkpZero_of_forall_tendsto`) in `Sobolev/Basic/Zero.lean`.
-/

open MeasureTheory TopologicalSpace Filter Set Metric Function Distributions
open scoped ContDiff Topology Convolution ENNReal NNReal Finset

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f : E → F} {ψ : E → ℝ} {M : ℝ}

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

/-! ### Smooth multipliers on `W₀^{k,p}` -/

/-- **Smooth multipliers on `W₀^{k,p}`**: if `ψ ∈ C^k(Ω)` has bounded derivatives up to order `k`
on `Ω` (`‖D^i ψ‖ ≤ M`), `1 ≤ p < ∞` and `f ∈ W₀^{k,p}(Ω; F)`, then `ψ • f ∈ W₀^{k,p}(Ω; F)`. -/
theorem MemWkpZero.contDiffOn_smul (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hψ : ContDiffOn ℝ k ψ Ω)
    (hM : ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M) (hf : MemWkpZero μ Ω p k f) :
    MemWkpZero μ Ω p k (fun x ↦ ψ x • f x) := by
  obtain ⟨hfW, φ, hφ⟩ := hf
  have hφW : ∀ n, MemWkp μ Ω p k (φ n) := fun n ↦ (memWkpZero_testFunction (φ n)).memWkp
  have hg : ∀ n, MemWkpZero μ Ω p k (fun x ↦ ψ x • φ n x) := fun n ↦
    ((hφW n).contDiffOn_smul hψ hM).memWkpZero_of_ae_eq_zero hp hp' (φ n).hasCompactSupport
      (φ n).tsupport_subset (ae_of_all _ fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, smul_zero])
  refine memWkpZero_of_forall_tendsto hp hg (hfW.contDiffOn_smul hψ hM) fun j hj ↦ ?_
  have hdiff : ∀ n, MemWkp μ Ω p k (⇑(φ n) - f) := fun n ↦ (hφW n).sub hfW
  -- the difference of the products is the product of the difference
  have heq : ∀ n, eLpNorm (fun x ↦ weakIteratedFDeriv μ Ω j (fun y ↦ ψ y • φ n y) x -
      weakIteratedFDeriv μ Ω j (fun y ↦ ψ y • f y) x) p (μ.restrict Ω) =
        eLpNorm (weakIteratedFDeriv μ Ω j (fun y ↦ ψ y • (⇑(φ n) - f) y)) p (μ.restrict Ω) := by
    intro n
    refine eLpNorm_congr_ae ?_
    have hs : (fun y ↦ ψ y • (⇑(φ n) - f) y) = (fun y ↦ ψ y • φ n y) - fun y ↦ ψ y • f y := by
      ext y
      simp [smul_sub]
    filter_upwards [((hφW n).contDiffOn_smul hψ hM).weakIteratedFDeriv_sub
      (hfW.contDiffOn_smul hψ hM) hj] with x hx
    rw [hs, hx]
    rfl
  -- the differences of the factors tend to `0`
  have hfac : ∀ i ≤ k, Tendsto (fun n ↦ eLpNorm (weakIteratedFDeriv μ Ω i (⇑(φ n) - f)) p
      (μ.restrict Ω)) atTop (𝓝 0) := by
    intro i hi
    refine (hφ i hi).congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hφW n).weakIteratedFDeriv_sub hfW hi,
      weakIteratedFDeriv_ae_eq_iteratedFDeriv (μ := μ) (Ω := Ω) (k := i)
        ((φ n).contDiff.of_le (by exact_mod_cast le_top)).contDiffOn le_rfl] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal M * ∑ s : Finset (Fin j),
      eLpNorm (weakIteratedFDeriv μ Ω #sᶜ (⇑(φ n) - f)) p (μ.restrict Ω)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (tendsto_finsetSum Finset.univ fun s _ ↦
      hfac #sᶜ (((Finset.card_le_univ sᶜ).trans_eq (Fintype.card_fin j)).trans hj))
      (Or.inr (ENNReal.ofReal_ne_top (r := M)))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    fun n ↦ ?_
  rw [heq n]
  exact (hdiff n).eLpNorm_weakIteratedFDeriv_contDiffOn_smul_le hp hψ hM hj

/-! ### Cutoff localization -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A function `ψ ∈ C^k(Ω)` with compact support in `Ω` has bounded derivatives on `Ω`. -/
private theorem exists_bound_of_tsupport_subset (hψ : ContDiffOn ℝ k ψ Ω)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    ∃ M, ∀ i ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i ψ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv (ψ := ψ) (k := k) (S := tsupport ψ) fun i hi ↦
    hψc.exists_bound_of_continuousOn ((contDiffOn_iteratedFDeriv_of_isOpen hψ Ω.isOpen
      (m := 0) (by omega)).continuousOn.mono hψΩ)
  refine ⟨max M 0, fun i hi x _ ↦ ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · exact (hM i hi x hx).trans (le_max_left _ _)
  · rw [notMem_support.1 fun h ↦ hx (support_iteratedFDeriv_subset i h), norm_zero]
    exact le_max_right _ _

/-- **Cutoff localization**: if `ψ ∈ C^k(Ω)` has compact support in `Ω`, `1 ≤ p < ∞` and
`f ∈ W^{k,p}(Ω; F)`, then `ψ • f ∈ W₀^{k,p}(Ω; F)`. -/
theorem MemWkp.memWkpZero_contDiffOn_smul (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hψ : ContDiffOn ℝ k ψ Ω)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) (hf : MemWkp μ Ω p k f) :
    MemWkpZero μ Ω p k (fun x ↦ ψ x • f x) := by
  obtain ⟨M, hM'⟩ := exists_bound_of_tsupport_subset hψ hψc hψΩ
  refine (hf.contDiffOn_smul hψ hM').memWkpZero_of_ae_eq_zero hp hp' hψc hψΩ
    (ae_of_all _ fun x hx ↦ ?_)
  rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

omit [μ.IsAddHaarMeasure] in
/-- **Cutoff localization, extension by zero**: if `ψ ∈ C^k(Ω)` has compact support in `Ω`,
`f ∈ W^{k,p}(Ω; F)`, then the extension of `ψ • f` by zero is in `W^{k,p}(Ω'; F)` for every open
`Ω'` (for `Ω' = ⊤`: in `W^{k,p}(E; F)`). No restriction on `p`. -/
theorem MemWkp.memWkp_indicator_contDiffOn_smul (hψ : ContDiffOn ℝ k ψ Ω)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) (hf : MemWkp μ Ω p k f)
    (Ω' : Opens E) : MemWkp μ Ω' p k ((Ω : Set E).indicator fun x ↦ ψ x • f x) := by
  obtain ⟨M, hM⟩ := exists_bound_of_tsupport_subset hψ hψc hψΩ
  exact (hf.contDiffOn_smul hψ hM).memWkp_indicator_of_ae_eq_zero hψc hψΩ
    (ae_of_all _ fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]) Ω'

end PDEResLib
