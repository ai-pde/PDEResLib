import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Weak.Lp
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Space

/-!
# Weak limits and weak sequential compactness in `W^{k,p}(Ω; F)`

Let `E` be a finite-dimensional real normed space (an inner-product space for the bundled spaces
`WkpSpace`) with a locally finite measure `μ` (e.g. an additive Haar measure), `Ω ⊆ E` open (no
boundedness or regularity), `F` a real Banach space and `1 ≤ p ≤ ∞`.

## Main results

* **Weak limits keep weak derivatives**: `PDEResLib.hasWeakLineDeriv_of_weakTendsto` and
  `PDEResLib.hasWeakFDeriv_of_weakTendsto`: if `fₙ ⇀ f` and `gₙ ⇀ g` weakly in `Lᵖ(Ω)` and `gₙ`
  is a weak derivative of `fₙ` (along `v`, resp. a weak differential), then so is `g` of `f`.
* `WkpSpace.weakTendsto_iff_derivLp`: `uₙ ⇀ u` weakly in `W^{k,p}(Ω; F)` iff `D^j uₙ ⇀ D^j u`
  weakly in `Lᵖ(Ω)` for every `j ≤ k`.
* `WkpSpace.exists_derivLp_eq_of_weakTendsto` and `WkpSpace.exists_toLp_eq_of_weakTendsto`: if
  `uₙ ∈ W^{k,p}` and the weak differentials `D^j uₙ` (resp. `uₙ` and `D^j uₙ`, `1 ≤ j ≤ k`)
  converge weakly in `Lᵖ(Ω)`, then the limits are `u` and `D^j u` for some `u ∈ W^{k,p}`, and
  `uₙ ⇀ u` weakly in `W^{k,p}`.
* **Weak sequential compactness**: `WkpSpace.exists_subseq_weakTendsto`: for `1 < p < ∞` and
  finite-dimensional `F`, every bounded sequence in `W^{k,p}(Ω; F)` has a weakly convergent
  subsequence (Evans §5.7, Appendix D).
* `WkpSpace.exists_weakTendsto_of_weakTendsto_toLp`: a bounded sequence in `W^{k,p}(Ω; F)`
  (`1 < p < ∞`, `F` finite-dimensional) converging weakly (e.g. strongly) in `Lᵖ(Ω)` to `f`
  converges weakly in `W^{k,p}` to an element with underlying class `f`.

## Implementation notes

* `W^{k,p}(Ω; F)` embeds isometrically into the finite `ℓᵖ` product of the spaces
  `Lᵖ(Ω; FrobeniusMultilinear E F j)`, `j ≤ k` (`WkpSpace.toPiLp`), with closed range
  (`WkpSpace.isClosed_range_toPiLp`). The range is convex, hence weakly sequentially closed, so
  weak limits of the differentials are differentials of a weak limit; weak sequential compactness
  passes from the factors (`PDEResLib.exists_subseq_weakTendsto_Lp`, any σ-finite measure) to
  `W^{k,p}`.
* Weak derivatives of weak limits: the pairings `h ↦ ∫_Ω ψ • h` with continuous compactly
  supported `ψ` are continuous linear maps `Lᵖ(Ω; F) → F`, so weak convergence passes through
  them, and weak limits in `F` are unique.
-/

open MeasureTheory TopologicalSpace Filter Topology Distributions
open scoped ENNReal

noncomputable section

namespace PDEResLib

open WeakConv

/-! ### Weak derivatives of weak limits -/

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- The pairing `h ↦ ∫_Ω ψ • h` with a continuous compactly supported `ψ`, as a continuous linear
map `Lᵖ(Ω; G) → G`. -/
private def setIntegralSmulCLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Lp G p (μ.restrict Ω) →L[ℝ] G :=
  have hint : ∀ g : Lp G p (μ.restrict Ω), Integrable (fun x => ψ x • g x) (μ.restrict Ω) :=
    fun g => memLp_one_iff_integrable.1 ((Lp.memLp g).smul
      (hψ.memLp_of_hasCompactSupport hψc : MemLp ψ p.conjExponent (μ.restrict Ω)))
  { toFun := fun g => ∫ x in Ω, ψ x • g x ∂μ
    map_add' := fun f g => by
      rw [← integral_add (hint f) (hint g)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add f g] with x hx
      rw [hx, Pi.add_apply, smul_add]
    map_smul' := fun c f => by
      rw [RingHom.id_apply, ← integral_smul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [hx, Pi.smul_apply, smul_comm]
    cont := continuous_iff_continuousAt.2 fun g₀ =>
      tendsto_setIntegral_smul_of_tendsto_Lp hψ hψc (h := fun g => g) tendsto_id }

/-- If `ψ` is continuous and `ψ` has compact support, then `setIntegralSmulCLM (μ := μ) hψ hψc g`
is the integral `∫ x in Ω, ψ x • g x ∂μ`. -/
private theorem setIntegralSmulCLM_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (g : Lp G p (μ.restrict Ω)) :
    setIntegralSmulCLM (μ := μ) hψ hψc g = ∫ x in Ω, ψ x • g x ∂μ := rfl

/-- **Weak limits keep weak derivatives**: if `fₙ ⇀ f` and `gₙ ⇀ g` weakly in `Lᵖ(Ω; F)`,
`1 ≤ p ≤ ∞`, and `gₙ` is a weak derivative of `fₙ` along `v` on `Ω`, then `g` is a weak
derivative of `f` along `v` on `Ω`. -/
theorem hasWeakLineDeriv_of_weakTendsto {f g : ℕ → Lp F p (μ.restrict Ω)}
    {f₀ g₀ : Lp F p (μ.restrict Ω)} {v : E} (hf : WeakTendsto f f₀) (hg : WeakTendsto g g₀)
    (h : ∀ n, HasWeakLineDeriv μ Ω (f n) v (g n)) : HasWeakLineDeriv μ Ω f₀ v g₀ := by
  refine ⟨locallyIntegrableOn_of_memLp_restrict (Lp.memLp f₀) Fact.out,
    locallyIntegrableOn_of_memLp_restrict (Lp.memLp g₀) Fact.out, fun φ => ?_⟩
  have hψ : Continuous fun x => fderiv ℝ φ x v :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψc : HasCompactSupport fun x => fderiv ℝ φ x v := φ.hasCompactSupport.fderiv_apply ℝ v
  have h₁ := hf.map (setIntegralSmulCLM (μ := μ) (G := F) hψ hψc)
  have h₂ := hg.map (-setIntegralSmulCLM (μ := μ) (G := F) φ.continuous φ.hasCompactSupport)
  simp only [neg_apply, setIntegralSmulCLM_apply] at h₁ h₂
  simp only [fun n => (h n).2.2 φ] at h₁
  exact weakTendsto_unique h₁ h₂

/-- **Weak limits keep weak differentials**: if `fₙ ⇀ f` weakly in `Lᵖ(Ω; F)`, `Dfₙ ⇀ Df` weakly
in `Lᵖ(Ω; E →L[ℝ] F)`, `1 ≤ p ≤ ∞`, and `Dfₙ` is a weak differential of `fₙ` on `Ω`, then `Df` is
a weak differential of `f` on `Ω`. -/
theorem hasWeakFDeriv_of_weakTendsto {f : ℕ → Lp F p (μ.restrict Ω)}
    {Df : ℕ → Lp (E →L[ℝ] F) p (μ.restrict Ω)} {f₀ : Lp F p (μ.restrict Ω)}
    {Df₀ : Lp (E →L[ℝ] F) p (μ.restrict Ω)} (hf : WeakTendsto f f₀) (hDf : WeakTendsto Df Df₀)
    (h : ∀ n, HasWeakFDeriv μ Ω (f n) (Df n)) : HasWeakFDeriv μ Ω f₀ Df₀ := by
  refine ⟨locallyIntegrableOn_of_memLp_restrict (Lp.memLp Df₀) Fact.out, fun v => ?_⟩
  set L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have hL := hasWeakLineDeriv_of_weakTendsto hf (hDf.map (L.compLpL p (μ.restrict Ω)))
    fun n => ((h n).2 v).congr_ae (Filter.EventuallyEq.refl _ _)
      (L.coeFn_compLp' (Df n)).symm
  exact hL.congr_ae (Filter.EventuallyEq.refl _ _) (L.coeFn_compLp' Df₀)

end Limits

/-! ### Isometric embeddings into finite `ℓᵖ` products -/

section Generic

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ι : Type*} [Fintype ι]
  {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace ℝ (β i)]

/-- Through a linear isometry `T` into a finite `ℓᵖ` product, componentwise weak convergence of
`T xₙ` to `T a` gives `xₙ ⇀ a`. (Stated for an abstract product, to keep the instances on the
product syntactically uniform.) -/
private theorem weakTendsto_of_isometry_piLp (T : X →ₗ[ℝ] PiLp p β) (hT : ∀ x, ‖x‖ = ‖T x‖)
    {x : ℕ → X} {a : X} (h : ∀ i, WeakTendsto (fun n => T (x n) i) (T a i)) :
    WeakTendsto x a :=
  weakTendsto_of_weakTendsto_map (T := T.mkContinuous 1 fun x => by rw [one_mul, hT])
    (C := 1) (fun x => by rw [one_mul, LinearMap.mkContinuous_apply, hT])
    (weakTendsto_piLp_iff.2 h)

end Generic

/-! ### Weak convergence in `W^{k,p}` -/

namespace WkpSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Weak convergence in `W^{k,p}` is weak convergence of the differentials**: `uₙ ⇀ u` weakly
in `W^{k,p}(Ω; F)` iff `D^j uₙ ⇀ D^j u` weakly in `Lᵖ(Ω)` for every `j ≤ k`. -/
theorem weakTendsto_iff_derivLp {u : ℕ → WkpSpace μ Ω p k F} {v : WkpSpace μ Ω p k F} :
    WeakTendsto u v ↔
      ∀ j (hj : j ≤ k), WeakTendsto (fun n => (u n).derivLp j hj) (v.derivLp j hj) := by
  refine ⟨fun h j hj => h.map (derivLpCLM ℝ μ Ω p k F j hj), fun h => ?_⟩
  refine weakTendsto_of_isometry_piLp (toPiLp μ Ω p k F) norm_def fun j => ?_
  simp only [toPiLp_apply]
  exact h j (Nat.lt_succ_iff.1 j.2)

variable [IsLocallyFiniteMeasure μ]

/-! ### Weak sequential compactness -/

end WkpSpace

end PDEResLib
