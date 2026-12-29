import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Weak.Lp
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Space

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
  have hψp : MemLp ψ p.conjExponent (μ.restrict Ω) := hψ.memLp_of_hasCompactSupport hψc
  have hint (g : Lp G p (μ.restrict Ω)) : Integrable (fun x ↦ ψ x • g x) (μ.restrict Ω) :=
    memLp_one_iff_integrable.1 (hψp.smul (Lp.memLp g))
  { toFun := fun g ↦ ∫ x in Ω, ψ x • g x ∂μ
    map_add' := fun f g ↦ by
      rw [← integral_add (hint f) (hint g)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add f g] with x hx
      rw [hx, Pi.add_apply, smul_add]
    map_smul' := fun c f ↦ by
      rw [RingHom.id_apply, ← integral_smul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [hx, Pi.smul_apply, smul_comm]
    cont := continuous_iff_continuousAt.2 fun g₀ ↦
      tendsto_setIntegral_smul_of_tendsto_Lp hψ hψc (h := fun g ↦ g) tendsto_id }

/-- If `ψ` is continuous and `ψ` has compact support, then `setIntegralSmulCLM (μ := μ) hψ hψc g`
is the integral `∫ x in Ω, ψ x • g x ∂μ`. -/
private theorem setIntegralSmulCLM_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (g : Lp G p (μ.restrict Ω)) :
    setIntegralSmulCLM (μ := μ) hψ hψc g = ∫ x in Ω, ψ x • g x ∂μ := rfl

omit [CompleteSpace F] in
/-- **Weak limits keep weak derivatives**: if `fₙ ⇀ f` weakly in `Lᵖ(Ω; F)` and `gₙ ⇀ g` weakly in
`L^q(Ω; F)`, `1 ≤ p, q ≤ ∞`, and `gₙ` is a weak derivative of `fₙ` along `v` on `Ω`, then `g` is a
weak derivative of `f` along `v` on `Ω`. -/
theorem hasWeakLineDeriv_of_weakTendsto {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f : ℕ → Lp F p (μ.restrict Ω)} {g : ℕ → Lp F q (μ.restrict Ω)}
    {f₀ : Lp F p (μ.restrict Ω)} {g₀ : Lp F q (μ.restrict Ω)} {v : E}
    (hf : WeakTendsto f f₀) (hg : WeakTendsto g g₀)
    (h : ∀ n, HasWeakLineDeriv μ Ω (f n) v (g n)) : HasWeakLineDeriv μ Ω f₀ v g₀ := by
  refine ⟨locallyIntegrableOn_of_memLp_restrict (Lp.memLp f₀) Fact.out,
    locallyIntegrableOn_of_memLp_restrict (Lp.memLp g₀) Fact.out, fun φ ↦ ?_⟩
  have hψ : Continuous fun x ↦ fderiv ℝ φ x v :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψc : HasCompactSupport fun x ↦ fderiv ℝ φ x v := φ.hasCompactSupport.fderiv_apply ℝ v
  have h₁ := hf.map (setIntegralSmulCLM (μ := μ) (G := F) hψ hψc)
  have h₂ := hg.map (-setIntegralSmulCLM (μ := μ) (G := F) φ.continuous φ.hasCompactSupport)
  simp only [neg_apply, setIntegralSmulCLM_apply] at h₁ h₂
  simp only [fun n ↦ (h n).2.2 φ] at h₁
  exact weakTendsto_unique h₁ h₂

/-- **Weak limits keep weak differentials**: if `fₙ ⇀ f` weakly in `Lᵖ(Ω; F)`, `Dfₙ ⇀ Df` weakly
in `L^q(Ω; E →L[ℝ] F)`, `1 ≤ p, q ≤ ∞`, and `Dfₙ` is a weak differential of `fₙ` on `Ω`, then `Df`
is a weak differential of `f` on `Ω`. -/
theorem hasWeakFDeriv_of_weakTendsto {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : ℕ → Lp F p (μ.restrict Ω)}
    {Df : ℕ → Lp (E →L[ℝ] F) q (μ.restrict Ω)} {f₀ : Lp F p (μ.restrict Ω)}
    {Df₀ : Lp (E →L[ℝ] F) q (μ.restrict Ω)} (hf : WeakTendsto f f₀) (hDf : WeakTendsto Df Df₀)
    (h : ∀ n, HasWeakFDeriv μ Ω (f n) (Df n)) : HasWeakFDeriv μ Ω f₀ Df₀ := by
  refine ⟨locallyIntegrableOn_of_memLp_restrict (Lp.memLp Df₀) Fact.out, fun v ↦ ?_⟩
  set L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have hL := hasWeakLineDeriv_of_weakTendsto hf (hDf.map (L.compLpL q (μ.restrict Ω)))
    fun n ↦ ((h n).2 v).congr_ae (Filter.EventuallyEq.refl _ _)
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
    {x : ℕ → X} {a : X} (h : ∀ i, WeakTendsto (fun n ↦ T (x n) i) (T a i)) :
    WeakTendsto x a :=
  weakTendsto_of_weakTendsto_map (T := T.mkContinuous 1 fun x ↦ by rw [one_mul, hT])
    (C := 1) (fun x ↦ by rw [one_mul, LinearMap.mkContinuous_apply, hT])
    (weakTendsto_piLp_iff.2 h)

/-- Weak sequential compactness of bounded sets passes from the factors of a finite `ℓᵖ` product
to a space embedded in it by a linear isometry with closed range. -/
private theorem exists_subseq_weakTendsto_of_isometry_piLp (T : X →ₗ[ℝ] PiLp p β)
    (hT : ∀ x, ‖x‖ = ‖T x‖) (hcl : IsClosed (Set.range T))
    (h : ∀ i (y : ℕ → β i) (M : ℝ), (∀ n, ‖y n‖ ≤ M) →
      ∃ (φ : ℕ → ℕ) (b : β i), StrictMono φ ∧ WeakTendsto (fun n ↦ y (φ n)) b)
    (x : ℕ → X) {M : ℝ} (hM : ∀ n, ‖x n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (a : X), StrictMono φ ∧ WeakTendsto (fun n ↦ x (φ n)) a :=
  exists_subseq_weakTendsto_of_isClosed_range (T.mkContinuous 1 fun x ↦ by rw [one_mul, hT])
    (C := 1) (fun x ↦ by rw [one_mul, LinearMap.mkContinuous_apply, hT]) hcl
    (fun y _ hy ↦ exists_subseq_weakTendsto_piLp h y hy) x hM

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
      ∀ j (hj : j ≤ k), WeakTendsto (fun n ↦ (u n).derivLp j hj) (v.derivLp j hj) := by
  refine ⟨fun h j hj ↦ h.map (derivLpCLM ℝ μ Ω p k F j hj), fun h ↦ ?_⟩
  refine weakTendsto_of_isometry_piLp (toPiLp μ Ω p k F) norm_def fun j ↦ ?_
  simp only [toPiLp_apply]
  exact h j (Nat.lt_succ_iff.1 j.isLt)

omit [Fact (1 ≤ p)] in
/-- `D^0 u` is `u`, through the identification `F ≃ FrobeniusMultilinear E F 0`. -/
private theorem derivLp_zero_eq (u : WkpSpace μ Ω p k F) :
    u.derivLp 0 (Nat.zero_le k) =
      (((FrobeniusMultilinear.continuousLinearEquiv E F 0).symm :
          (E [×0]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F 0).comp
        ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv :
          F →L[ℝ] E [×0]→L[ℝ] F)).compLp u.toLp := by
  refine Lp.ext ?_
  filter_upwards [coeFn_derivLp 0 (Nat.zero_le k) u, ContinuousLinearMap.coeFn_compLp
    (((FrobeniusMultilinear.continuousLinearEquiv E F 0).symm :
          (E [×0]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F 0).comp
        ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv :
          F →L[ℝ] E [×0]→L[ℝ] F)) u.toLp] with x h1 h2
  rw [h1, h2, weakIteratedFDeriv_zero_apply]
  rfl

variable [IsLocallyFiniteMeasure μ]

/-- **Weak limits of the differentials are the differentials of a weak limit**: if `uₙ ∈ W^{k,p}`
and `D^j uₙ ⇀ G j` weakly in `Lᵖ(Ω)` for every `j ≤ k` (`1 ≤ p ≤ ∞`), then there is
`u ∈ W^{k,p}(Ω; F)` with `D^j u = G j` for `j ≤ k`, and `uₙ ⇀ u` weakly in `W^{k,p}`. -/
theorem exists_derivLp_eq_of_weakTendsto {u : ℕ → WkpSpace μ Ω p k F}
    {G : ∀ j : ℕ, Lp (FrobeniusMultilinear E F j) p (μ.restrict Ω)}
    (hG : ∀ j (hj : j ≤ k), WeakTendsto (fun n ↦ (u n).derivLp j hj) (G j)) :
    ∃ v : WkpSpace μ Ω p k F, (∀ j (hj : j ≤ k), v.derivLp j hj = G j) ∧ WeakTendsto u v := by
  set G' : PiLp p (fun j : Fin (k + 1) ↦ Lp (FrobeniusMultilinear E F j) p (μ.restrict Ω)) :=
    WithLp.toLp p fun j ↦ G j
  have hconv : WeakTendsto (fun n ↦ toPiLp μ Ω p k F (u n)) G' :=
    weakTendsto_piLp_iff.2 fun j ↦ hG j (Nat.lt_succ_iff.1 j.isLt)
  have hmem : G' ∈ Set.range (toPiLp μ Ω p k F) :=
    mem_of_weakTendsto_of_isClosed_of_convex isClosed_range_toPiLp
      (LinearMap.range (toPiLp μ Ω p k F)).convex (fun n ↦ Set.mem_range_self _) hconv
  obtain ⟨v, hv⟩ := hmem
  have hvG : ∀ j (hj : j ≤ k), v.derivLp j hj = G j := fun j hj ↦ by
    have := congrArg (fun H ↦ H ⟨j, Nat.lt_succ_of_le hj⟩) hv
    simpa [G'] using this
  refine ⟨v, hvG, weakTendsto_iff_derivLp.2 fun j hj ↦ ?_⟩
  rw [hvG j hj]
  exact hG j hj

/-- **Weak limits in `Lᵖ` of `W^{k,p}` functions with weakly convergent differentials**: if
`uₙ ∈ W^{k,p}(Ω; F)`, `uₙ ⇀ f` weakly in `Lᵖ(Ω; F)` and `D^j uₙ ⇀ G j` weakly in `Lᵖ(Ω)` for
`1 ≤ j ≤ k` (`1 ≤ p ≤ ∞`), then `f` is the class of some `u ∈ W^{k,p}` with `D^j u = G j` for
`1 ≤ j ≤ k`, and `uₙ ⇀ u` weakly in `W^{k,p}`. -/
theorem exists_toLp_eq_of_weakTendsto {u : ℕ → WkpSpace μ Ω p k F} {f : Lp F p (μ.restrict Ω)}
    {G : ∀ j : ℕ, Lp (FrobeniusMultilinear E F j) p (μ.restrict Ω)}
    (h0 : WeakTendsto (fun n ↦ (u n).toLp) f)
    (hG : ∀ j (hj : j ≤ k), 0 < j → WeakTendsto (fun n ↦ (u n).derivLp j hj) (G j)) :
    ∃ v : WkpSpace μ Ω p k F, v.toLp = f ∧ (∀ j (hj : j ≤ k), 0 < j → v.derivLp j hj = G j) ∧
      WeakTendsto u v := by
  set Φ : F →L[ℝ] FrobeniusMultilinear E F 0 :=
    ((FrobeniusMultilinear.continuousLinearEquiv E F 0).symm :
          (E [×0]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F 0).comp
        ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv :
          F →L[ℝ] E [×0]→L[ℝ] F)
  let G' : ∀ j : ℕ, Lp (FrobeniusMultilinear E F j) p (μ.restrict Ω) := fun j ↦
    match j with
    | 0 => Φ.compLp f
    | j + 1 => G (j + 1)
  have hG' : ∀ j (hj : j ≤ k), WeakTendsto (fun n ↦ (u n).derivLp j hj) (G' j) := by
    intro j hj
    cases j with
    | zero =>
      have e : ∀ n, (u n).derivLp 0 hj = Φ.compLpL p (μ.restrict Ω) (u n).toLp :=
        fun n ↦ derivLp_zero_eq (u n)
      simp only [e]
      exact h0.map (Φ.compLpL p (μ.restrict Ω))
    | succ j => exact hG (j + 1) hj (Nat.succ_pos j)
  obtain ⟨v, hvG, hv⟩ := exists_derivLp_eq_of_weakTendsto hG'
  refine ⟨v, weakTendsto_unique (hv.map (toLpCLM ℝ μ Ω p k F)) h0, fun j hj hj0 ↦ ?_, hv⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
  exact hvG (j + 1) hj

/-! ### Weak sequential compactness -/

/-- **Weak sequential compactness of bounded sets of `W^{k,p}(Ω; F)`**, `1 < p < ∞`, `F`
finite-dimensional, `Ω` any open set: every bounded sequence in `W^{k,p}(Ω; F)` has a weakly
convergent subsequence. -/
theorem exists_subseq_weakTendsto [FiniteDimensional ℝ F] (hp1 : 1 < p) (hpt : p ≠ ⊤)
    (u : ℕ → WkpSpace μ Ω p k F) {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : WkpSpace μ Ω p k F), StrictMono φ ∧
      WeakTendsto (fun n ↦ u (φ n)) v := by
  have : ∀ j, FiniteDimensional ℝ (FrobeniusMultilinear E F j) := fun j ↦
    LinearEquiv.finiteDimensional
      ((FrobeniusMultilinear.continuousLinearEquiv E F j).symm.toLinearEquiv)
  exact exists_subseq_weakTendsto_of_isometry_piLp (toPiLp μ Ω p k F) norm_def
    isClosed_range_toPiLp (fun j z _ hz ↦ exists_subseq_weakTendsto_Lp hp1 hpt z hz) u hM

/-- **Bounded sequences converging weakly in `Lᵖ` converge weakly in `W^{k,p}`**: let
`1 < p < ∞` and `F` finite-dimensional. If `(uₙ)` is bounded in `W^{k,p}(Ω; F)` and `uₙ ⇀ f`
weakly in `Lᵖ(Ω; F)` (e.g. `uₙ → f` in `Lᵖ`), then `f` is the class of some `u ∈ W^{k,p}(Ω; F)`
and the whole sequence converges weakly to `u` in `W^{k,p}`. -/
theorem exists_weakTendsto_of_weakTendsto_toLp [FiniteDimensional ℝ F] (hp1 : 1 < p)
    (hpt : p ≠ ⊤) (u : ℕ → WkpSpace μ Ω p k F) {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M)
    {f : Lp F p (μ.restrict Ω)} (h : WeakTendsto (fun n ↦ (u n).toLp) f) :
    ∃ v : WkpSpace μ Ω p k F, v.toLp = f ∧ WeakTendsto u v := by
  -- every subsequence has a further subsequence converging weakly to an element over `f`
  have key : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ (ms : ℕ → ℕ) (v : WkpSpace μ Ω p k F),
      v.toLp = f ∧ WeakTendsto (fun n ↦ u (ns (ms n))) v := by
    intro ns hns
    obtain ⟨ms, v, hms, hv⟩ := exists_subseq_weakTendsto hp1 hpt (fun n ↦ u (ns n)) fun n ↦ hM _
    refine ⟨ms, v, weakTendsto_unique (hv.map (toLpCLM ℝ μ Ω p k F)) ?_, hv⟩
    exact weakTendsto_comp_tendsto_atTop h (hns.comp hms.tendsto_atTop)
  obtain ⟨-, v, hvf, -⟩ := key id tendsto_id
  refine ⟨v, hvf, weakTendsto_of_forall_subseq fun ns hns ↦ ?_⟩
  obtain ⟨ms, v', hv'f, hv'⟩ := key ns hns
  obtain rfl : v' = v := ext (hv'f.trans hvf.symm)
  exact ⟨ms, hv'⟩

end WkpSpace

end PDEResLib
