import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Weak.Basic
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.LpWeakSequentialCompactness
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# Weak sequential compactness of bounded sets of `Lᵖ(ν; V)`, `1 < p < ∞`

Let `ν` be a σ-finite measure on a countably generated measurable space, `V` a finite-dimensional
real normed space and `1 < p < ∞`. Every bounded sequence in `Lᵖ(ν; V)` has a weakly convergent
subsequence (`PDEResLib.exists_subseq_weakTendsto_Lp`). No finiteness of `ν` is needed, so this
applies to `Lᵖ(Ω)` for every open `Ω ⊆ ℝⁿ`, bounded or not.

## Main results

* `PDEResLib.weakTendsto_Lp_iff_compLp`: weak convergence in `Lᵖ(ν; V)` is weak convergence of
  the components `c ∘ uₙ`, `c ∈ V*`.
* `PDEResLib.exists_subseq_weakTendsto_Lp`: weak sequential compactness of bounded sets of
  `Lᵖ(ν; V)`.

## Implementation notes

The real-valued case for a finite measure is `LpDuality.exists_subseq_weakTendsto`
(`Toolkit/FunctionalAnalysis/WeakConvergence`). Two retractions reduce the general case to it:

* the coordinates of a linear isomorphism `V ≃ ℝⁿ` make `Lᵖ(ν; V)` a retract of `Lᵖ(ν; ℝ)ⁿ`;
* for a weight `w > 0` with `∫ w dν < ∞` (σ-finiteness), multiplication by `w^{-1/p}` is an
  isometry `Lᵖ(ν; V) → Lᵖ(w ν; V)` onto a space over the finite measure `w ν`, with inverse the
  multiplication by `w^{1/p}`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

open WeakConv

variable {α : Type*} [MeasurableSpace α] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ≥0∞}

variable [Fact (1 ≤ p)]

/-- Multiplication by `c` maps `L^p(ν₁)` into `L^p(ν₂)` when it satisfies the norm bound `hcf`. -/
private theorem memLp_smul_of_eLpNorm_le {ν₁ ν₂ : Measure α} {c : α → ℝ}
    (hcf : ∀ f : α → V, AEStronglyMeasurable f ν₁ →
      eLpNorm (fun x ↦ c x • f x) p ν₂ ≤ eLpNorm f p ν₁) (f : Lp V p ν₁) :
    MemLp (fun x ↦ c x • f x) p ν₂ :=
  ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').2
    ((hcf f (Lp.aestronglyMeasurable f)).trans_lt (Lp.eLpNorm_lt_top f)))

/-- Multiplication by a measurable real function `c` as a continuous linear map
`Lᵖ(ν₁; V) → Lᵖ(ν₂; V)`, for `ν₂ ≪ ν₁` and `‖c f‖_{Lᵖ(ν₂)} ≤ ‖f‖_{Lᵖ(ν₁)}`. -/
private def mulLp {ν₁ ν₂ : Measure α} (hν : ν₂ ≪ ν₁) {c : α → ℝ}
    (hcf : ∀ f : α → V, AEStronglyMeasurable f ν₁ →
      eLpNorm (fun x ↦ c x • f x) p ν₂ ≤ eLpNorm f p ν₁) :
    Lp V p ν₁ →L[ℝ] Lp V p ν₂ :=
  have hmem := memLp_smul_of_eLpNorm_le hcf
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp _
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _), hν.ae_le (Lp.coeFn_add f g)]
          with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, smul_add]
      map_smul' := fun a f ↦ by
        refine Lp.ext ?_
        filter_upwards [(hmem (a • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul a ((hmem f).toLp _), hν.ae_le (Lp.coeFn_smul a f)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_comm] }
    1 fun f ↦ by
      change ‖(hmem f).toLp _‖ ≤ 1 * ‖f‖
      rw [Lp.norm_toLp, one_mul, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (hcf f (Lp.aestronglyMeasurable f))

/-- The multiplication operator `mulLp` is given almost everywhere by `c • f`. -/
private theorem coeFn_mulLp {ν₁ ν₂ : Measure α} (hν : ν₂ ≪ ν₁) {c : α → ℝ}
    (hcf : ∀ f : α → V, AEStronglyMeasurable f ν₁ →
      eLpNorm (fun x ↦ c x • f x) p ν₂ ≤ eLpNorm f p ν₁) (f : Lp V p ν₁) :
    mulLp hν hcf f =ᵐ[ν₂] fun x ↦ c x • f x :=
  MemLp.coeFn_toLp (memLp_smul_of_eLpNorm_le hcf f)

/-- **Change of density as a retraction**: for a measurable weight `w > 0`, `Lᵖ(ν; V)` is a
retract of `Lᵖ(w ν; V)` (`p < ∞`): multiplication by `w^{-1/p}` and by `w^{1/p}` are continuous
linear maps whose composite is the identity of `Lᵖ(ν; V)`. -/
private theorem exists_retraction_withDensity (hpt : p ≠ ⊤) (ν : Measure α) {w : α → ℝ≥0}
    (hw : Measurable w) (hpos : ∀ x, 0 < w x) :
    ∃ (A : Lp V p ν →L[ℝ] Lp V p (ν.withDensity fun x ↦ (w x : ℝ≥0∞)))
      (B : Lp V p (ν.withDensity fun x ↦ (w x : ℝ≥0∞)) →L[ℝ] Lp V p ν), ∀ f, B (A f) = f := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  set ν' := ν.withDensity fun x ↦ (w x : ℝ≥0∞)
  have hνν' : ν ≪ ν' := withDensity_absolutelyContinuous' hw.coe_nnreal_ennreal.aemeasurable
    (Eventually.of_forall fun x ↦ ENNReal.coe_ne_zero.2 (hpos x).ne')
  have hν'ν : ν' ≪ ν := withDensity_absolutelyContinuous _ _
  have hc₁ : Measurable fun x ↦ (((w x)⁻¹ ^ p.toReal⁻¹ : ℝ≥0) : ℝ) :=
    (hw.inv.pow_const _).coe_nnreal_real
  have hc₂ : Measurable fun x ↦ ((w x ^ p.toReal⁻¹ : ℝ≥0) : ℝ) :=
    (hw.pow_const _).coe_nnreal_real
  -- change of density, `‖w^{1/p} f‖_{Lᵖ(ν)} = ‖f‖_{Lᵖ(ν')}`
  have hdens : ∀ f : α → V, AEStronglyMeasurable f ν →
      eLpNorm (fun x ↦ ((w x ^ p.toReal⁻¹ : ℝ≥0) : ℝ) • f x) p ν = eLpNorm f p ν' := fun f hf ↦ by
    simpa only [NNReal.coe_rpow, one_div, ENNReal.ofReal_coe_nnreal] using
      eLpNorm_rpow_smul (w := fun x ↦ (w x : ℝ)) hw.coe_nnreal_real.aemeasurable
        (ae_of_all _ fun x ↦ (w x).val_nonneg) hp0 hpt hf
  have hone : ∀ x, ((w x ^ p.toReal⁻¹ : ℝ≥0) : ℝ) * (((w x)⁻¹ ^ p.toReal⁻¹ : ℝ≥0) : ℝ) = 1 :=
    fun x ↦ by
      rw [← NNReal.coe_mul, ← NNReal.mul_rpow, mul_inv_cancel₀ (hpos x).ne', NNReal.one_rpow,
        NNReal.coe_one]
  have h1 : ∀ f : α → V, AEStronglyMeasurable f ν →
      eLpNorm (fun x ↦ (((w x)⁻¹ ^ p.toReal⁻¹ : ℝ≥0) : ℝ) • f x) p ν' ≤ eLpNorm f p ν :=
    fun f hf ↦ by
      have := hdens (fun x ↦ (((w x)⁻¹ ^ p.toReal⁻¹ : ℝ≥0) : ℝ) • f x)
        (hc₁.aestronglyMeasurable.fun_smul hf)
      simp only [smul_smul, hone, one_smul] at this
      exact this.symm.le
  have h2 : ∀ f : α → V, AEStronglyMeasurable f ν' →
      eLpNorm (fun x ↦ ((w x ^ p.toReal⁻¹ : ℝ≥0) : ℝ) • f x) p ν ≤ eLpNorm f p ν' := fun f hf ↦
    (hdens f (hf.mono_ac hνν')).le
  refine ⟨mulLp hν'ν h1, mulLp hνν' h2, fun f ↦ Lp.ext ?_⟩
  filter_upwards [coeFn_mulLp hνν' h2 (mulLp hν'ν h1 f),
    hνν'.ae_le (coeFn_mulLp hν'ν h1 f)] with x h1 h2
  rw [h1, h2, smul_smul, hone, one_smul]

/-- **Coordinates as a retraction**: for a finite-dimensional `V`, `Lᵖ(ν; V)` is a retract of
`Lᵖ(ν; ℝ)ⁿ`, `n = dim V`. -/
private theorem exists_retraction_pi [FiniteDimensional ℝ V] (ν : Measure α) :
    ∃ (c : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ)
      (B : (Fin (Module.finrank ℝ V) → Lp ℝ p ν) →L[ℝ] Lp V p ν),
      ∀ f, B (fun i ↦ (c i).compLp f) = f := by
  classical
  set n := Module.finrank ℝ V
  let e : V ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  let c : Fin n → V →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp (e : V →L[ℝ] _)
  let s : Fin n → ℝ →L[ℝ] V := fun i ↦
    (e.symm : (Fin n → ℝ) →L[ℝ] V).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i)
  refine ⟨c, ∑ i, ((s i).compLpL p ν).comp (ContinuousLinearMap.proj i), fun f ↦ Lp.ext ?_⟩
  have h1 : ∀ i, ∀ᵐ x ∂ν, ((s i).compLp ((c i).compLp f)) x = s i (c i (f x)) := fun i ↦ by
    filter_upwards [(s i).coeFn_compLp ((c i).compLp f), (c i).coeFn_compLp f] with x h h'
    rw [h, h']
  filter_upwards [ae_all_iff.2 h1, Lp.coeFn_finsetSum Finset.univ
    fun i ↦ (s i).compLp ((c i).compLp f)] with x hx hsum
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  change ((∑ i, (s i).compLp ((c i).compLp f) : Lp V p ν) : α → V) x = f x
  rw [hsum, Finset.sum_apply]
  simp only [hx, s, c, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.single_apply, ContinuousLinearEquiv.coe_coe]
  rw [← map_sum, Finset.univ_sum_single, e.symm_apply_apply]

/-! ### Weak convergence through coordinates -/

/-- **Weak convergence in `Lᵖ(ν; V)` is tested on the components**: for a finite-dimensional `V`,
`uₙ ⇀ u` weakly in `Lᵖ(ν; V)` iff `c ∘ uₙ ⇀ c ∘ u` weakly in `Lᵖ(ν; ℝ)` for every
`c ∈ V*` (any `1 ≤ p ≤ ∞` and any measure `ν`). -/
theorem weakTendsto_Lp_iff_compLp [FiniteDimensional ℝ V] {ν : Measure α} {u : ℕ → Lp V p ν}
    {u₀ : Lp V p ν} :
    WeakTendsto u u₀ ↔ ∀ c : V →L[ℝ] ℝ, WeakTendsto (fun n ↦ c.compLp (u n)) (c.compLp u₀) := by
  refine ⟨fun h c ↦ h.map (c.compLpL p ν), fun h ↦ ?_⟩
  obtain ⟨c, B, hB⟩ := exists_retraction_pi (V := V) (p := p) ν
  have hc : WeakTendsto (fun n i ↦ (c i).compLp (u n)) fun i ↦ (c i).compLp u₀ :=
    weakTendsto_pi_iff.2 fun i ↦ h (c i)
  simpa only [hB] using hc.map B

/-! ### Weak sequential compactness -/

/-- **Weak sequential compactness of bounded sets of `Lᵖ(ν; V)`**, `1 < p < ∞`: for a σ-finite
measure `ν` on a countably generated measurable space and a finite-dimensional real normed space
`V`, every bounded sequence in `Lᵖ(ν; V)` has a weakly convergent subsequence. -/
theorem exists_subseq_weakTendsto_Lp [MeasurableSpace.CountablyGenerated α] [FiniteDimensional ℝ V]
    {ν : Measure α} [SigmaFinite ν] (hp1 : 1 < p) (hpt : p ≠ ⊤) (u : ℕ → Lp V p ν) {M : ℝ}
    (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (ulim : Lp V p ν), StrictMono φ ∧ WeakTendsto (fun n ↦ u (φ n)) ulim := by
  -- the conjugate exponent
  set q : ℝ≥0∞ := ENNReal.conjExponent p
  have : ENNReal.HolderConjugate p q := ENNReal.HolderConjugate.conjExponent hp1.le
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hpt.lt_top
  have hqt : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp1.ne'
  -- a finite measure `ν' = w ν` with `w > 0`
  obtain ⟨w, hpos, hw, hwint⟩ := exists_pos_lintegral_lt_of_sigmaFinite ν one_ne_zero
  set ν' := ν.withDensity fun x ↦ (w x : ℝ≥0∞)
  have : IsFiniteMeasure ν' :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact hwint.trans ENNReal.one_lt_top⟩
  obtain ⟨A₁, B₁, hBA₁⟩ := exists_retraction_withDensity (V := V) hpt ν hw hpos
  obtain ⟨c, B₂, hBA₂⟩ := exists_retraction_pi (V := V) (p := p) ν'
  refine exists_subseq_weakTendsto_of_retraction A₁ B₁ hBA₁ ?_ u hM
  refine exists_subseq_weakTendsto_of_retraction
    (ContinuousLinearMap.pi fun i ↦ (c i).compLpL p ν') B₂ hBA₂ ?_
  refine fun y M hM ↦ exists_subseq_weakTendsto_pi (fun i z M' hM' ↦ ?_) y hM
  exact LpDuality.exists_subseq_weakTendsto (q := q) hp1 hpt hq1 hqt z hM'

end PDEResLib
