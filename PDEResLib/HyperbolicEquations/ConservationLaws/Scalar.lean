import PDEResLib.HyperbolicEquations.ConservationLaws.EntropyPair
import PDEResLib.Toolkit.PDE.WeakLimits.DivCurl.Lemma
import PDEResLib.Toolkit.PDE.WeakLimits.YoungMeasures.StrongConvergence

/-!
# Compactness for scalar conservation laws in one space dimension

Let `(uₖ)` be bounded in `L^∞(Ω)`, `Ω` a bounded open subset of the `(t, x)`-plane, such that
`∂ₜ uₖ + ∂ₓ f(uₖ)` and `∂ₜ f(uₖ) + ∂ₓ F(uₖ)`, `F' = f'²`, are relatively compact in `H⁻¹(Ω)`. Then
`uₖ ⇀ ū` implies `f(uₖ) ⇀ f(ū)`, although `f` is nonlinear. If `f` is not affine on any interval,
then `uₖ → ū` in measure, hence in `Lᵖ(Ω)` for every `p < ∞` (Tartar).

## Main results

* `PDEResLib.ScalarLaw.IsEntropyCompact.exists_subseq_youngMeasure`: a subsequence generates a Young
  measure that commutes with the entropy pairs `(u, f)` and `(f, F)`.
* `PDEResLib.ScalarLaw.IsEntropyCompact.tendstoSetIntegral_flux`: **weak continuity of the flux**.
* `PDEResLib.ScalarLaw.tendstoInMeasure`: **strong convergence** for a nowhere affine flux.
* `PDEResLib.ScalarLaw.IsEntropyCompact.tendsto_eLpNorm`: convergence in `Lᵖ`, `p < ∞`.
* `PDEResLib.ScalarLaw.IsEntropyCompact.exists_subseq_tendsto`: the same for a subsequence, without
  a weak limit given in advance.

## Implementation notes

The plane is a real inner-product space `E` with an orthonormal basis `b` indexed by `Fin 2`; `b 0`
is the direction of `t` and `b 1` that of `x`. By the div–curl lemma for the fields `(-f(uₖ), uₖ)`
and `(f(uₖ), F(uₖ))`, the Young measure satisfies `⟨u F - f²⟩ = ⟨u⟩⟨F⟩ - ⟨f⟩²`; the rest is
`PDEResLib.integral_eq_of_commutation`.
-/

open MeasureTheory ProbabilityTheory TopologicalSpace Filter Topology Set WeakConv
open scoped ENNReal NNReal RealInnerProductSpace Distributions BoundedContinuousFunction ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}

/-! ### Rotation in the plane -/

/-- The rotation `(α, β) ↦ (-β, α)` of the plane with orthonormal basis `b`. -/
def planeRotation (b : OrthonormalBasis (Fin 2) ℝ E) : E →L[ℝ] E :=
  (innerSL ℝ (b 0)).smulRight (b 1) - (innerSL ℝ (b 1)).smulRight (b 0)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The inner product with a rotated vector. -/
theorem inner_planeRotation (b : OrthonormalBasis (Fin 2) ℝ E) (z w : E) :
    ⟪planeRotation b z, w⟫ = ⟪b 0, z⟫ * ⟪b 1, w⟫ - ⟪b 1, z⟫ * ⟪b 0, w⟫ := by
  simp [planeRotation, inner_sub_left, inner_smul_left]

/-- **In the plane, the curl of the rotated field is the divergence.** -/
theorem H1Neg.curl_planeRotation (b : OrthonormalBasis (Fin 2) ℝ E) (z : Lp E 2 (μ.restrict Ω)) :
    curl μ Ω (b 0) (b 1) ((planeRotation b).compLpL 2 (μ.restrict Ω) z) =
      divergence μ Ω z := by
  have h (i : Fin 2) : ∀ᵐ x ∂μ.restrict Ω,
      lpInner (μ.restrict Ω) (b i) ((planeRotation b).compLpL 2 (μ.restrict Ω) z) x =
        ⟪b i, planeRotation b (z x)⟫ := by
    filter_upwards [coeFn_lpInner (b i) ((planeRotation b).compLpL 2 (μ.restrict Ω) z),
      (planeRotation b).coeFn_compLpL z] with x h1 h2
    rw [h1, h2]
  have h1 : lpInner (μ.restrict Ω) (b 1) ((planeRotation b).compLpL 2 (μ.restrict Ω) z) =
      lpInner (μ.restrict Ω) (b 0) z := by
    refine Lp.ext ?_
    filter_upwards [h 1, coeFn_lpInner (b 0) z] with x h2 h3
    rw [h2, h3, real_inner_comm, inner_planeRotation]
    simp
  have h0 : lpInner (μ.restrict Ω) (b 0) ((planeRotation b).compLpL 2 (μ.restrict Ω) z) =
      -lpInner (μ.restrict Ω) (b 1) z := by
    refine Lp.ext ?_
    filter_upwards [h 0, coeFn_lpInner (b 1) z,
      Lp.coeFn_neg (lpInner (μ.restrict Ω) (b 1) z)] with x h2 h3 h4
    rw [h2, h4, Pi.neg_apply, h3, real_inner_comm, inner_planeRotation]
    simp
  rw [curl_eq_sub, h1, h0, map_neg, sub_neg_eq_add, divergence_eq_sum b, Fin.sum_univ_two]

/-! ### Young measures of bounded sequences -/

namespace ScalarLaw

/-- `g` cut off outside `[-M, M]`, as a bounded continuous function. -/
private def clampFun (M : ℝ) (g : ℝ → ℝ) (hg : Continuous g) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ g (max (-M) (min M y)))
    (hg.comp (continuous_const.max (continuous_const.min continuous_id)))
    ((isCompact_Icc (a := -|M|) (b := |M|)).exists_bound_of_continuousOn hg.continuousOn).choose
    fun _ ↦ ((isCompact_Icc (a := -|M|) (b := |M|)).exists_bound_of_continuousOn
      hg.continuousOn).choose_spec _ ⟨(neg_le_neg (le_abs_self M)).trans (le_max_left _ _),
        max_le ((neg_le_abs M)) ((min_le_left _ _).trans (le_abs_self M))⟩

/-- On `[-M, M]`, `clampFun M g` is `g`. -/
private theorem clampFun_apply {M : ℝ} {g : ℝ → ℝ} (hg : Continuous g) {y : ℝ} (hy : |y| ≤ M) :
    clampFun M g hg y = g y := by
  have h := abs_le.1 hy
  change g (max (-M) (min M y)) = g y
  rw [min_eq_right h.2, max_eq_right h.1]

variable {u : ℕ → E → ℝ} {M : ℝ}

/-- The Young measure of a sequence with `|uₖ| ≤ M` is carried by `[-M, M]`. -/
theorem ae_abs_le_of_generatesYoungMeasure {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsFiniteMeasure ρ] {u : ℕ → α → ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (h : GeneratesYoungMeasure u ν ρ) (hM : ∀ k, ∀ᵐ x ∂ρ, |u k x| ≤ M) :
    ∀ᵐ x ∂ρ, ∀ᵐ y ∂ν x, |y| ≤ M := by
  let ψ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ min 1 (max 0 (|y| - M)))
    (continuous_const.min (continuous_const.max (continuous_abs.sub continuous_const))) 1
    fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _
  have hψ (y : ℝ) : ψ y = min 1 (max 0 (|y| - M)) := rfl
  have hψ0 (y : ℝ) : 0 ≤ ψ y := le_min zero_le_one (le_max_left _ _)
  have h1 := h (fun _ ↦ 1) ψ (integrable_const 1)
  simp only [one_mul] at h1
  have h2 (k : ℕ) : ∫ x, ψ (u k x) ∂ρ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hM k] with x hx
    rw [hψ, max_eq_left (by linarith), min_eq_right zero_le_one, Pi.zero_apply]
  simp only [h2] at h1
  have h3 : ∫ x, ∫ y, ψ y ∂(ν x) ∂ρ = 0 := tendsto_nhds_unique h1 tendsto_const_nhds |>.symm ▸ rfl
  have hm : StronglyMeasurable fun x ↦ ∫ y, ψ y ∂(ν x) :=
    ψ.continuous.stronglyMeasurable.integral_kernel
  have hi : Integrable (fun x ↦ ∫ y, ψ y ∂(ν x)) ρ := by
    refine Integrable.mono' (integrable_const ‖ψ‖) hm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    simpa using norm_integral_le_of_norm_le_const (μ := ν x) (ae_of_all _ ψ.norm_coe_le_norm)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ integral_nonneg hψ0) hi).1 h3]
    with x hx
  filter_upwards [(integral_eq_zero_iff_of_nonneg hψ0 (ψ.integrable (ν x))).1 hx] with y hy
  by_contra hlt
  have h5 : 0 < |y| - M := sub_pos.2 (not_le.1 hlt)
  have h6 : (0 : ℝ) < max 0 (|y| - M) := lt_max_of_lt_right h5
  have h4 : 0 < ψ y := by
    rw [hψ]
    exact lt_min one_pos h6
  exact h4.ne' hy

omit [BorelSpace E] in
/-- The fields `(g₁(uₖ), g₂(uₖ))` converge weakly in `L²` to `(⟨g₁⟩, ⟨g₂⟩)`. -/
private theorem weakTendsto_field [IsFiniteMeasure (μ.restrict Ω)]
    (b : OrthonormalBasis (Fin 2) ℝ E) {ν : Kernel E ℝ} [IsMarkovKernel ν]
    (h : GeneratesYoungMeasure u ν (μ.restrict Ω)) (g₁ g₂ : ℝ →ᵇ ℝ)
    {Z : ℕ → Lp E 2 (μ.restrict Ω)} {Z₀ : Lp E 2 (μ.restrict Ω)}
    (hZ : ∀ k, Z k =ᵐ[μ.restrict Ω] fun x ↦ g₁ (u k x) • b 0 + g₂ (u k x) • b 1)
    (hZ₀ : Z₀ =ᵐ[μ.restrict Ω] fun x ↦ (∫ y, g₁ y ∂(ν x)) • b 0 + (∫ y, g₂ y ∂(ν x)) • b 1)
    (hu : ∀ k, Measurable (u k)) : WeakTendsto Z Z₀ := by
  refine weakTendsto_of_tendsto_inner fun ψ ↦ ?_
  have hψ (i : Fin 2) : Integrable (fun x ↦ ⟪b i, ψ x⟫) (μ.restrict Ω) :=
    ((innerSL ℝ (b i)).comp_memLp' (Lp.memLp ψ)).integrable one_le_two
  have h1 := (h _ g₁ (hψ 0)).add (h _ g₂ (hψ 1))
  have hk (g : ℝ →ᵇ ℝ) : StronglyMeasurable fun x ↦ ∫ y, g y ∂(ν x) :=
    g.continuous.stronglyMeasurable.integral_kernel
  have hb (g : ℝ →ᵇ ℝ) (x : E) : ‖∫ y, g y ∂(ν x)‖ ≤ ‖g‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν x) (ae_of_all _ g.norm_coe_le_norm)
  have e₀ : ⟪Z₀, ψ⟫ = (∫ x in Ω, ⟪b 0, ψ x⟫ * ∫ y, g₁ y ∂(ν x) ∂μ) +
      ∫ x in Ω, ⟪b 1, ψ x⟫ * ∫ y, g₂ y ∂(ν x) ∂μ := by
    rw [L2.inner_def, ← integral_add
      ((hψ 0).mul_bdd (hk g₁).aestronglyMeasurable (ae_of_all _ (hb g₁)))
      ((hψ 1).mul_bdd (hk g₂).aestronglyMeasurable (ae_of_all _ (hb g₂)))]
    refine integral_congr_ae ?_
    filter_upwards [hZ₀] with x hx
    rw [hx, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  rw [e₀]
  refine h1.congr fun k ↦ ?_
  have hi (i : Fin 2) (g : ℝ →ᵇ ℝ) :
      Integrable (fun x ↦ ⟪b i, ψ x⟫ * g (u k x)) (μ.restrict Ω) :=
    (hψ i).mul_bdd (g.continuous.measurable.comp (hu k)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ g.norm_coe_le_norm _)
  rw [L2.inner_def, ← integral_add (hi 0 g₁) (hi 1 g₂)]
  refine integral_congr_ae ?_
  filter_upwards [hZ k] with x hx
  rw [hx, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The limit field `(⟨g₁⟩, ⟨g₂⟩)` is in `L²`. -/
private theorem memLp_mean_field [IsFiniteMeasure (μ.restrict Ω)]
    (b : OrthonormalBasis (Fin 2) ℝ E) (ν : Kernel E ℝ) [IsMarkovKernel ν] (g₁ g₂ : ℝ →ᵇ ℝ) :
    MemLp (fun x ↦ (∫ y, g₁ y ∂(ν x)) • b 0 + (∫ y, g₂ y ∂(ν x)) • b 1) 2 (μ.restrict Ω) := by
  have hk (g : ℝ →ᵇ ℝ) : MemLp (fun x ↦ ∫ y, g y ∂(ν x)) 2 (μ.restrict Ω) :=
    .of_bound g.continuous.stronglyMeasurable.integral_kernel.aestronglyMeasurable ‖g‖
      (ae_of_all _ fun x ↦ by
        simpa using norm_integral_le_of_norm_le_const (μ := ν x)
          (ae_of_all _ g.norm_coe_le_norm))
  have hs (g : ℝ →ᵇ ℝ) (e : E) : MemLp (fun x ↦ (∫ y, g y ∂(ν x)) • e) 2 (μ.restrict Ω) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight e).comp_memLp' (hk g)
  exact (hs g₁ (b 0)).add (hs g₂ (b 1))

/-! ### Commutation of the Young measure -/

variable [μ.IsAddHaarMeasure] {f : ℝ → ℝ} {Z W : ℕ → Lp E 2 (μ.restrict Ω)}

/-- **The div–curl lemma for the two entropy pairs.** If `(uₖ)` generates the Young measure `ν` and
`div (uₖ, f(uₖ))`, `div (f(uₖ), F(uₖ))` are relatively compact in `H⁻¹(Ω)`, then
`⟨u F - f²⟩ = ⟨u⟩⟨F⟩ - ⟨f⟩²` for almost every `ν_x`. -/
theorem commutation_of_generatesYoungMeasure (hΩ : Bornology.IsBounded (Ω : Set E))
    (b : OrthonormalBasis (Fin 2) ℝ E) (hf : ContDiff ℝ 1 f) (hu : ∀ k, Measurable (u k))
    (hM : ∀ k, ∀ᵐ x ∂μ.restrict Ω, |u k x| ≤ M)
    (hZ : ∀ k, Z k =ᵐ[μ.restrict Ω] fun x ↦ u k x • b 0 + f (u k x) • b 1)
    (hW : ∀ k, W k =ᵐ[μ.restrict Ω] fun x ↦ f (u k x) • b 0 + entropyFlux f (u k x) • b 1)
    (hdZ : IsCompact (closure (range fun k ↦ H1Neg.divergence μ Ω (Z k))))
    (hdW : IsCompact (closure (range fun k ↦ H1Neg.divergence μ Ω (W k))))
    {ν : Kernel E ℝ} [IsMarkovKernel ν] (hν : GeneratesYoungMeasure u ν (μ.restrict Ω)) :
    ∀ᵐ x ∂μ.restrict Ω, ∫ y, (y * entropyFlux f y - f y ^ 2) ∂(ν x) =
      (∫ y, y ∂(ν x)) * ∫ y, entropyFlux f y ∂(ν x) - (∫ y, f y ∂(ν x)) ^ 2 := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ.measure_lt_top⟩
  have hF := continuous_entropyFlux hf
  have hPc : Continuous fun y ↦ y * entropyFlux f y - f y ^ 2 :=
    (continuous_id.mul hF).sub (hf.continuous.pow 2)
  -- the four functions, cut off outside `[-M, M]`
  let g₁ := clampFun M (fun y ↦ y) continuous_id
  let g₂ := clampFun M f hf.continuous
  let g₃ := clampFun M (entropyFlux f) hF
  let P := clampFun M (fun y ↦ y * entropyFlux f y - f y ^ 2) hPc
  have hZ' (k : ℕ) : Z k =ᵐ[μ.restrict Ω] fun x ↦ g₁ (u k x) • b 0 + g₂ (u k x) • b 1 := by
    filter_upwards [hZ k, hM k] with x hx hx'
    rw [hx, clampFun_apply _ hx', clampFun_apply _ hx']
  have hW' (k : ℕ) : W k =ᵐ[μ.restrict Ω] fun x ↦ g₂ (u k x) • b 0 + g₃ (u k x) • b 1 := by
    filter_upwards [hW k, hM k] with x hx hx'
    rw [hx, clampFun_apply _ hx', clampFun_apply _ hx']
  -- the weak limits of the fields
  let Z₀ := (memLp_mean_field (μ := μ) (Ω := Ω) b ν g₁ g₂).toLp _
  let W₀ := (memLp_mean_field (μ := μ) (Ω := Ω) b ν g₂ g₃).toLp _
  have hZ₀ := (memLp_mean_field (μ := μ) (Ω := Ω) b ν g₁ g₂).coeFn_toLp
  have hW₀ := (memLp_mean_field (μ := μ) (Ω := Ω) b ν g₂ g₃).coeFn_toLp
  have hwZ : WeakTendsto Z Z₀ := weakTendsto_field b hν g₁ g₂ hZ' hZ₀ hu
  have hwW : WeakTendsto W W₀ := weakTendsto_field b hν g₂ g₃ hW' hW₀ hu
  let R := (planeRotation b).compLpL 2 (μ.restrict Ω)
  -- the curl of the rotated field is compact
  have hcurl (i j : Fin 2) :
      IsCompact (closure (range fun k ↦ H1Neg.curl μ Ω (b i) (b j) (R (Z k)))) := by
    have h01 (k : ℕ) : H1Neg.curl μ Ω (b 0) (b 1) (R (Z k)) = H1Neg.divergence μ Ω (Z k) :=
      H1Neg.curl_planeRotation b (Z k)
    have hself (i : Fin 2) (k : ℕ) : H1Neg.curl μ Ω (b i) (b i) (R (Z k)) = 0 := by
      rw [H1Neg.curl_eq_sub, sub_self]
    have h10 (k : ℕ) : H1Neg.curl μ Ω (b 1) (b 0) (R (Z k)) = -H1Neg.divergence μ Ω (Z k) := by
      rw [← h01, H1Neg.curl_eq_sub, H1Neg.curl_eq_sub, neg_sub]
    fin_cases i <;> fin_cases j
    · simp [hself]
    · simpa [h01] using hdZ
    · refine (hdZ.image continuous_neg).of_isClosed_subset isClosed_closure
        (closure_minimal ?_ (hdZ.image continuous_neg).isClosed)
      rintro _ ⟨k, rfl⟩
      exact ⟨_, subset_closure (mem_range_self k), (h10 k).symm⟩
    · simp [hself]
  -- the inner products of the fields
  have hP (k : ℕ) : ∀ᵐ x ∂μ.restrict Ω, ⟪R (Z k) x, W k x⟫ = P (u k x) := by
    filter_upwards [(planeRotation b).coeFn_compLpL (Z k), hZ k, hW k, hM k] with x h1 h2 h3 h4
    rw [h1, inner_planeRotation, h2, h3, clampFun_apply _ h4]
    simp only [inner_add_right, inner_smul_right, b.inner_eq_ite]
    simp
    ring
  have hP₀ : ∀ᵐ x ∂μ.restrict Ω, ⟪R Z₀ x, W₀ x⟫ =
      (∫ y, g₁ y ∂(ν x)) * ∫ y, g₃ y ∂(ν x) - (∫ y, g₂ y ∂(ν x)) ^ 2 := by
    filter_upwards [(planeRotation b).coeFn_compLpL Z₀, hZ₀, hW₀] with x h1 h2 h3
    rw [h1, inner_planeRotation, h2, h3]
    simp only [inner_add_right, inner_smul_right, b.inner_eq_ite]
    simp
    ring
  have hint : Integrable (fun x ↦ ∫ y, P y ∂(ν x)) (μ.restrict Ω) :=
    Integrable.mono' (integrable_const ‖P‖)
      P.continuous.stronglyMeasurable.integral_kernel.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        simpa using norm_integral_le_of_norm_le_const (μ := ν x)
          (ae_of_all _ P.norm_coe_le_norm))
  have hint₀ : Integrable (fun x ↦ ⟪R Z₀ x, W₀ x⟫) (μ.restrict Ω) := L2.integrable_inner _ _
  -- the limits against test functions
  have hlim (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφΩ : tsupport φ ⊆ Ω) :
      ∫ x in Ω, φ x * ∫ y, P y ∂(ν x) ∂μ = ∫ x in Ω, φ x * ⟪R Z₀ x, W₀ x⟫ ∂μ := by
    have h1 := div_curl_lemma b (hwZ.map R) hwW hdW hcurl hφ.continuous hφc hφΩ
    have h2 := hν φ P (hφ.continuous.integrable_of_hasCompactSupport hφc).restrict
    refine tendsto_nhds_unique h2 (h1.congr fun k ↦ integral_congr_ae ?_)
    filter_upwards [hP k] with x hx
    rw [hx]
  have hae : ∀ᵐ x ∂μ, x ∈ (Ω : Set E) → (∫ y, P y ∂(ν x)) - ⟪R Z₀ x, W₀ x⟫ = 0 := by
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (IntegrableOn.locallyIntegrableOn (hint.sub hint₀)) fun φ hφ hφc hφΩ ↦ ?_
    obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ.continuous
    have h1 : ∫ x, φ x • ((∫ y, P y ∂(ν x)) - ⟪R Z₀ x, W₀ x⟫) ∂μ =
        ∫ x in Ω, φ x • ((∫ y, P y ∂(ν x)) - ⟪R Z₀ x, W₀ x⟫) ∂μ := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφΩ h), zero_smul]
    rw [h1]
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub (hint.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hC))
      (hint₀.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hC)), hlim φ hφ hφc hφΩ,
      sub_self]
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).2 hae, hP₀,
    ae_abs_le_of_generatesYoungMeasure hν hM] with x h1 h2 h3
  have hc {g : ℝ → ℝ} (hg : Continuous g) :
      ∫ y, clampFun M g hg y ∂(ν x) = ∫ y, g y ∂(ν x) := by
    refine integral_congr_ae ?_
    filter_upwards [h3] with y hy using clampFun_apply hg hy
  rw [h2, sub_eq_zero] at h1
  rwa [hc, hc, hc, hc] at h1

/-! ### The compactness theorem -/

variable (μ Ω) in
/-- The hypotheses of the compactness theorem for the scalar conservation law `∂ₜ u + ∂ₓ f(u) = 0`:
`(uₖ)` is bounded in `L^∞(Ω)`, and `∂ₜ uₖ + ∂ₓ f(uₖ)` and `∂ₜ f(uₖ) + ∂ₓ F(uₖ)`, `F' = f'²`, are
relatively compact in `H⁻¹(Ω)`. -/
structure IsEntropyCompact (b : OrthonormalBasis (Fin 2) ℝ E) (f : ℝ → ℝ) (u : ℕ → E → ℝ) :
    Prop where
  /-- The members are measurable. -/
  measurable : ∀ k, Measurable (u k)
  /-- The sequence is bounded in `L^∞(Ω)`. -/
  exists_bound : ∃ M : ℝ, ∀ k, ∀ᵐ x ∂μ.restrict Ω, |u k x| ≤ M
  /-- `div (uₖ, f(uₖ))` is relatively compact. -/
  compact_solution : ∃ Z : ℕ → Lp E 2 (μ.restrict Ω),
    (∀ k, Z k =ᵐ[μ.restrict Ω] fun x ↦ u k x • b 0 + f (u k x) • b 1) ∧
      IsCompact (closure (range fun k ↦ H1Neg.divergence μ Ω (Z k)))
  /-- `div (f(uₖ), F(uₖ))` is relatively compact. -/
  compact_flux : ∃ W : ℕ → Lp E 2 (μ.restrict Ω),
    (∀ k, W k =ᵐ[μ.restrict Ω] fun x ↦ f (u k x) • b 0 + entropyFlux f (u k x) • b 1) ∧
      IsCompact (closure (range fun k ↦ H1Neg.divergence μ Ω (W k)))

variable {b : OrthonormalBasis (Fin 2) ℝ E}

omit [μ.IsAddHaarMeasure] in
/-- The hypotheses are inherited by subsequences. -/
theorem IsEntropyCompact.comp (h : IsEntropyCompact μ Ω b f u) (n : ℕ → ℕ) :
    IsEntropyCompact μ Ω b f fun k ↦ u (n k) where
  measurable k := h.measurable (n k)
  exists_bound := h.exists_bound.imp fun _ hM k ↦ hM (n k)
  compact_solution := by
    obtain ⟨Z, hZ, hc⟩ := h.compact_solution
    refine ⟨fun k ↦ Z (n k), fun k ↦ hZ (n k), hc.of_isClosed_subset isClosed_closure
      (closure_mono ?_)⟩
    rintro _ ⟨k, rfl⟩
    exact mem_range_self (n k)
  compact_flux := by
    obtain ⟨Z, hZ, hc⟩ := h.compact_flux
    refine ⟨fun k ↦ Z (n k), fun k ↦ hZ (n k), hc.of_isClosed_subset isClosed_closure
      (closure_mono ?_)⟩
    rintro _ ⟨k, rfl⟩
    exact mem_range_self (n k)

/-- **A subsequence generates a Young measure that commutes with the two entropy pairs**: it is
carried by a bounded interval, and `⟨u F - f²⟩ = ⟨u⟩⟨F⟩ - ⟨f⟩²` almost everywhere. -/
theorem IsEntropyCompact.exists_subseq_youngMeasure (hΩ : Bornology.IsBounded (Ω : Set E))
    (hf : ContDiff ℝ 1 f) (h : IsEntropyCompact μ Ω b f u) {M : ℝ}
    (hM : ∀ k, ∀ᵐ x ∂μ.restrict Ω, |u k x| ≤ M) :
    ∃ (s : ℕ → ℕ) (ν : Kernel E ℝ), StrictMono s ∧ IsMarkovKernel ν ∧
      GeneratesYoungMeasure (fun k ↦ u (s k)) ν (μ.restrict Ω) ∧
      (∀ᵐ x ∂μ.restrict Ω, ∀ᵐ y ∂ν x, |y| ≤ M) ∧
      ∀ᵐ x ∂μ.restrict Ω, ∫ y, (y * entropyFlux f y - f y ^ 2) ∂(ν x) =
        (∫ y, y ∂(ν x)) * ∫ y, entropyFlux f y ∂(ν x) - (∫ y, f y ∂(ν x)) ^ 2 := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ.measure_lt_top⟩
  have ht : IsTightSequence u (μ.restrict Ω) := by
    refine isTightSequence_of_lintegral_le h.measurable fun s _ _ ↦
      ⟨ENNReal.ofReal M * μ.restrict Ω univ, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _), fun k ↦ ?_⟩
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [hM k] with x hx
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx
  obtain ⟨s, ν, hs, hmk, hν⟩ := exists_subseq_generatesYoungMeasure h.measurable ht
  have h' := h.comp s
  obtain ⟨Z, hZ, hdZ⟩ := h'.compact_solution
  obtain ⟨W, hW, hdW⟩ := h'.compact_flux
  exact ⟨s, ν, hs, hmk, hν, ae_abs_le_of_generatesYoungMeasure hν fun k ↦ hM (s k),
    commutation_of_generatesYoungMeasure hΩ b hf h'.measurable (fun k ↦ hM (s k)) hZ hW hdZ hdW hν⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- For a bounded sequence, `∫_s g(uₖ) → ∫_s ⟨g⟩` for every continuous `g`. -/
theorem tendsto_setIntegral_comp [IsFiniteMeasure (μ.restrict Ω)] {ν : Kernel E ℝ}
    (hν : GeneratesYoungMeasure u ν (μ.restrict Ω)) {M : ℝ}
    (hM : ∀ k, ∀ᵐ x ∂μ.restrict Ω, |u k x| ≤ M) (hMν : ∀ᵐ x ∂μ.restrict Ω, ∀ᵐ y ∂ν x, |y| ≤ M)
    {g : ℝ → ℝ} (hg : Continuous g) {s : Set E} (hs : MeasurableSet s) :
    Tendsto (fun k ↦ ∫ x in s, g (u k x) ∂(μ.restrict Ω)) atTop
      (𝓝 (∫ x in s, ∫ y, g y ∂(ν x) ∂(μ.restrict Ω))) := by
  have h1 := hν (s.indicator fun _ ↦ 1) (clampFun M g hg) ((integrable_const 1).indicator hs)
  have e (h : E → ℝ) : ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x * h x ∂(μ.restrict Ω) =
      ∫ x in s, h x ∂(μ.restrict Ω) := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  simp only [e] at h1
  have e₀ : ∫ x in s, ∫ y, clampFun M g hg y ∂(ν x) ∂(μ.restrict Ω) =
      ∫ x in s, ∫ y, g y ∂(ν x) ∂(μ.restrict Ω) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hMν] with x hx
    refine integral_congr_ae ?_
    filter_upwards [hx] with y hy using clampFun_apply hg hy
  rw [e₀] at h1
  refine h1.congr fun k ↦ integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hM k)] with x hx using clampFun_apply hg hx

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The mean `x ↦ ⟨g⟩` of a continuous function is integrable. -/
theorem integrable_mean [IsFiniteMeasure (μ.restrict Ω)] {ν : Kernel E ℝ}
    [IsMarkovKernel ν] {M : ℝ} (hMν : ∀ᵐ x ∂μ.restrict Ω, ∀ᵐ y ∂ν x, |y| ≤ M)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ ∫ y, g y ∂(ν x)) (μ.restrict Ω) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.mono' (integrable_const C)
    hg.stronglyMeasurable.integral_kernel.aestronglyMeasurable ?_
  filter_upwards [hMν] with x hx
  have h1 := norm_integral_le_of_norm_le_const (μ := ν x) (f := g) (C := C)
    (hx.mono fun y hy ↦ hC y (abs_le.1 hy))
  simpa using h1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The weak limit of the sequence is the mean of the Young measure. -/
theorem ae_eq_mean [IsFiniteMeasure (μ.restrict Ω)] {ν : Kernel E ℝ}
    [IsMarkovKernel ν] (hν : GeneratesYoungMeasure u ν (μ.restrict Ω)) {M : ℝ}
    (hM : ∀ k, ∀ᵐ x ∂μ.restrict Ω, |u k x| ≤ M) (hMν : ∀ᵐ x ∂μ.restrict Ω, ∀ᵐ y ∂ν x, |y| ≤ M)
    {u₀ : E → ℝ} (hw : TendstoSetIntegral u u₀ (μ.restrict Ω)) :
    u₀ =ᵐ[μ.restrict Ω] fun x ↦ ∫ y, y ∂(ν x) := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (integrableOn_univ.1 (hw.integrableOn_limit _ .univ (measure_lt_top _ _)))
    (integrable_mean hMν continuous_id) fun s hs hμs ↦ ?_
  exact tendsto_nhds_unique (hw.tendsto s hs hμs (ContinuousLinearMap.id ℝ ℝ))
    (tendsto_setIntegral_comp hν hM hMν continuous_id hs)

/-- **Weak continuity of the flux** (Tartar): if `uₖ ⇀ u₀` and the hypotheses of the
compactness theorem hold, then `f(uₖ) ⇀ f(u₀)`. In particular the weak limit of approximate
solutions is a solution. No assumption is made on `f ∈ C¹(ℝ)`. -/
theorem IsEntropyCompact.tendstoSetIntegral_flux (hΩ : Bornology.IsBounded (Ω : Set E))
    (hf : ContDiff ℝ 1 f) (h : IsEntropyCompact μ Ω b f u) {u₀ : E → ℝ}
    (hw : TendstoSetIntegral u u₀ (μ.restrict Ω)) :
    TendstoSetIntegral (fun k x ↦ f (u k x)) (fun x ↦ f (u₀ x)) (μ.restrict Ω) := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ.measure_lt_top⟩
  obtain ⟨M, hM⟩ := h.exists_bound
  -- the conclusion for a subsequence of any subsequence
  have key (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) : ∃ (s : ℕ → ℕ) (ν : Kernel E ℝ),
      IsMarkovKernel ν ∧ GeneratesYoungMeasure (fun k ↦ u (n (s k))) ν (μ.restrict Ω) ∧
      (∀ᵐ x ∂μ.restrict Ω, ∀ᵐ y ∂ν x, |y| ≤ M) ∧
      ∀ᵐ x ∂μ.restrict Ω, ∫ y, f y ∂(ν x) = f (u₀ x) := by
    obtain ⟨s, ν, hs, hmk, hν, hMν, hcomm⟩ :=
      (h.comp n).exists_subseq_youngMeasure hΩ hf fun k ↦ hM (n k)
    refine ⟨s, ν, hmk, hν, hMν, ?_⟩
    have h1 := ae_eq_mean hν (fun k ↦ hM (n (s k))) hMν (hw.comp_tendsto (hn.comp hs.tendsto_atTop))
    filter_upwards [h1, hMν, hcomm] with x h2 h3 h4
    rw [(integral_eq_of_commutation hf h3 h4).1, h2]
  obtain ⟨s₀, ν₀, hmk₀, hν₀, hMν₀, hfν₀⟩ := key id tendsto_id
  have hint (k : ℕ) : Integrable (fun x ↦ f (u k x)) (μ.restrict Ω) := by
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hf.continuous.continuousOn
    refine Integrable.mono' (integrable_const C)
      (hf.continuous.measurable.comp (h.measurable k)).aestronglyMeasurable ?_
    filter_upwards [hM k] with x hx using hC _ (abs_le.1 hx)
  refine ⟨fun n s _ _ ↦ (hint n).integrableOn,
    fun s _ _ ↦ ((integrable_mean hMν₀ hf.continuous).congr hfν₀).integrableOn,
    fun s hs hμs ℓ ↦ tendsto_of_subseq_tendsto fun n hn ↦ ?_⟩
  obtain ⟨m, ν, hmk, hν, hMν, hfν⟩ := key n hn
  refine ⟨m, ?_⟩
  have h1 := tendsto_setIntegral_comp hν (fun k ↦ hM (n (m k))) hMν hf.continuous hs
  have e (g : E → ℝ) : ∫ x in s, ℓ (g x) ∂(μ.restrict Ω) =
      ℓ 1 * ∫ x in s, g x ∂(μ.restrict Ω) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have h2 := ℓ.map_smul (g x) 1
    rwa [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h2
  rw [e fun x ↦ f (u₀ x), ← integral_congr_ae (ae_restrict_of_ae hfν)]
  simp only [e fun x ↦ f (u _ x)]
  exact h1.const_mul _

/-- **Strong convergence for a nowhere affine flux** (Tartar): if `f` is not affine on any interval,
`uₖ ⇀ u₀`, and the hypotheses of the compactness theorem hold, then `uₖ → u₀` in measure. -/
theorem IsEntropyCompact.tendstoInMeasure (hΩ : Bornology.IsBounded (Ω : Set E))
    (hf : ContDiff ℝ 1 f) (hna : IsNowhereAffine f) (h : IsEntropyCompact μ Ω b f u) {u₀ : E → ℝ}
    (hw : TendstoSetIntegral u u₀ (μ.restrict Ω)) :
    TendstoInMeasure (μ.restrict Ω) u atTop u₀ := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ.measure_lt_top⟩
  obtain ⟨M, hM⟩ := h.exists_bound
  intro ε hε
  refine tendsto_of_subseq_tendsto fun n hn ↦ ?_
  obtain ⟨s, ν, hs, hmk, hν, hMν, hcomm⟩ :=
    (h.comp n).exists_subseq_youngMeasure hΩ hf fun k ↦ hM (n k)
  have h1 := ae_eq_mean hν (fun k ↦ hM (n (s k))) hMν (hw.comp_tendsto (hn.comp hs.tendsto_atTop))
  have h2 : TendstoInMeasure (μ.restrict Ω) (fun k ↦ u (n (s k))) atTop
      fun x ↦ ∫ y, y ∂(ν x) := by
    refine hν.tendstoInMeasure (fun k ↦ h.measurable _)
      continuous_id.stronglyMeasurable.integral_kernel.measurable ?_
    filter_upwards [hMν, hcomm] with x h3 h4 using eq_dirac_of_commutation hf hna h3 h4
  exact ⟨s, (h2.congr_right h1.symm) ε hε⟩

/-- **Strong convergence in `Lᵖ`**, `1 ≤ p < ∞`, for a nowhere affine flux. -/
theorem IsEntropyCompact.tendsto_eLpNorm (hΩ : Bornology.IsBounded (Ω : Set E))
    (hf : ContDiff ℝ 1 f) (hna : IsNowhereAffine f) (h : IsEntropyCompact μ Ω b f u) {u₀ : E → ℝ}
    (hw : TendstoSetIntegral u u₀ (μ.restrict Ω)) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ u k x - u₀ x) p (μ.restrict Ω)) atTop (𝓝 0) := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ.measure_lt_top⟩
  have h1 := h.tendstoInMeasure hΩ hf hna hw
  obtain ⟨M, hM⟩ := h.exists_bound
  have hmeas (k : ℕ) := (h.measurable k).aestronglyMeasurable (μ := μ.restrict Ω)
  obtain ⟨n, hn, hae⟩ := h1.exists_seq_tendsto_ae
  have hM₀ : ∀ᵐ x ∂μ.restrict Ω, ‖u₀ x‖ ≤ M := by
    filter_upwards [hae, ae_all_iff.2 hM] with x h2 h3
    exact le_of_tendsto h2.norm (Eventually.of_forall fun k ↦ h3 (n k))
  have hu₀ : AEStronglyMeasurable u₀ (μ.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ hmeas (n k)) hae
  refine tendsto_Lp_finite_of_tendstoInMeasure hp1 hpt hmeas (.of_bound hu₀ M hM₀) ?_ h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (unifIntegrable_const (ι := ℕ) hp1 hpt (memLp_const (μ := μ.restrict Ω) M))
    (fun _ ↦ zero_le) fun _ ↦ iSup_mono fun k ↦ iSup₂_mono fun s _ ↦ ?_
  refine eLpNorm_mono_ae (hmeas k).restrict ?_
  filter_upwards [ae_restrict_of_ae (hM k)] with x hx using hx.trans (le_abs_self M)

/-- **Compactness for scalar conservation laws**: for a nowhere affine flux, a sequence with the
properties in `PDEResLib.ScalarLaw.IsEntropyCompact` has a subsequence which converges in measure
on `Ω`. -/
theorem IsEntropyCompact.exists_subseq_tendsto (hΩ : Bornology.IsBounded (Ω : Set E))
    (hf : ContDiff ℝ 1 f) (hna : IsNowhereAffine f) (h : IsEntropyCompact μ Ω b f u) :
    ∃ (s : ℕ → ℕ) (u₀ : E → ℝ), StrictMono s ∧ Measurable u₀ ∧
      TendstoInMeasure (μ.restrict Ω) (fun k ↦ u (s k)) atTop u₀ := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ.measure_lt_top⟩
  obtain ⟨M, hM⟩ := h.exists_bound
  obtain ⟨s, ν, hs, hmk, hν, hMν, hcomm⟩ := h.exists_subseq_youngMeasure hΩ hf hM
  have hm : Measurable fun x ↦ ∫ y, y ∂(ν x) :=
    continuous_id.stronglyMeasurable.integral_kernel.measurable
  refine ⟨s, _, hs, hm, hν.tendstoInMeasure (fun k ↦ h.measurable _) hm ?_⟩
  filter_upwards [hMν, hcomm] with x h3 h4 using eq_dirac_of_commutation hf hna h3 h4

end ScalarLaw

end PDEResLib
