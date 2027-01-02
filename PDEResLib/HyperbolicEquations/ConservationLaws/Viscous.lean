import PDEResLib.HyperbolicEquations.ConservationLaws.Scalar
import PDEResLib.Toolkit.PDE.WeakLimits.DivCurl.Murat

/-!
# Vanishing viscosity for scalar conservation laws

Let `uₖ` be classical solutions of `∂ₜ uₖ + ∂ₓ f(uₖ) = εₖ ∂ₓₓ uₖ` in a bounded open subset `Ω` of
the `(t, x)`-plane, with `εₖ → 0`, `|uₖ| ≤ M` and the energy bound `εₖ ∫_Ω |∂ₓ uₖ|² ≤ C`. Then
`(uₖ)` satisfies the hypotheses of the compactness theorem of Tartar
(`PDEResLib.ScalarLaw.IsEntropyCompact`). Hence weak limits of `(uₖ)` solve the conservation law,
and `(uₖ)` has a subsequence which converges strongly if `f` is nowhere affine.

## Main results

* `PDEResLib.ScalarLaw.isEntropyCompact_of_viscous`: **viscous approximations are entropy
  compact**.
* `PDEResLib.ScalarLaw.exists_subseq_tendsto_of_viscous`: a subsequence converges in measure.

## Implementation notes

In `∂ₜ f(uₖ) + ∂ₓ F(uₖ) = ∂ₓ (εₖ f'(uₖ) ∂ₓ uₖ) - εₖ f''(uₖ) (∂ₓ uₖ)²` the first term tends to zero
in `H⁻¹(Ω)` and the second is bounded in `L¹(Ω)`, so that Murat's lemma applies.
-/

open MeasureTheory TopologicalSpace Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace Distributions ContDiff

noncomputable section

namespace PDEResLib

namespace ScalarLaw

/-- The closure of the range of a convergent sequence is compact. -/
private theorem isCompact_closure_range_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    {x : ℕ → X} {a : X} (h : Tendsto x atTop (𝓝 a)) : IsCompact (closure (range x)) :=
  h.isCompact_insert_range.of_isClosed_subset isClosed_closure
    (closure_minimal (subset_insert _ _) h.isCompact_insert_range.isClosed)

/-- `‖g‖²_{L²} = ∫ g²`. -/
private theorem norm_sq_toLp {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → ℝ}
    (h : MemLp g 2 ν) : ‖h.toLp g‖ ^ 2 = ∫ x, g x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Integration by parts for `g ∈ C¹(Ω)` against a test function. -/
private theorem ibp [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} (hg : ContDiffOn ℝ 1 g Ω) (φ : 𝓓(Ω, ℝ)) (w : E) :
    ∫ x in Ω, fderiv ℝ φ x w * g x ∂μ = -∫ x in Ω, φ x * fderiv ℝ g x w ∂μ :=
  integral_fderiv_testFunction_smul_eq_neg hg φ w

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `φ g` is integrable on `Ω` for a test function `φ` and `g` continuous on `Ω`. -/
private theorem integrable_test [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} (hg : ContinuousOn g Ω) (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ φ x * g x) (μ.restrict Ω) :=
  (TestFunction.integrable_smul φ (hg.locallyIntegrableOn Ω.isOpen.measurableSet)).restrict

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `∂_w φ g` is integrable on `Ω` for a test function `φ` and `g` continuous on `Ω`. -/
private theorem integrable_fderiv_test [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} (hg : ContinuousOn g Ω) (φ : 𝓓(Ω, ℝ)) (w : E) :
    Integrable (fun x ↦ fderiv ℝ φ x w * g x) (μ.restrict Ω) :=
  (integrable_fderiv_testFunction_smul φ w
    (hg.locallyIntegrableOn Ω.isOpen.measurableSet)).restrict

variable {b : OrthonormalBasis (Fin 2) ℝ E} {f : ℝ → ℝ} {u : E → ℝ} {ε : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- The chain rule for `g ∘ u` in `Ω`. -/
private theorem fderiv_comp_apply [NormedSpace ℝ E]
    {g : ℝ → ℝ} {g' : ℝ} (hu : ContDiffOn ℝ 2 u Ω) {x : E}
    (hx : x ∈ Ω) (hg : HasDerivAt g g' (u x)) (w : E) :
    fderiv ℝ (fun y ↦ g (u y)) x w = g' * fderiv ℝ u x w := by
  have h1 : HasFDerivAt u (fderiv ℝ u x) x :=
    ((hu.differentiableOn two_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)).hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ g (u y)) (g' • fderiv ℝ u x) x := hg.comp_hasFDerivAt x h1
  rw [h2.fderiv]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- The derivative `∂_w u` of `u ∈ C²(Ω)` is `C¹(Ω)`. -/
private theorem contDiffOn_fderiv_apply [NormedSpace ℝ E] (hu : ContDiffOn ℝ 2 u Ω) (w : E) :
    ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ u x w) Ω :=
  (hu.fderiv_of_isOpen Ω.isOpen (by norm_num)).clm_apply contDiffOn_const

/-- **The equation in `H⁻¹(Ω)`**: `div (u, f(u)) = ∂ₓ (ε ∂ₓ u)` for a solution of
`∂ₜ u + ∂ₓ f(u) = ε ∂ₓₓ u`. -/
private theorem divergence_solution_eq (hf : ContDiff ℝ 2 f) (hu : ContDiffOn ℝ 2 u Ω)
    (heq : ∀ x ∈ Ω, fderiv ℝ u x (b 0) + deriv f (u x) * fderiv ℝ u x (b 1) =
      ε * fderiv ℝ (fun y ↦ fderiv ℝ u y (b 1)) x (b 1))
    {Z : Lp E 2 (μ.restrict Ω)}
    (hZ : Z =ᵐ[μ.restrict Ω] fun x ↦ u x • b 0 + f (u x) • b 1)
    {G : Lp ℝ 2 (μ.restrict Ω)} (hG : G =ᵐ[μ.restrict Ω] fun x ↦ ε * fderiv ℝ u x (b 1)) :
    H1Neg.divergence μ Ω Z = H1Neg.lineDeriv μ Ω ℝ (b 1) G := by
  refine H1Neg.ext_ofTest fun φ ↦ ?_
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le one_le_two
  have hfu : ContDiffOn ℝ 1 (fun x ↦ f (u x)) Ω := (hf.of_le one_le_two).comp_contDiffOn hu1
  have hv := contDiffOn_fderiv_apply hu (b 1)
  have hc (g : E → ℝ) (hg : ContDiffOn ℝ 1 g Ω) (w : E) : ContinuousOn (fun x ↦ fderiv ℝ g x w) Ω :=
    (hg.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
  have h1 : ∫ x in Ω, fderiv ℝ φ x (Z x) ∂μ =
      ∫ x in Ω, (fderiv ℝ φ x (b 0) * u x + fderiv ℝ φ x (b 1) * f (u x)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hZ] with x hx
    rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h2 : ∫ x in Ω, fderiv ℝ φ x (b 1) * G x ∂μ =
      ε * ∫ x in Ω, fderiv ℝ φ x (b 1) * fderiv ℝ u x (b 1) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hG] with x hx
    rw [hx]
    ring
  rw [H1Neg.divergence_ofTest, H1Neg.lineDeriv_ofTest, h1, h2,
    integral_add (integrable_fderiv_test hu1.continuousOn φ _)
      (integrable_fderiv_test hfu.continuousOn φ _), ibp hu1, ibp hfu, ibp hv, ← neg_add, neg_neg,
    ← integral_add (integrable_test (hc _ hu1 _) φ) (integrable_test (hc _ hfu _) φ), mul_neg,
    neg_neg, ← integral_const_mul]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
  have h3 := fderiv_comp_apply hu hx (hf.differentiable two_ne_zero (u x)).hasDerivAt (b 1)
  rw [h3, ← mul_add, heq x hx]
  ring

/-- **The entropy equation**: `div (f(u), F(u)) - ∂ₓ (ε f'(u) ∂ₓ u) = -ε f''(u) (∂ₓ u)²`. -/
private theorem divergence_flux_sub_apply (hf : ContDiff ℝ 2 f) (hu : ContDiffOn ℝ 2 u Ω)
    (heq : ∀ x ∈ Ω, fderiv ℝ u x (b 0) + deriv f (u x) * fderiv ℝ u x (b 1) =
      ε * fderiv ℝ (fun y ↦ fderiv ℝ u y (b 1)) x (b 1))
    {W : Lp E 2 (μ.restrict Ω)}
    (hW : W =ᵐ[μ.restrict Ω] fun x ↦ f (u x) • b 0 + entropyFlux f (u x) • b 1)
    {G : Lp ℝ 2 (μ.restrict Ω)}
    (hG : G =ᵐ[μ.restrict Ω] fun x ↦ ε * (deriv f (u x) * fderiv ℝ u x (b 1))) (φ : 𝓓(Ω, ℝ)) :
    (H1Neg.divergence μ Ω W - H1Neg.lineDeriv μ Ω ℝ (b 1) G) (H1Zero.ofTest μ φ) =
      -∫ x in Ω, φ x * (ε * (deriv (deriv f) (u x) * fderiv ℝ u x (b 1) ^ 2)) ∂μ := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hf' : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2
  have hF : ContDiff ℝ 1 (entropyFlux f) := by
    refine contDiff_one_iff_deriv.2 ⟨fun y ↦ (hasDerivAt_entropyFlux hf1 y).differentiableAt, ?_⟩
    have h : deriv (entropyFlux f) = fun y ↦ deriv f y ^ 2 :=
      funext fun y ↦ (hasDerivAt_entropyFlux hf1 y).deriv
    rw [h]
    exact (hf1.continuous_deriv le_rfl).pow 2
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le one_le_two
  have hfu : ContDiffOn ℝ 1 (fun x ↦ f (u x)) Ω := hf1.comp_contDiffOn hu1
  have hFu : ContDiffOn ℝ 1 (fun x ↦ entropyFlux f (u x)) Ω := hF.comp_contDiffOn hu1
  have hv := contDiffOn_fderiv_apply hu (b 1)
  have hf'u : ContDiffOn ℝ 1 (fun x ↦ deriv f (u x)) Ω := hf'.comp_contDiffOn hu1
  have hg : ContDiffOn ℝ 1 (fun x ↦ deriv f (u x) * fderiv ℝ u x (b 1)) Ω := hf'u.mul hv
  have hc (g : E → ℝ) (hg : ContDiffOn ℝ 1 g Ω) (w : E) : ContinuousOn (fun x ↦ fderiv ℝ g x w) Ω :=
    (hg.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
  have h1 : ∫ x in Ω, fderiv ℝ φ x (W x) ∂μ =
      ∫ x in Ω, (fderiv ℝ φ x (b 0) * f (u x) + fderiv ℝ φ x (b 1) * entropyFlux f (u x)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hW] with x hx
    rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h2 : ∫ x in Ω, fderiv ℝ φ x (b 1) * G x ∂μ =
      ε * ∫ x in Ω, fderiv ℝ φ x (b 1) * (deriv f (u x) * fderiv ℝ u x (b 1)) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hG] with x hx
    rw [hx]
    ring
  rw [sub_apply, H1Neg.divergence_ofTest, H1Neg.lineDeriv_ofTest, h1, h2,
    integral_add (integrable_fderiv_test hfu.continuousOn φ _)
      (integrable_fderiv_test hFu.continuousOn φ _), ibp hfu, ibp hFu, ibp hg, ← neg_add, neg_neg,
    ← integral_add (integrable_test (hc _ hfu _) φ) (integrable_test (hc _ hFu _) φ), mul_neg,
    neg_neg, ← integral_const_mul, ← integral_neg]
  have hi₁ : Integrable (fun x ↦ φ x * fderiv ℝ (fun x ↦ f (u x)) x (b 0) +
      φ x * fderiv ℝ (fun x ↦ entropyFlux f (u x)) x (b 1)) (μ.restrict Ω) :=
    (integrable_test (hc _ hfu _) φ).add (integrable_test (hc _ hFu _) φ)
  have hi₂ : Integrable (fun x ↦ ε * (φ x *
      fderiv ℝ (fun x ↦ deriv f (u x) * fderiv ℝ u x (b 1)) x (b 1))) (μ.restrict Ω) :=
    (integrable_test (hc _ hg _) φ).const_mul ε
  rw [← integral_sub hi₁ hi₂]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
  have h3 := fderiv_comp_apply hu hx (hf1.differentiable one_ne_zero (u x)).hasDerivAt (b 0)
  have h4 := fderiv_comp_apply hu hx (hasDerivAt_entropyFlux hf1 (u x)) (b 1)
  have h5 := fderiv_comp_apply hu hx (hf'.differentiable one_ne_zero (u x)).hasDerivAt (b 1)
  have hdiff {g : E → ℝ} (hg : ContDiffOn ℝ 1 g Ω) : DifferentiableAt ℝ g x :=
    (hg.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
  have h6 : fderiv ℝ (fun y ↦ deriv f (u y) * fderiv ℝ u y (b 1)) x (b 1) =
      deriv f (u x) * fderiv ℝ (fun y ↦ fderiv ℝ u y (b 1)) x (b 1) +
        deriv (deriv f) (u x) * fderiv ℝ u x (b 1) ^ 2 := by
    rw [fderiv_fun_mul (hdiff hf'u) (hdiff hv), add_apply, smul_apply, smul_apply, h5,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [h3, h4, h6]
  linear_combination φ x * deriv f (u x) * heq x hx

/-- A continuous function is bounded on `[-M, M]`. -/
private theorem exists_bound_abs_le (M : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ K : ℝ≥0, ∀ y, |y| ≤ M → ‖g y‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨K.toNNReal, fun y hy ↦ (hK y (abs_le.1 hy)).trans (Real.le_coe_toNNReal K)⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The field `(g(u), h(u))` is in `L²(Ω)` for bounded `u`. -/
private theorem memLp_field [IsFiniteMeasure (μ.restrict Ω)] (b : OrthonormalBasis (Fin 2) ℝ E)
    (hum : Measurable u) {M : ℝ} (hM : ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ M) {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) :
    MemLp (fun x ↦ g (u x) • b 0 + h (u x) • b 1) 2 (μ.restrict Ω) := by
  have hcomp {g : ℝ → ℝ} (hg : Continuous g) (e : E) :
      MemLp (fun x ↦ g (u x) • e) 2 (μ.restrict Ω) := by
    obtain ⟨K, hK⟩ := exists_bound_abs_le M hg
    have h1 : MemLp (fun x ↦ g (u x)) 2 (μ.restrict Ω) :=
      .of_bound (hg.measurable.comp hum).aestronglyMeasurable K (hM.mono fun x hx ↦ hK _ hx)
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight e).comp_memLp' h1
  exact (hcomp hg (b 0)).add (hcomp hh (b 1))

/-- If `vₖ ∈ L²` with `εₖ ∫ vₖ² ≤ C`, `εₖ → 0`, and `|aₖ| ≤ K`, then `εₖ aₖ vₖ → 0` in `L²`. -/
private theorem tendsto_viscous_flux {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {v a : ℕ → α → ℝ} {ε : ℕ → ℝ} (hε0 : ∀ k, 0 ≤ ε k) (hε : Tendsto ε atTop (𝓝 0))
    (hv : ∀ k, MemLp (v k) 2 ν) {C : ℝ} (hC : ∀ k, ε k * ∫ x, v k x ^ 2 ∂ν ≤ C) {K : ℝ≥0}
    (ha : ∀ k, ∀ᵐ x ∂ν, ‖a k x‖ ≤ K) {G : ℕ → Lp ℝ 2 ν}
    (hG : ∀ k, G k =ᵐ[ν] fun x ↦ ε k * (a k x * v k x)) : Tendsto G atTop (𝓝 0) := by
  have h1 (k : ℕ) : ‖G k‖ ≤ K * (ε k * ‖(hv k).toLp _‖) := by
    rw [← mul_assoc]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hG k, (hv k).coeFn_toLp, ha k] with x h2 h3 h4
    rw [h2, h3, norm_mul, norm_mul, Real.norm_of_nonneg (hε0 k), mul_left_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (hε0 k)) (norm_nonneg _)
  have h2 : Tendsto (fun k ↦ (ε k * ‖(hv k).toLp _‖) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (g := fun k ↦ ε k * C) (fun k ↦ ?_)
      (by simpa using hε.mul_const C)
    rw [mul_pow, norm_sq_toLp, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC k) (hε0 k)
  have h3 : Tendsto (fun k ↦ ε k * ‖(hv k).toLp _‖) atTop (𝓝 0) := by
    have h4 := h2.sqrt
    rw [Real.sqrt_zero] at h4
    exact h4.congr fun k ↦ Real.sqrt_sq (mul_nonneg (hε0 k) (norm_nonneg _))
  exact squeeze_zero_norm h1 (by simpa using h3.const_mul (K : ℝ))

/-- The entropy production is bounded in measures: `|∫ φ ε f''(u) v²| ≤ K C sup |φ|`. -/
private theorem norm_integral_production_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {φ a v : α → ℝ} {ε B C : ℝ} {K : ℝ≥0} (hε : 0 ≤ ε) (hv : MemLp v 2 ν)
    (hC : ε * ∫ x, v x ^ 2 ∂ν ≤ C) (ha : ∀ᵐ x ∂ν, ‖a x‖ ≤ K) (hB0 : 0 ≤ B)
    (hB : ∀ x, ‖φ x‖ ≤ B) : ‖∫ x, φ x * (ε * (a x * v x ^ 2)) ∂ν‖ ≤ K * C * B := by
  have h1 : ‖∫ x, φ x * (ε * (a x * v x ^ 2)) ∂ν‖ ≤ ∫ x, B * K * ε * v x ^ 2 ∂ν := by
    refine norm_integral_le_of_norm_le (hv.integrable_sq.const_mul _) ?_
    filter_upwards [ha] with x hx
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hε, Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖φ x‖ * (ε * (‖a x‖ * v x ^ 2)) ≤ B * (ε * (K * v x ^ 2)) := by
          have h2 := hB x
          gcongr
      _ = B * K * ε * v x ^ 2 := by ring
  rw [integral_const_mul] at h1
  have h2 : B * K * (ε * ∫ x, v x ^ 2 ∂ν) ≤ B * K * C :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  linarith

/-- `div (uₖ, f(uₖ))` is relatively compact for viscous approximations. -/
private theorem isCompact_solution_of_viscous (hf : ContDiff ℝ 2 f)
    {u : ℕ → E → ℝ} {ε : ℕ → ℝ} (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω) (hε0 : ∀ k, 0 ≤ ε k)
    (hε : Tendsto ε atTop (𝓝 0))
    (heq : ∀ k, ∀ x ∈ Ω, fderiv ℝ (u k) x (b 0) + deriv f (u k x) * fderiv ℝ (u k) x (b 1) =
      ε k * fderiv ℝ (fun y ↦ fderiv ℝ (u k) y (b 1)) x (b 1))
    (hD : ∀ k, MemLp (fun x ↦ fderiv ℝ (u k) x (b 1)) 2 (μ.restrict Ω)) {C : ℝ}
    (hC : ∀ k, ε k * ∫ x in Ω, fderiv ℝ (u k) x (b 1) ^ 2 ∂μ ≤ C)
    {Z : ℕ → Lp E 2 (μ.restrict Ω)}
    (hZ : ∀ k, Z k =ᵐ[μ.restrict Ω] fun x ↦ u k x • b 0 + f (u k x) • b 1) :
    IsCompact (closure (range fun k ↦ H1Neg.divergence μ Ω (Z k))) := by
  have hG (k : ℕ) := ((hD k).const_mul (ε k)).coeFn_toLp
  have h1 (k : ℕ) := divergence_solution_eq hf (hu k) (heq k) (hZ k) (hG k)
  have h2 : Tendsto (fun k ↦ ((hD k).const_mul (ε k)).toLp _) atTop (𝓝 0) := by
    refine tendsto_viscous_flux (v := fun k x ↦ fderiv ℝ (u k) x (b 1)) hε0 hε hD hC (K := 1)
      (a := fun _ _ ↦ 1) (fun k ↦ ae_of_all _ fun x ↦ by simp) fun k ↦ ?_
    filter_upwards [hG k] with x hx
    rw [hx, one_mul]
  simp only [h1]
  exact isCompact_closure_range_of_tendsto
    (((H1Neg.lineDeriv μ Ω ℝ (b 1)).continuous.tendsto 0).comp h2)

/-- `div (f(uₖ), F(uₖ))` is relatively compact for viscous approximations, by Murat's lemma. -/
private theorem isCompact_flux_of_viscous (hΩ : Bornology.IsBounded (Ω : Set E))
    (hf : ContDiff ℝ 2 f) {u : ℕ → E → ℝ} {ε : ℕ → ℝ}
    (hum : ∀ k, Measurable (u k)) (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω)
    {M : ℝ} (hM : ∀ k, ∀ᵐ x ∂μ.restrict Ω, |u k x| ≤ M) (hε0 : ∀ k, 0 ≤ ε k)
    (hε : Tendsto ε atTop (𝓝 0))
    (heq : ∀ k, ∀ x ∈ Ω, fderiv ℝ (u k) x (b 0) + deriv f (u k x) * fderiv ℝ (u k) x (b 1) =
      ε k * fderiv ℝ (fun y ↦ fderiv ℝ (u k) y (b 1)) x (b 1))
    (hD : ∀ k, MemLp (fun x ↦ fderiv ℝ (u k) x (b 1)) 2 (μ.restrict Ω)) {C : ℝ}
    (hC : ∀ k, ε k * ∫ x in Ω, fderiv ℝ (u k) x (b 1) ^ 2 ∂μ ≤ C)
    {W : ℕ → Lp E 2 (μ.restrict Ω)}
    (hW : ∀ k, W k =ᵐ[μ.restrict Ω] fun x ↦ f (u k x) • b 0 + entropyFlux f (u k x) • b 1) :
    IsCompact (closure (range fun k ↦ H1Neg.divergence μ Ω (W k))) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hf' : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2
  obtain ⟨K₁, hK₁⟩ := exists_bound_abs_le M hf'.continuous
  obtain ⟨K₂, hK₂⟩ := exists_bound_abs_le M (hf'.continuous_deriv le_rfl)
  obtain ⟨K₃, hK₃⟩ := exists_bound_abs_le M hf.continuous
  obtain ⟨K₄, hK₄⟩ := exists_bound_abs_le M (continuous_entropyFlux hf1)
  have hC0 : 0 ≤ C := (mul_nonneg (hε0 0) (integral_nonneg fun x ↦ sq_nonneg _)).trans (hC 0)
  have hv (k : ℕ) : MemLp (fun x ↦ deriv f (u k x) * fderiv ℝ (u k) x (b 1)) 2
      (μ.restrict Ω) := by
    refine (hD k).of_le_mul (c := K₁)
      ((hf'.continuous.measurable.comp (hum k)).aestronglyMeasurable.mul
        (hD k).aestronglyMeasurable) ?_
    filter_upwards [hM k] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK₁ _ hx) (norm_nonneg _)
  have hG (k : ℕ) := ((hv k).const_mul (ε k)).coeFn_toLp
  have h2 : Tendsto (fun k ↦ ((hv k).const_mul (ε k)).toLp _) atTop (𝓝 0) :=
    tendsto_viscous_flux (v := fun k x ↦ fderiv ℝ (u k) x (b 1))
      (a := fun k x ↦ deriv f (u k x)) hε0 hε hD hC
      (fun k ↦ (hM k).mono fun x hx ↦ hK₁ _ hx) hG
  have h3 := isCompact_closure_range_of_tendsto
    (((H1Neg.lineDeriv μ Ω ℝ (b 1)).continuous.tendsto 0).comp h2)
  have h4 (k : ℕ) (φ : 𝓓(Ω, ℝ)) := divergence_flux_sub_apply hf (hu k) (heq k) (hW k) (hG k) φ
  have h5 (k : ℕ) : eLpNorm (W k) ⊤ (μ.restrict Ω) ≤ (K₃ + K₄ : ℝ≥0) := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine eLpNormEssSup_le_of_ae_nnNorm_bound ?_
    filter_upwards [hW k, hM k] with x h1 h2
    rw [h1, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, b.norm_eq_one, mul_one]
      exact hK₃ _ h2
    · rw [norm_smul, b.norm_eq_one, mul_one]
      exact hK₄ _ h2
  refine H1Neg.isCompact_closure_range_divergence hΩ (p := ⊤) ENNReal.ofNat_lt_top
    (M := K₂ * C.toNNReal) h5 h3 fun k φ B hB ↦ ?_
  rw [Function.comp_apply, h4 k φ, norm_neg, NNReal.coe_mul, Real.coe_toNNReal C hC0]
  exact norm_integral_production_le (hε0 k) (hD k) (hC k)
    ((hM k).mono fun x hx ↦ hK₂ _ hx) ((norm_nonneg _).trans (hB 0)) hB

/-- **Viscous approximations are entropy compact.** Let `uₖ ∈ C²(Ω)`, `Ω` bounded, solve
`∂ₜ uₖ + f'(uₖ) ∂ₓ uₖ = εₖ ∂ₓₓ uₖ` in `Ω`, with `εₖ → 0`, `|uₖ| ≤ M` and
`εₖ ∫_Ω |∂ₓ uₖ|² ≤ C`. Then `(uₖ)` satisfies the hypotheses of Tartar's compactness theorem. -/
theorem isEntropyCompact_of_viscous (hΩ : Bornology.IsBounded (Ω : Set E)) (hf : ContDiff ℝ 2 f)
    {u : ℕ → E → ℝ} {ε : ℕ → ℝ} (hum : ∀ k, Measurable (u k)) (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω)
    {M : ℝ} (hM : ∀ k, ∀ x ∈ Ω, |u k x| ≤ M) (hε0 : ∀ k, 0 ≤ ε k) (hε : Tendsto ε atTop (𝓝 0))
    (heq : ∀ k, ∀ x ∈ Ω, fderiv ℝ (u k) x (b 0) + deriv f (u k x) * fderiv ℝ (u k) x (b 1) =
      ε k * fderiv ℝ (fun y ↦ fderiv ℝ (u k) y (b 1)) x (b 1))
    (hD : ∀ k, MemLp (fun x ↦ fderiv ℝ (u k) x (b 1)) 2 (μ.restrict Ω)) {C : ℝ}
    (hC : ∀ k, ε k * ∫ x in Ω, fderiv ℝ (u k) x (b 1) ^ 2 ∂μ ≤ C) :
    IsEntropyCompact μ Ω b f u := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ.measure_lt_top⟩
  have hMae (k : ℕ) : ∀ᵐ x ∂μ.restrict Ω, |u k x| ≤ M :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono (hM k)
  have hfZ (k : ℕ) := memLp_field (μ := μ) (Ω := Ω) b (hum k) (hMae k) continuous_id hf.continuous
  have hfW (k : ℕ) := memLp_field (μ := μ) (Ω := Ω) b (hum k) (hMae k) hf.continuous
    (continuous_entropyFlux (hf.of_le one_le_two))
  exact ⟨hum, ⟨M, hMae⟩,
    ⟨fun k ↦ (hfZ k).toLp _, fun k ↦ (hfZ k).coeFn_toLp,
      isCompact_solution_of_viscous hf hu hε0 hε heq hD hC fun k ↦ (hfZ k).coeFn_toLp⟩,
    ⟨fun k ↦ (hfW k).toLp _, fun k ↦ (hfW k).coeFn_toLp,
      isCompact_flux_of_viscous hΩ hf hum hu hMae hε0 hε heq hD hC fun k ↦ (hfW k).coeFn_toLp⟩⟩

/-- **Vanishing viscosity**: under the hypotheses of
`PDEResLib.ScalarLaw.isEntropyCompact_of_viscous`, a subsequence converges in measure on `Ω` if
`f` is nowhere affine. -/
theorem exists_subseq_tendsto_of_viscous (hΩ : Bornology.IsBounded (Ω : Set E))
    (hf : ContDiff ℝ 2 f) (hna : IsNowhereAffine f)
    {u : ℕ → E → ℝ} {ε : ℕ → ℝ} (hum : ∀ k, Measurable (u k)) (hu : ∀ k, ContDiffOn ℝ 2 (u k) Ω)
    {M : ℝ} (hM : ∀ k, ∀ x ∈ Ω, |u k x| ≤ M) (hε0 : ∀ k, 0 ≤ ε k) (hε : Tendsto ε atTop (𝓝 0))
    (heq : ∀ k, ∀ x ∈ Ω, fderiv ℝ (u k) x (b 0) + deriv f (u k x) * fderiv ℝ (u k) x (b 1) =
      ε k * fderiv ℝ (fun y ↦ fderiv ℝ (u k) y (b 1)) x (b 1))
    (hD : ∀ k, MemLp (fun x ↦ fderiv ℝ (u k) x (b 1)) 2 (μ.restrict Ω)) {C : ℝ}
    (hC : ∀ k, ε k * ∫ x in Ω, fderiv ℝ (u k) x (b 1) ^ 2 ∂μ ≤ C) :
    ∃ (s : ℕ → ℕ) (u₀ : E → ℝ), StrictMono s ∧ Measurable u₀ ∧
      TendstoInMeasure (μ.restrict Ω) (fun k ↦ u (s k)) atTop u₀ :=
  (isEntropyCompact_of_viscous hΩ hf hum hu hM hε0 hε heq hD hC).exists_subseq_tendsto hΩ
    (hf.of_le one_le_two) hna

end ScalarLaw

end PDEResLib
