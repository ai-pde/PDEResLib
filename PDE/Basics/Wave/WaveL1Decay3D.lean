import PDE.Background.CalculusMeasureTheory.SphereBallIdentity3D

/-!
# `L¹` decay for the 3D wave equation via Kirchhoff's formula

For a classical solution `u` of `u_tt = Δu` on `ℝ³` with data `φ = u(·,0)`, `ψ = u_t(·,0)`,
Kirchhoff's formula (`Wave.IsSolutionWaveIVP3D.eq_kirchhoff`)

  `u(x,t) = (1/(4πt²)) ∫_{∂B(x,t)} (φ(y) + ⟪∇φ(y), y − x⟫ + t ψ(y)) dσ(y)`

together with the surface-to-volume estimate
`|∫_{∂B(x,t)} h dσ| ≤ (3/t) ∫_{B(x,t)} |h| + ∫_{B(x,t)} ‖∇h‖`
(`SphereIntegral.abs_integral_sphere_le`, the divergence theorem for `h(y)(y − x)`) yields, for
`t ≥ 1`, the decay estimate

  `|u(x,t)| ≤ (5/(4πt)) · ( ‖φ‖₁ + Σᵢ ‖∂ᵢφ‖₁ + Σᵢⱼ ‖∂ᵢ∂ⱼφ‖₁ + ‖ψ‖₁ + Σᵢ ‖∂ᵢψ‖₁ )`

(`Wave.IsSolutionWaveIVP3D.abs_le_L1`), where `∂ᵢ` is the coordinate partial derivative
`Wave.coordDeriv i`. The constant is universal (independent of the data).

## Main declarations

* `Wave.coordDeriv i f y = fderiv ℝ f y eᵢ` — coordinate partial derivatives on `ℝ³`.
* `Wave.norm_gradient_le_sum` — `‖∇f(y)‖ ≤ Σᵢ |∂ᵢ f(y)|`.
* `Wave.abs_integral_sphere_le_L1` — `|∫_{∂B(x,t)} h| ≤ (3/t)‖h‖₁ + Σᵢ ‖∂ᵢh‖₁`.
* `Wave.abs_integral_sphere_inner_gradient_le` — the analogous bound for the gradient term of
  Kirchhoff's formula.
* `Wave.IsSolutionWaveIVP3D.abs_le_L1` — the decay estimate.
-/

open Real MeasureTheory InnerProductSpace Metric Set
open scoped RealInnerProductSpace

namespace Wave

/-- Three-dimensional Euclidean space `ℝ³`. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The coordinate partial derivative `∂ᵢ f (y) = (Df)(y) eᵢ` of `f : ℝ³ → ℝ`. -/
noncomputable def coordDeriv (i : Fin 3) (f : E3 → ℝ) (y : E3) : ℝ :=
  fderiv ℝ f y (EuclideanSpace.single i 1)

/-- `⟪∇f(y), v⟫ = (Df)(y) v`. -/
theorem inner_gradient_eq_fderiv (f : E3 → ℝ) (y v : E3) : ⟪gradient f y, v⟫ = fderiv ℝ f y v :=
  InnerProductSpace.toDual_symm_apply

/-- The `i`-th component of the gradient is the `i`-th coordinate partial derivative. -/
theorem gradient_apply_eq_coordDeriv (f : E3 → ℝ) (y : E3) (i : Fin 3) :
    gradient f y i = coordDeriv i f y := by
  have := EuclideanSpace.inner_single_right i (1 : ℝ) (gradient f y)
  rw [inner_gradient_eq_fderiv] at this
  simpa [coordDeriv] using this.symm

/-- `‖v‖ ≤ Σᵢ |vᵢ|` on `ℝ³`. -/
theorem norm_le_sum_abs (v : E3) : ‖v‖ ≤ ∑ i, |v i| := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [norm_smul]

/-- `‖∇f(y)‖ ≤ Σᵢ |∂ᵢ f(y)|`. -/
theorem norm_gradient_le_sum (f : E3 → ℝ) (y : E3) :
    ‖gradient f y‖ ≤ ∑ i, |coordDeriv i f y| := by
  refine (norm_le_sum_abs _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gradient_apply_eq_coordDeriv]

/-- `⟪∇f(y), y − x⟫ = Σᵢ ∂ᵢf(y) (yᵢ − xᵢ)`. -/
theorem inner_gradient_sub_eq_sum (f : E3 → ℝ) (x y : E3) :
    ⟪gradient f y, y - x⟫ = ∑ i, coordDeriv i f y * (y i - x i) := by
  rw [inner_gradient_eq_fderiv]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (y - x)]
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul,
    smul_eq_mul, PiLp.sub_apply, coordDeriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Coordinate partial derivatives lose one order of regularity. -/
theorem contDiff_coordDeriv {n : ℕ} {f : E3 → ℝ} (hf : ContDiff ℝ (n + 1) f) (i : Fin 3) :
    ContDiff ℝ n (coordDeriv i f) :=
  (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

/-- Coordinate partial derivatives of a `C¹` function are continuous. -/
theorem continuous_coordDeriv {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (coordDeriv i f) :=
  (contDiff_coordDeriv (n := 0) hf i).continuous

/-- Continuous functions are integrable on spheres for the surface measure. -/
theorem integrableOn_sphere_of_continuous' {g : E3 → ℝ} (hg : Continuous g) (x : E3) {t : ℝ}
    (ht : 0 < t) : IntegrableOn g (sphere x t) surfaceArea := by
  haveI : IsFiniteMeasure (surfaceArea.restrict (sphere x t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact surfaceArea_sphere_lt_top x ht⟩
  obtain ⟨C, hC⟩ := (isCompact_sphere x t).exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable.restrict C
    (by filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with y hy using hC y hy)

/-- A set integral of `f` is bounded by the full integral of a nonnegative integrable majorant. -/
theorem setIntegral_le_integral_of_le {s : Set E3} (hs : MeasurableSet s) {f g : E3 → ℝ}
    (hf : IntegrableOn f s) (hg : Integrable g) (h0 : ∀ y, 0 ≤ g y) (hle : ∀ y ∈ s, f y ≤ g y) :
    ∫ y in s, f y ≤ ∫ y, g y :=
  (setIntegral_mono_on hf hg.integrableOn hs hle).trans
    (setIntegral_le_integral hg (Filter.Eventually.of_forall h0))

/-- **Surface integral bounded by `L¹` norms**: for `h ∈ C²` with `h, ∂ᵢh ∈ L¹(ℝ³)` and `t > 0`,
`|∫_{∂B(x,t)} h dσ| ≤ (3/t) ‖h‖₁ + Σᵢ ‖∂ᵢ h‖₁`. -/
theorem abs_integral_sphere_le_L1 {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hint : Integrable h)
    (hint' : ∀ i, Integrable (coordDeriv i h)) (x : E3) {t : ℝ} (ht : 0 < t) :
    |∫ y in sphere x t, h y ∂surfaceArea|
      ≤ (3 / t) * (∫ y, |h y|) + ∑ i, ∫ y, |coordDeriv i h y| := by
  refine (SphereIntegral.abs_integral_sphere_le hh x ht).trans ?_
  have h1 : ∫ y in closedBall x t, |h y| ≤ ∫ y, |h y| :=
    setIntegral_le_integral hint.abs (Filter.Eventually.of_forall fun y => abs_nonneg _)
  have hgrad_cont : Continuous (gradient h) :=
    SphereIntegral.continuous_gradient_of_contDiff (hh.of_le one_le_two)
  have h2 : ∫ y in closedBall x t, ‖gradient h y‖ ≤ ∑ i, ∫ y, |coordDeriv i h y| := by
    rw [← integral_finsetSum _ (fun i _ => (hint' i).abs)]
    refine setIntegral_le_integral_of_le measurableSet_closedBall
      (hgrad_cont.norm.continuousOn.integrableOn_compact (isCompact_closedBall x t))
      (integrable_finsetSum _ (fun i _ => (hint' i).abs))
      (fun y => Finset.sum_nonneg fun i _ => abs_nonneg _) (fun y _ => norm_gradient_le_sum h y)
  have h3 : 0 ≤ 3 / t := by positivity
  calc (3 / t) * (∫ y in closedBall x t, |h y|) + ∫ y in closedBall x t, ‖gradient h y‖
      ≤ (3 / t) * (∫ y, |h y|) + ∑ i, ∫ y, |coordDeriv i h y| := by gcongr

/-- The `i`-th summand `hᵢ(y) = ∂ᵢφ(y) (yᵢ − xᵢ)` of the gradient term of Kirchhoff's formula:
its `j`-th partial derivative. -/
theorem coordDeriv_mul_sub {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : E3) (i j : Fin 3) (y : E3) :
    coordDeriv j (fun y => coordDeriv i φ y * (y i - x i)) y
      = coordDeriv i φ y * (if i = j then 1 else 0)
        + (y i - x i) * coordDeriv j (coordDeriv i φ) y := by
  have hc : HasFDerivAt (coordDeriv i φ) (fderiv ℝ (coordDeriv i φ) y) y :=
    ((contDiff_coordDeriv (n := 1) hφ i).differentiable one_ne_zero y).hasFDerivAt
  have hd : HasFDerivAt (fun y : E3 => y i - x i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) y :=
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)).sub_const (x i)
  have hprod := hc.mul hd
  have hfd : fderiv ℝ (fun y => coordDeriv i φ y * (y i - x i)) y
      = coordDeriv i φ y • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)
        + (y i - x i) • fderiv ℝ (coordDeriv i φ) y := hprod.fderiv
  simp only [coordDeriv] at hfd ⊢
  rw [hfd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hproj : (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))
      = if i = j then 1 else 0 := by simp [PiLp.single_apply]
  rw [hproj]

/-- Pointwise bound for the gradient of `hᵢ(y) = ∂ᵢφ(y)(yᵢ − xᵢ)` on the ball `B(x,t)`:
`‖∇hᵢ(y)‖ ≤ |∂ᵢφ(y)| + t Σⱼ |∂ⱼ∂ᵢφ(y)|`. -/
theorem norm_gradient_mul_sub_le {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : E3) (i : Fin 3) {t : ℝ}
    {y : E3} (hy : y ∈ closedBall x t) :
    ‖gradient (fun y => coordDeriv i φ y * (y i - x i)) y‖
      ≤ |coordDeriv i φ y| + t * ∑ j, |coordDeriv j (coordDeriv i φ) y| := by
  have hyx : |y i - x i| ≤ t := by
    have h1 := PiLp.norm_apply_le (y - x) i
    have h2 : ‖y - x‖ ≤ t := by rw [mem_closedBall, dist_eq_norm] at hy; exact hy
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at h1
    exact h1.trans h2
  have ht0 : 0 ≤ t := (abs_nonneg _).trans hyx
  refine (norm_gradient_le_sum _ y).trans ?_
  have hpt : ∀ j, |coordDeriv j (fun y => coordDeriv i φ y * (y i - x i)) y|
      ≤ |coordDeriv i φ y| * (if i = j then 1 else 0) + t * |coordDeriv j (coordDeriv i φ) y| := by
    intro j
    rw [coordDeriv_mul_sub hφ x i j y]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have : |(if i = j then (1 : ℝ) else 0)| = if i = j then 1 else 0 := by split_ifs <;> simp
    rw [this]
    gcongr
  refine (Finset.sum_le_sum fun j _ => hpt j).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp

/-- **Gradient term of Kirchhoff's formula bounded by `L¹` norms**: for `φ ∈ C³` with
`∂ᵢφ, ∂ᵢ∂ⱼφ ∈ L¹(ℝ³)` and `t > 0`,
`|∫_{∂B(x,t)} ⟪∇φ(y), y − x⟫ dσ| ≤ 4 Σᵢ ‖∂ᵢφ‖₁ + t Σᵢⱼ ‖∂ⱼ∂ᵢφ‖₁`. -/
theorem abs_integral_sphere_inner_gradient_le {φ : E3 → ℝ} (hφ : ContDiff ℝ 3 φ)
    (h1 : ∀ i, Integrable (coordDeriv i φ))
    (h2 : ∀ i j, Integrable (coordDeriv i (coordDeriv j φ))) (x : E3) {t : ℝ} (ht : 0 < t) :
    |∫ y in sphere x t, ⟪gradient φ y, y - x⟫ ∂surfaceArea|
      ≤ 4 * (∑ i, ∫ y, |coordDeriv i φ y|)
        + t * ∑ i, ∑ j, ∫ y, |coordDeriv j (coordDeriv i φ) y| := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  -- the summands `hᵢ`
  set H : Fin 3 → E3 → ℝ := fun i y => coordDeriv i φ y * (y i - x i) with hH_def
  have hH_C2 : ∀ i, ContDiff ℝ 2 (H i) := fun i =>
    (contDiff_coordDeriv (n := 2) hφ i).mul
      (((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff).sub contDiff_const)
  have hH_int : ∀ i, IntegrableOn (H i) (sphere x t) surfaceArea := fun i =>
    integrableOn_sphere_of_continuous' (hH_C2 i).continuous x ht
  have hsum : (fun y => ⟪gradient φ y, y - x⟫) = fun y => ∑ i, H i y :=
    funext fun y => inner_gradient_sub_eq_sum φ x y
  rw [hsum, integral_finsetSum _ (fun i _ => hH_int i)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  -- bound for each summand
  have hbound : ∀ i, |∫ y in sphere x t, H i y ∂surfaceArea|
      ≤ 4 * (∫ y, |coordDeriv i φ y|) + t * ∑ j, ∫ y, |coordDeriv j (coordDeriv i φ) y| := by
    intro i
    refine (SphereIntegral.abs_integral_sphere_le (hH_C2 i) x ht).trans ?_
    -- first term: `(3/t) ∫_B |hᵢ| ≤ 3 ‖∂ᵢφ‖₁`
    have hA : ∫ y in closedBall x t, |H i y| ≤ ∫ y, t * |coordDeriv i φ y| := by
      refine setIntegral_le_integral_of_le measurableSet_closedBall
        ((hH_C2 i).continuous.abs.continuousOn.integrableOn_compact (isCompact_closedBall x t))
        ((h1 i).abs.const_mul t) (fun y => mul_nonneg ht.le (abs_nonneg _)) ?_
      intro y hy
      have hyx : |y i - x i| ≤ t := by
        have h1 := PiLp.norm_apply_le (y - x) i
        have h2 : ‖y - x‖ ≤ t := by rw [mem_closedBall, dist_eq_norm] at hy; exact hy
        simp only [PiLp.sub_apply, Real.norm_eq_abs] at h1
        exact h1.trans h2
      simp only [hH_def, abs_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hyx (abs_nonneg _)
    have hA' : (3 / t) * (∫ y in closedBall x t, |H i y|) ≤ 3 * ∫ y, |coordDeriv i φ y| := by
      calc (3 / t) * (∫ y in closedBall x t, |H i y|)
          ≤ (3 / t) * ∫ y, t * |coordDeriv i φ y| := by gcongr
        _ = 3 * ∫ y, |coordDeriv i φ y| := by
          rw [integral_const_mul]; field_simp
    -- second term: `∫_B ‖∇hᵢ‖ ≤ ‖∂ᵢφ‖₁ + t Σⱼ ‖∂ⱼ∂ᵢφ‖₁`
    have hgrad_cont : Continuous (gradient (H i)) :=
      SphereIntegral.continuous_gradient_of_contDiff ((hH_C2 i).of_le one_le_two)
    have hB : ∫ y in closedBall x t, ‖gradient (H i) y‖
        ≤ (∫ y, |coordDeriv i φ y|) + t * ∑ j, ∫ y, |coordDeriv j (coordDeriv i φ) y| := by
      have hg_int : Integrable fun y =>
          |coordDeriv i φ y| + t * ∑ j, |coordDeriv j (coordDeriv i φ) y| :=
        (h1 i).abs.add ((integrable_finsetSum _ (fun j _ => (h2 j i).abs)).const_mul t)
      refine (setIntegral_le_integral_of_le measurableSet_closedBall
        (hgrad_cont.norm.continuousOn.integrableOn_compact (isCompact_closedBall x t)) hg_int
        (fun y => add_nonneg (abs_nonneg _)
          (mul_nonneg ht.le (Finset.sum_nonneg fun j _ => abs_nonneg _)))
        (fun y hy => norm_gradient_mul_sub_le hφ2 x i hy)).trans (le_of_eq ?_)
      rw [integral_add (h1 i).abs ((integrable_finsetSum _ (fun j _ => (h2 j i).abs)).const_mul t),
        integral_const_mul, integral_finsetSum _ (fun j _ => (h2 j i).abs)]
    linarith
  refine (Finset.sum_le_sum fun i _ => hbound i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

set_option maxHeartbeats 800000 in
/-- **`L¹` decay estimate for the 3D wave equation** (Kirchhoff + surface-to-volume estimate):
for a classical solution `u` of `u_tt = Δu` with data `φ ∈ C³`, `ψ ∈ C²` whose derivatives up to
the indicated orders are integrable, and every `t ≥ 1`,

  `|u(x,t)| ≤ (5/(4πt)) (‖φ‖₁ + Σᵢ‖∂ᵢφ‖₁ + Σᵢⱼ‖∂ᵢ∂ⱼφ‖₁ + ‖ψ‖₁ + Σᵢ‖∂ᵢψ‖₁)`. -/
theorem IsSolutionWaveIVP3D.abs_le_L1 {φ ψ : E3 → ℝ} {u : E3 → ℝ → ℝ}
    (hφ : ContDiff ℝ 3 φ) (hψ : ContDiff ℝ 2 ψ) (hu : IsSolutionWaveIVP3D 1 φ ψ u)
    (hφ₀ : Integrable φ) (hφ₁ : ∀ i, Integrable (coordDeriv i φ))
    (hφ₂ : ∀ i j, Integrable (coordDeriv i (coordDeriv j φ)))
    (hψ₀ : Integrable ψ) (hψ₁ : ∀ i, Integrable (coordDeriv i ψ)) (x : E3) {t : ℝ}
    (ht : 1 ≤ t) :
    |u x t| ≤ 5 / (4 * π * t) * ((∫ y, |φ y|) + (∑ i, ∫ y, |coordDeriv i φ y|)
      + (∑ i, ∑ j, ∫ y, |coordDeriv i (coordDeriv j φ) y|) + (∫ y, |ψ y|)
      + ∑ i, ∫ y, |coordDeriv i ψ y|) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  -- Kirchhoff's formula
  have hK := hu.eq_kirchhoff one_pos x ht0
  simp only [one_pow, mul_one, one_mul] at hK
  rw [hK]
  -- split the sphere integral
  have hgrad_cont : Continuous (gradient φ) :=
    SphereIntegral.continuous_gradient_of_contDiff (hφ.of_le (by norm_num))
  have hi1 : IntegrableOn φ (sphere x t) surfaceArea :=
    integrableOn_sphere_of_continuous' hφ.continuous x ht0
  have hi2 : IntegrableOn (fun y : E3 => ⟪gradient φ y, y - x⟫) (sphere x t) surfaceArea :=
    integrableOn_sphere_of_continuous' (hgrad_cont.inner (continuous_id.sub continuous_const))
      x ht0
  have hi3 : IntegrableOn (fun y : E3 => t * ψ y) (sphere x t) surfaceArea :=
    integrableOn_sphere_of_continuous' (continuous_const.mul hψ.continuous) x ht0
  have hi12 : IntegrableOn (fun y : E3 => φ y + ⟪gradient φ y, y - x⟫) (sphere x t) surfaceArea :=
    hi1.add hi2
  rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul]
  -- abbreviations for the `L¹` norms
  set S₀ := ∫ y, |φ y| with hS₀
  set S₁ := ∑ i, ∫ y, |coordDeriv i φ y| with hS₁
  set S₂ := ∑ i, ∑ j, ∫ y, |coordDeriv i (coordDeriv j φ) y| with hS₂
  set T₀ := ∫ y, |ψ y| with hT₀
  set T₁ := ∑ i, ∫ y, |coordDeriv i ψ y| with hT₁
  have hS₀0 : 0 ≤ S₀ := integral_nonneg fun y => abs_nonneg _
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun i _ => integral_nonneg fun y => abs_nonneg _
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => integral_nonneg fun y => abs_nonneg _
  have hT₀0 : 0 ≤ T₀ := integral_nonneg fun y => abs_nonneg _
  have hT₁0 : 0 ≤ T₁ := Finset.sum_nonneg fun i _ => integral_nonneg fun y => abs_nonneg _
  -- the three bounds
  have hA := abs_integral_sphere_le_L1 hφ2 hφ₀ hφ₁ x ht0
  have hB := abs_integral_sphere_inner_gradient_le hφ hφ₁ hφ₂ x ht0
  have hC := abs_integral_sphere_le_L1 hψ hψ₀ hψ₁ x ht0
  have hS₂' : ∑ i, ∑ j, ∫ y, |coordDeriv j (coordDeriv i φ) y| = S₂ := Finset.sum_comm
  rw [hS₂'] at hB
  -- assemble
  have hpos : 0 < 1 / (4 * π * t ^ 2) := by positivity
  have h3t : 3 / t ≤ 3 := div_le_self (by norm_num) ht
  calc |1 / (4 * π * t ^ 2) * ((∫ y in sphere x t, φ y ∂surfaceArea)
          + (∫ y in sphere x t, ⟪gradient φ y, y - x⟫ ∂surfaceArea)
          + t * ∫ y in sphere x t, ψ y ∂surfaceArea)|
      = 1 / (4 * π * t ^ 2) * |(∫ y in sphere x t, φ y ∂surfaceArea)
          + (∫ y in sphere x t, ⟪gradient φ y, y - x⟫ ∂surfaceArea)
          + t * ∫ y in sphere x t, ψ y ∂surfaceArea| := by
        rw [abs_mul, abs_of_pos hpos]
    _ ≤ 1 / (4 * π * t ^ 2) * (|∫ y in sphere x t, φ y ∂surfaceArea|
          + |∫ y in sphere x t, ⟪gradient φ y, y - x⟫ ∂surfaceArea|
          + t * |∫ y in sphere x t, ψ y ∂surfaceArea|) := by
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos ht0]
        gcongr
        exact abs_add_le _ _
    _ ≤ 1 / (4 * π * t ^ 2) * (((3 / t) * S₀ + S₁) + (4 * S₁ + t * S₂)
          + t * ((3 / t) * T₀ + T₁)) := by gcongr
    _ ≤ 1 / (4 * π * t ^ 2) * (5 * t * (S₀ + S₁ + S₂ + T₀ + T₁)) := by
        gcongr
        have e1 : t * ((3 / t) * T₀ + T₁) = 3 * T₀ + t * T₁ := by field_simp
        rw [e1]
        nlinarith [mul_le_mul_of_nonneg_right h3t hS₀0, mul_le_mul_of_nonneg_right ht hS₀0,
          mul_le_mul_of_nonneg_right ht hS₁0, mul_le_mul_of_nonneg_right ht hT₀0,
          mul_nonneg ht0.le hS₂0, mul_nonneg ht0.le hT₁0]
    _ = 5 / (4 * π * t) * (S₀ + S₁ + S₂ + T₀ + T₁) := by
        field_simp

end Wave
