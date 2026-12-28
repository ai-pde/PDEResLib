import PDEResLib.Toolkit.FunctionSpaces.BD.Strain
import PDEResLib.Toolkit.FunctionSpaces.BV.Embeddings.Poincare

/-!
# Infinitesimal rigid motions and the kernel of the strain

An *infinitesimal rigid motion* of `E` is a map `x ↦ A x + b` with `A` antisymmetric. These are
exactly the fields with zero strain: if `Ω` is open and connected and `u` is locally integrable on
`Ω` with `|Eu|(Ω) = 0`, then `u` agrees a.e. on `Ω` with an infinitesimal rigid motion.

## Main definitions

* `PDEResLib.rigidMotions E`: the space of infinitesimal rigid motions, of finite dimension.
* `PDEResLib.skewFit w x₀ δ`: the antisymmetric map fitted to the values of `w` at `x₀` and at the
  points `x₀ + δ bᵢ`, for the standard orthonormal basis `b`.

## Main results

* `PDEResLib.norm_sub_sub_skewFit_le`: `w x - w x₀ - (skewFit w x₀ δ) (x - x₀)` is bounded by the
  numbers `|⟪w y - w z, y - z⟫|` for `y, z` among `x`, `x₀` and `x₀ + δ bᵢ`.
* `PDEResLib.strainVariation_eq_zero_iff`: **the kernel of the strain** on a connected open set.

## Implementation notes

For `C¹` fields `⟪w x - w y, x - y⟫` is the integral of `⟪(Ew) (x - y), x - y⟫` over the segment
`[y, x]`, so no second derivatives are needed. The passage to integrable fields is by mollification,
and uses that a space of finite dimension is closed in `L¹`.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology Metric Module
open scoped ENNReal NNReal RealInnerProductSpace Convolution ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The space of infinitesimal rigid motions -/

variable (E) in
/-- **Infinitesimal rigid motions**: the maps `x ↦ A x + b` with `A` antisymmetric. -/
def rigidMotions : Submodule ℝ (E → E) where
  carrier := {f | ∃ (A : E →L[ℝ] E) (b : E), (∀ v, ⟪A v, v⟫ = 0) ∧ ∀ x, f x = A x + b}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨A, b, hA, hf⟩ ⟨B, c, hB, hg⟩
    refine ⟨A + B, b + c, fun v ↦ by simp [inner_add_left, hA, hB], fun x ↦ ?_⟩
    rw [Pi.add_apply, hf, hg, add_apply]
    abel
  smul_mem' := by
    rintro a f ⟨A, b, hA, hf⟩
    refine ⟨a • A, a • b, fun v ↦ by simp [real_inner_smul_left, hA], fun x ↦ ?_⟩
    rw [Pi.smul_apply, hf, smul_add]
    rfl

/-- Membership in the space of infinitesimal rigid motions. -/
theorem mem_rigidMotions {f : E → E} : f ∈ rigidMotions E ↔
    ∃ (A : E →L[ℝ] E) (b : E), (∀ v, ⟪A v, v⟫ = 0) ∧ ∀ x, f x = A x + b := Iff.rfl

/-- Infinitesimal rigid motions are smooth. -/
theorem contDiff_of_mem_rigidMotions {f : E → E} (hf : f ∈ rigidMotions E) {n : ℕ∞ω} :
    ContDiff ℝ n f := by
  obtain ⟨A, b, -, h⟩ := hf
  rw [funext h]
  exact A.contDiff.add contDiff_const

/-- Two infinitesimal rigid motions which agree on a ball are equal. -/
theorem eq_of_mem_rigidMotions_of_eqOn_ball {f g : E → E} (hf : f ∈ rigidMotions E)
    (hg : g ∈ rigidMotions E) {x₀ : E} {r : ℝ} (hr : 0 < r) (h : EqOn f g (ball x₀ r)) :
    f = g := by
  obtain ⟨A, b, -, hA⟩ := (rigidMotions E).sub_mem hf hg
  have h0 : ∀ x ∈ ball x₀ r, A x + b = 0 := fun x hx ↦ by
    rw [← hA, Pi.sub_apply, h hx, sub_self]
  have hx₀ := h0 x₀ (mem_ball_self hr)
  have hA0 : ∀ v, A v = 0 := fun v ↦ by
    have hc : Tendsto (fun t : ℝ ↦ x₀ + t • v) (𝓝[>] 0) (𝓝 x₀) := by
      have : Continuous fun t : ℝ ↦ x₀ + t • v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ :=
      ((hc.eventually (ball_mem_nhds x₀ hr)).and self_mem_nhdsWithin).exists
    have h1 := h0 _ ht
    rw [map_add, map_smul, add_right_comm, hx₀, zero_add] at h1
    exact (smul_eq_zero.1 h1).resolve_left (ne_of_gt ht0)
  have hb : b = 0 := by simpa [hA0] using hx₀
  exact sub_eq_zero.1 (funext fun x ↦ by rw [hA, hA0, hb, add_zero, Pi.zero_apply])

variable [FiniteDimensional ℝ E]

/-- The space of infinitesimal rigid motions has finite dimension. -/
instance finiteDimensional_rigidMotions : FiniteDimensional ℝ (rigidMotions E) := by
  let L : ((E →L[ℝ] E) × E) →ₗ[ℝ] (E → E) :=
    { toFun := fun p x ↦ p.1 x + p.2
      map_add' := fun p q ↦ funext fun x ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_apply, Pi.add_apply]
        abel
      map_smul' := fun a p ↦ funext fun x ↦ by simp [smul_add] }
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range L) ?_
  rintro f ⟨A, b, -, h⟩
  exact ⟨(A, b), funext fun x ↦ (h x).symm⟩

/-! ### The fitted rigid motion -/

/-- The antisymmetric linear map fitted to the values of `w` at `x₀` and at the points `x₀ + δ bᵢ`:
`X ↦ (2δ)⁻¹ ∑ᵢ (⟪bᵢ, X⟫ Gᵢ - ⟪Gᵢ, X⟫ bᵢ)` with `Gᵢ = w (x₀ + δ bᵢ) - w x₀`. -/
def skewFit (w : E → E) (x₀ : E) (δ : ℝ) : E →L[ℝ] E :=
  (2 * δ)⁻¹ • ∑ i, ((innerSL ℝ (stdOrthonormalBasis ℝ E i)).smulRight
      (w (x₀ + δ • stdOrthonormalBasis ℝ E i) - w x₀) -
    (innerSL ℝ (w (x₀ + δ • stdOrthonormalBasis ℝ E i) - w x₀)).smulRight
      (stdOrthonormalBasis ℝ E i))

/-- The value of the fitted antisymmetric map. -/
theorem skewFit_apply (w : E → E) (x₀ : E) (δ : ℝ) (X : E) : skewFit w x₀ δ X =
    (2 * δ)⁻¹ • ∑ i, (⟪stdOrthonormalBasis ℝ E i, X⟫ •
        (w (x₀ + δ • stdOrthonormalBasis ℝ E i) - w x₀) -
      ⟪w (x₀ + δ • stdOrthonormalBasis ℝ E i) - w x₀, X⟫ • stdOrthonormalBasis ℝ E i) := by
  rw [skewFit, smul_apply, sum_apply]
  rfl

/-- The fitted map is antisymmetric. -/
theorem inner_skewFit_self (w : E → E) (x₀ : E) (δ : ℝ) (X : E) :
    ⟪skewFit w x₀ δ X, X⟫ = 0 := by
  rw [skewFit_apply, real_inner_smul_left, sum_inner, Finset.sum_eq_zero, mul_zero]
  intro i _
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, mul_comm, sub_self]

/-- The fitted rigid motion `x ↦ w x₀ + (skewFit w x₀ δ) (x - x₀)`. -/
theorem fit_mem_rigidMotions (w : E → E) (x₀ : E) (δ : ℝ) :
    (fun x ↦ w x₀ + skewFit w x₀ δ (x - x₀)) ∈ rigidMotions E :=
  ⟨skewFit w x₀ δ, w x₀ - skewFit w x₀ δ x₀, inner_skewFit_self w x₀ δ, fun x ↦ by
    dsimp only
    rw [map_sub]
    abel⟩

/-- **Distance to the fitted rigid motion**, in terms of the numbers `|⟪w y - w z, y - z⟫|` for
`y, z` among `x`, `x₀` and the points `x₀ + δ bᵢ`. -/
theorem norm_sub_sub_skewFit_le (w : E → E) (x₀ x : E) {δ : ℝ} (hδ : 0 < δ) :
    let p := fun i ↦ x₀ + δ • stdOrthonormalBasis ℝ E i
    let I := fun y z ↦ |⟪w y - w z, y - z⟫|
    ‖w x - (w x₀ + skewFit w x₀ δ (x - x₀))‖ ≤
      δ⁻¹ * ∑ i, (I x (p i) + I x x₀ + I (p i) x₀) +
        (2 * δ ^ 2)⁻¹ * ‖x - x₀‖ * ∑ i, ∑ j, (I (p i) (p j) + I (p i) x₀ + I (p j) x₀) := by
  intro p I
  set b := stdOrthonormalBasis ℝ E
  set X := x - x₀
  set G : _ → E := fun i ↦ w (p i) - w x₀
  have hp : ∀ i, p i - x₀ = δ • b i := fun i ↦ add_sub_cancel_left _ _
  set e := w x - (w x₀ + skewFit w x₀ δ X)
  have hδ0 : δ ≠ 0 := hδ.ne'
  -- the coordinates of the error
  have hcoord : ∀ i, ⟪e, b i⟫ = (⟪w x - w x₀, b i⟫ + δ⁻¹ * ⟪G i, X⟫) -
      (2 * δ)⁻¹ * ∑ j, ⟪b j, X⟫ * (⟪G j, b i⟫ + ⟪G i, b j⟫) := fun i ↦ by
    have h1 : ⟪skewFit w x₀ δ X, b i⟫ =
        (2 * δ)⁻¹ * (∑ j, ⟪b j, X⟫ * ⟪G j, b i⟫ - ⟪G i, X⟫) := by
      rw [skewFit_apply, real_inner_smul_left, sum_inner]
      congr 1
      have hj : ∀ j, ⟪⟪b j, X⟫ • G j - ⟪G j, X⟫ • b j, b i⟫ =
          ⟪b j, X⟫ * ⟪G j, b i⟫ - ⟪G j, X⟫ * ⟪b j, b i⟫ := fun j ↦ by
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      refine (Finset.sum_congr rfl fun j _ ↦ hj j).trans ?_
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [b.inner_eq_zero hj, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ i) h), real_inner_self_eq_norm_sq, b.norm_eq_one,
        one_pow, mul_one]
    have h2 : ⟪G i, X⟫ = ∑ j, ⟪b j, X⟫ * ⟪G i, b j⟫ := by
      rw [← b.sum_inner_mul_inner (G i) X]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have h3 : ∑ j, ⟪b j, X⟫ * (⟪G j, b i⟫ + ⟪G i, b j⟫) =
        ∑ j, ⟪b j, X⟫ * ⟪G j, b i⟫ + ⟪G i, X⟫ := by
      rw [h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _
    rw [h3, show e = (w x - w x₀) - skewFit w x₀ δ X from (sub_sub _ _ _).symm, inner_sub_left, h1]
    field_simp
    ring
  -- the first part
  have hfirst : ∀ i, |⟪w x - w x₀, b i⟫ + δ⁻¹ * ⟪G i, X⟫| ≤
      δ⁻¹ * (I x (p i) + I x x₀ + I (p i) x₀) := fun i ↦ by
    have h1 : ⟪w x - w (p i), x - p i⟫ = ⟪w x - w x₀, x - x₀⟫ + ⟪w (p i) - w x₀, p i - x₀⟫ -
        δ * (⟪w x - w x₀, b i⟫ + δ⁻¹ * ⟪G i, X⟫) := by
      rw [show w x - w (p i) = (w x - w x₀) - G i by simp only [G]; abel,
        show x - p i = X - δ • b i by rw [← hp i]; simp only [X]; abel, hp i]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, G, X]
      field_simp
      ring
    have h2 : ⟪w x - w x₀, b i⟫ + δ⁻¹ * ⟪G i, X⟫ = δ⁻¹ * (⟪w x - w x₀, x - x₀⟫ +
        ⟪w (p i) - w x₀, p i - x₀⟫ - ⟪w x - w (p i), x - p i⟫) := by
      rw [h1]
      field_simp
      ring
    rw [h2, abs_mul, abs_of_pos (inv_pos.2 hδ)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hδ).le
    calc _ ≤ |⟪w x - w x₀, x - x₀⟫| + |⟪w (p i) - w x₀, p i - x₀⟫| +
          |⟪w x - w (p i), x - p i⟫| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ = _ := by simp only [I]; ring
  -- the symmetric part of the coefficients
  have hsym : ∀ i j, |⟪G j, b i⟫ + ⟪G i, b j⟫| ≤
      δ⁻¹ * (I (p i) (p j) + I (p i) x₀ + I (p j) x₀) := fun i j ↦ by
    have h2 : ⟪G j, b i⟫ + ⟪G i, b j⟫ = δ⁻¹ * (⟪w (p i) - w x₀, p i - x₀⟫ +
        ⟪w (p j) - w x₀, p j - x₀⟫ - ⟪w (p i) - w (p j), p i - p j⟫) := by
      rw [show w (p i) - w (p j) = G i - G j by simp only [G]; abel,
        show p i - p j = δ • b i - δ • b j by rw [← hp i, ← hp j]; abel, hp i, hp j]
      simp only [inner_sub_left (G i) (G j), inner_sub_right, real_inner_smul_right]
      simp only [G]
      field_simp
      ring
    rw [h2, abs_mul, abs_of_pos (inv_pos.2 hδ)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hδ).le
    calc _ ≤ |⟪w (p i) - w x₀, p i - x₀⟫| + |⟪w (p j) - w x₀, p j - x₀⟫| +
          |⟪w (p i) - w (p j), p i - p j⟫| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ = _ := by simp only [I]; ring
  have hX : ∀ j, |⟪b j, X⟫| ≤ ‖X‖ := fun j ↦
    (abs_real_inner_le_norm _ _).trans_eq (by rw [b.norm_eq_one, one_mul])
  calc ‖e‖ ≤ ∑ i, |⟪e, b i⟫| := by
        conv_lhs => rw [← b.sum_repr e]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [norm_smul, b.norm_eq_one, mul_one, b.repr_apply_apply, real_inner_comm,
          Real.norm_eq_abs]
    _ ≤ ∑ i, (δ⁻¹ * (I x (p i) + I x x₀ + I (p i) x₀) + (2 * δ ^ 2)⁻¹ * ‖X‖ *
          ∑ j, (I (p i) (p j) + I (p i) x₀ + I (p j) x₀)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hcoord i]
        refine (abs_sub _ _).trans (add_le_add (hfirst i) ?_)
        rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * δ)⁻¹)]
        calc (2 * δ)⁻¹ * |∑ j, ⟪b j, X⟫ * (⟪G j, b i⟫ + ⟪G i, b j⟫)|
            ≤ (2 * δ)⁻¹ * ∑ j, ‖X‖ * (δ⁻¹ * (I (p i) (p j) + I (p i) x₀ + I (p j) x₀)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [abs_mul]
              exact mul_le_mul (hX j) (hsym i j) (abs_nonneg _) (norm_nonneg _)
          _ = _ := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              field_simp
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- A field with `⟪w y - w z, y - z⟫ = 0` on a neighbourhood `s` of `x₀` agrees on `s` with an
infinitesimal rigid motion. -/
theorem exists_mem_rigidMotions_eqOn {w : E → E} {s : Set E} {x₀ : E} (hs : s ∈ 𝓝 x₀)
    (h : ∀ y ∈ s, ∀ z ∈ s, ⟪w y - w z, y - z⟫ = 0) : ∃ R ∈ rigidMotions E, EqOn w R s := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  have hδ : 0 < r / 2 := half_pos hr
  have hp : ∀ i, x₀ + (r / 2) • stdOrthonormalBasis ℝ E i ∈ s := fun i ↦ hrs (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, OrthonormalBasis.norm_eq_one, mul_one,
      Real.norm_of_nonneg hδ.le]
    exact half_lt_self hr)
  have hx₀ : x₀ ∈ s := mem_of_mem_nhds hs
  refine ⟨_, fit_mem_rigidMotions w x₀ (r / 2), fun x hx ↦ ?_⟩
  have h1 := norm_sub_sub_skewFit_le w x₀ x hδ
  simp only [h _ hx _ (hp _), h _ hx _ hx₀, h _ (hp _) _ (hp _), h _ (hp _) _ hx₀, abs_zero,
    add_zero, Finset.sum_const_zero, mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

omit [FiniteDimensional ℝ E] in
/-- **The strain along a segment**: if `w` is `C¹` on an open set `U` containing the segment
`[y, x]`, then `|⟪w x - w y, x - y⟫| ≤ ∫₀¹ |⟪Dw (y + t (x - y)) (x - y), x - y⟫| dt`. -/
theorem enorm_inner_sub_le_lintegral_segment {w : E → E} {U : Set E} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 1 w U) {x y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ U) :
    ‖⟪w x - w y, x - y⟫‖ₑ ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖⟪fderiv ℝ w (y + t • (x - y)) (x - y), x - y⟫‖ₑ := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ ⟪w (y + t • (x - y)), x - y⟫)
      ⟪fderiv ℝ w (y + t • (x - y)) (x - y), x - y⟫ t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : DifferentiableAt ℝ w (y + t • (x - y)) :=
      (hw.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hseg t ht))
    have h2 : HasDerivAt (fun u : ℝ ↦ y + u • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    simpa using (h1.hasFDerivAt.comp_hasDerivAt t h2).inner ℝ (hasDerivAt_const t (x - y))
  have hc : ContinuousOn (fun t : ℝ ↦ ⟪fderiv ℝ w (y + t • (x - y)) (x - y), x - y⟫)
      (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (((hw.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun t ht ↦ hseg t ht).clm_apply continuousOn_const).inner continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at hftc
  rw [inner_sub_left, ← hftc, intervalIntegral.integral_of_le zero_le_one]
  exact eNorm_integral_le_lintegral_eNorm _

/-! ### Fields with zero strain -/

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {u : E → E}

omit [FiniteDimensional ℝ E] in
/-- Infinitesimal rigid motions are integrable on compact sets. -/
theorem memLp_of_mem_rigidMotions [IsFiniteMeasureOnCompacts μ] {K : Set E} (hK : IsCompact K)
    {R : E → E} (hR : R ∈ rigidMotions E) : MemLp R 1 (μ.restrict K) :=
  memLp_one_iff_integrable.2 ((contDiff_of_mem_rigidMotions (n := 0)
    hR).continuous.continuousOn.integrableOn_compact hK)

/-- The restriction of infinitesimal rigid motions to a compact set `K`, as a linear map into
`L¹(K)`. -/
def rigidMotionsToLp (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {K : Set E}
    (hK : IsCompact K) : rigidMotions E →ₗ[ℝ] Lp E 1 (μ.restrict K) where
  toFun f := (memLp_of_mem_rigidMotions hK f.2).toLp
  map_add' f g := MemLp.toLp_add (memLp_of_mem_rigidMotions hK f.2)
    (memLp_of_mem_rigidMotions hK g.2)
  map_smul' a f := MemLp.toLp_const_smul a (memLp_of_mem_rigidMotions hK f.2)

/-- A sequence of infinitesimal rigid motions which converges in `L¹(K)` on a compact set has an
infinitesimal rigid motion as limit. -/
theorem exists_mem_rigidMotions_ae_eq_of_tendsto [IsFiniteMeasureOnCompacts μ] {K : Set E}
    (hK : IsCompact K) {R : ℕ → E → E} (hR : ∀ j, R j ∈ rigidMotions E)
    (hu : MemLp u 1 (μ.restrict K))
    (h : Tendsto (fun j ↦ eLpNorm (R j - u) 1 (μ.restrict K)) atTop (𝓝 0)) :
    ∃ R' ∈ rigidMotions E, u =ᵐ[μ.restrict K] R' := by
  set L := rigidMotionsToLp μ hK
  have hcl : IsClosed (LinearMap.range L : Set (Lp E 1 (μ.restrict K))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hlim : Tendsto (fun j ↦ L ⟨R j, hR j⟩) atTop (𝓝 hu.toLp) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun j ↦ memLp_of_mem_rigidMotions hK (hR j)) _ hu).2 h
  obtain ⟨f, hf⟩ := hcl.mem_of_tendsto hlim (.of_forall fun j ↦ ⟨⟨R j, hR j⟩, rfl⟩)
  exact ⟨f, f.2, ((MemLp.toLp_eq_toLp_iff (memLp_of_mem_rigidMotions hK f.2) hu).1 hf).symm⟩

/-- If `|Eu|(Ω) = 0`, then `⟪u, v⟫` has weak derivative `0` along `v`, for every `v`. -/
theorem hasWeakLineDeriv_inner_zero_of_strainVariation_eq_zero (hu : LocallyIntegrableOn u Ω μ)
    (h : strainVariation μ Ω u = 0) (v : E) :
    HasWeakLineDeriv μ Ω (fun x ↦ ⟪u x, v⟫) v 0 := by
  have hl : LocallyIntegrableOn (fun x ↦ ⟪u x, v⟫) Ω μ := by
    intro x hx
    obtain ⟨t, ht, hi⟩ := hu x hx
    exact ⟨t, ht, hi.inner_const v⟩
  refine ⟨hl, locallyIntegrableOn_zero, fun φ ↦ ?_⟩
  set A : HSHom E E := HSHom.ofCLM E E ((innerSL ℝ v).smulRight v)
  have hA : HSHom.transpose A = A := HSHom.ext_eval fun a ↦ ext_inner_right ℝ fun b ↦ by
    rw [HSHom.inner_eval_transpose, HSHom.eval_ofCLM, HSHom.eval_ofCLM]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm a v]
    ring
  let Φ : 𝓓(Ω, HSHom E E) := ⟨fun x ↦ φ x • A, φ.contDiff.smul contDiff_const,
    φ.hasCompactSupport.smul_right, (tsupport_smul_subset_left _ _).trans φ.tsupport_subset⟩
  have hs : symTest Φ = Φ := by
    ext x : 1
    exact HSHom.sym_eq_self_iff.2 (by
      change HSHom.transpose (φ x • A) = φ x • A
      rw [map_smul, hA])
  have hΦ : ∀ x, fieldDiv Φ x = fderiv ℝ φ x v • v := fun x ↦ by
    have hd : DifferentiableAt ℝ φ x := φ.contDiff.differentiable (by simp) x
    have hz : fieldDiv (fun _ : E ↦ A) x = 0 := by simp [fieldDiv]
    change fieldDiv (fun y ↦ φ y • A) x = _
    rw [fieldDiv_smul hd (differentiableAt_const _), hz, smul_zero, zero_add, HSHom.eval_ofCLM,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm,
      InnerProductSpace.toDual_symm_apply]
  have h0 : strainFunctional μ Ω u Φ = 0 := by
    have h1 := functionalMass_strainFunctional hu Ω le_rfl
    rw [h] at h1
    obtain ⟨C, hC⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
    have h2 := ofReal_abs_apply_le_mul_functionalMass (L := strainFunctional μ Ω u)
      Φ.tsupport_subset ((norm_nonneg _).trans (hC 0)) hC
    rw [h1, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h2
    exact abs_nonpos_iff.1 h2
  rw [strainFunctional_apply_eq hu, hs, neg_eq_zero] at h0
  simp only [Pi.zero_apply, smul_zero, integral_zero, neg_zero]
  rw [← h0]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [hΦ, real_inner_smul_right, smul_eq_mul]

variable [μ.IsAddHaarMeasure]

/-- The mollifications of a field with zero strain have zero strain. -/
theorem inner_fderiv_normed_convolution_eq_zero (hu : LocallyIntegrableOn u Ω μ)
    (h : strainVariation μ Ω u = 0) (φ : ContDiffBump (0 : E)) {x : E}
    (hx : x ∈ shrinkOpens Ω φ.rOut) (v : E) :
    ⟪fderiv ℝ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x v, v⟫ = 0 := by
  have hk : ContDiff ℝ ∞ (φ.normed μ) := φ.contDiff_normed
  have hks := support_normed_subset_closedBall (μ := μ) φ
  have h1 := (hasWeakLineDeriv_inner_zero_of_strainVariation_eq_zero hu h
    v).convolution_fderiv_apply_eq hk hks hx
  have hi := (convolutionExistsAt_of_locallyIntegrableOn (ContinuousLinearMap.lsmul ℝ ℝ) hu
    (k := fun t ↦ fderiv ℝ (φ.normed μ) t v)
    ((hk.continuous_fderiv (by simp)).clm_apply continuous_const)
    (fun t ht ↦ ((support_fderiv_subset ℝ).trans (closure_minimal hks isClosed_closedBall))
      fun h0 ↦ ht (by simp [h0])) hx
    φ.rOut_pos.le).integrable
  rw [fderiv_normed_convolution_apply φ hu hx, real_inner_comm, convolution_def,
    ← integral_inner hi]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, Pi.zero_apply, smul_zero,
    integral_zero] at h1
  rw [← h1]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [ContinuousLinearMap.lsmul_apply, real_inner_smul_right, real_inner_comm, smul_eq_mul]

/-- A field with zero strain is an infinitesimal rigid motion on small balls. -/
theorem exists_mem_rigidMotions_ae_eq_ball (hu : LocallyIntegrableOn u Ω μ)
    (h : strainVariation μ Ω u = 0) {x₀ : E} {r : ℝ} (hr : 0 < r) (hB : closedBall x₀ r ⊆ Ω) :
    ∃ R ∈ rigidMotions E, u =ᵐ[μ.restrict (ball x₀ r)] R := by
  set K := closedBall x₀ r
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open Ω.isOpen hB
  set L := cthickening δ K
  have hL : IsCompact L := hK.cthickening
  let Ω' : Opens E := ⟨thickening δ K, isOpen_thickening⟩
  have hΩ' : (Ω' : Set E) ⊆ L := thickening_subset_cthickening _ _
  have hΩ'Ω : Ω' ≤ Ω := hΩ'.trans hsub
  have hui : IntegrableOn u L μ := hu.integrableOn_compact_subset hsub hL
  have hu' : LocallyIntegrableOn u Ω' μ := hu.mono_set hΩ'Ω
  have h' : strainVariation μ Ω' u = 0 :=
    le_antisymm ((strainVariation_mono hu hΩ'Ω).trans_eq h) bot_le
  have hKΩ' : K ⊆ Ω' := self_subset_thickening hδ K
  set φ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  set ψ : ℕ → E → E := fun j ↦ (φ j).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u
  have hconv := tendsto_eLpNorm_restrict_normed_convolution_sub (μ := μ) hK hKΩ' hφ le_rfl
    ENNReal.one_ne_top (memLp_one_iff_integrable.2 (hui.mono_set hΩ'))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.eventually (hK.eventually_subset_shrinkOpens hKΩ'))
  have hrig : ∀ j, ∃ R ∈ rigidMotions E, EqOn (ψ (j + N)) R K := fun j ↦ by
    have hj := hN (j + N) (Nat.le_add_left _ _)
    refine exists_mem_rigidMotions_eqOn (closedBall_mem_nhds x₀ hr) fun y hy z hz ↦ ?_
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (y - z) ∈ shrinkOpens Ω' (φ (j + N)).rOut :=
      fun t ht ↦ hj ((convex_closedBall x₀ r).add_smul_sub_mem hz hy ht)
    have h1 := enorm_inner_sub_le_lintegral_segment (shrinkOpens Ω' (φ (j + N)).rOut).isOpen
      ((contDiffOn_normed_convolution (μ := μ) (φ (j + N)) hu').of_le (by simp)) hseg
    rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [inner_fderiv_normed_convolution_eq_zero hu' h' (φ (j + N))
        (hseg t (Ioc_subset_Icc_self ht)), eNorm_zero], lintegral_zero] at h1
    exact eNorm_eq_zero.1 (le_antisymm h1 bot_le)
  choose R hR hRe using hrig
  obtain ⟨R', hR', he⟩ := exists_mem_rigidMotions_ae_eq_of_tendsto (μ := μ) hK hR
    (memLp_one_iff_integrable.2 (hui.mono_set (self_subset_cthickening K)))
    (((tendsto_add_atTop_iff_nat N).2 hconv).congr fun j ↦ eLpNorm_congr_ae (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [Pi.sub_apply, Pi.sub_apply, ← hRe j hx]))
  exact ⟨R', hR', ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall he⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **From local to global equality**: let `S` be a set of functions such that two members which
agree a.e. on a ball are equal. If `u` agrees a.e. with a member of `S` near every point of a
connected open set `Ω`, then it agrees a.e. on `Ω` with one member of `S`. -/
theorem exists_mem_ae_eq_of_forall_ball [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] {F : Type*} {S : Set (E → F)}
    (hS : ∀ f ∈ S, ∀ g ∈ S, ∀ (x : E) (r : ℝ), 0 < r → f =ᵐ[μ.restrict (ball x r)] g → f = g)
    (hne : S.Nonempty) (hΩ : IsPreconnected (Ω : Set E)) {u : E → F}
    (h : ∀ x ∈ Ω, ∃ r > 0, ∃ f ∈ S, u =ᵐ[μ.restrict (ball x r)] f) :
    ∃ f ∈ S, u =ᵐ[μ.restrict Ω] f := by
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | ⟨x₀, hx₀⟩
  · obtain ⟨f, hf⟩ := hne
    exact ⟨f, hf, by simp [hΩe, EventuallyEq]⟩
  obtain ⟨r₀, hr₀, f, hf, hfe⟩ := h x₀ hx₀
  have hsmall : ∀ (x : E) (r : ℝ) (y : E), ball y (r - dist y x) ⊆ ball x r := fun x r y ↦
    ball_subset_ball' (le_of_eq (sub_add_cancel r (dist y x)))
  set U : Set E := {x | ∃ r > 0, u =ᵐ[μ.restrict (ball x r)] f}
  set V : Set E := {x | ∃ r > 0, ∃ g ∈ S, g ≠ f ∧ u =ᵐ[μ.restrict (ball x r)] g}
  have hU : IsOpen U := Metric.isOpen_iff.2 fun x ⟨r, hr, hae⟩ ↦ ⟨r, hr, fun y hy ↦
    ⟨r - dist y x, sub_pos.2 hy, ae_restrict_of_ae_restrict_of_subset (hsmall x r y) hae⟩⟩
  have hV : IsOpen V := Metric.isOpen_iff.2 fun x ⟨r, hr, g, hg, hgf, hae⟩ ↦ ⟨r, hr, fun y hy ↦
    ⟨r - dist y x, sub_pos.2 hy, g, hg, hgf,
      ae_restrict_of_ae_restrict_of_subset (hsmall x r y) hae⟩⟩
  have hdisj : Disjoint U V := by
    refine Set.disjoint_left.2 fun x ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, g, hg, hgf, h₂⟩ ↦ hgf ?_
    have e₁ : u =ᵐ[μ.restrict (ball x (min r₁ r₂))] f :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_left _ _)) h₁
    have e₂ : u =ᵐ[μ.restrict (ball x (min r₁ r₂))] g :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_right _ _)) h₂
    exact hS g hg f hf x (min r₁ r₂) (lt_min hr₁ hr₂) (e₂.symm.trans e₁)
  have hcov : (Ω : Set E) ⊆ U ∪ V := fun x hx ↦ by
    obtain ⟨r, hr, g, hg, hge⟩ := h x hx
    by_cases hgf : g = f
    · exact Or.inl ⟨r, hr, hgf ▸ hge⟩
    · exact Or.inr ⟨r, hr, g, hg, hgf, hge⟩
  have hΩU : (Ω : Set E) ⊆ U :=
    hΩ.subset_left_of_subset_union hU hV hdisj hcov ⟨x₀, hx₀, r₀, hr₀, hfe⟩
  refine ⟨f, hf, ae_restrict_of_forall_isCompact Ω.isOpen fun K hK hKΩ ↦ ?_⟩
  have hKU : ∀ x ∈ K, ∃ r > 0, u =ᵐ[μ.restrict (ball x r)] f := fun x hx ↦ hΩU (hKΩ hx)
  choose! r hr hae using hKU
  obtain ⟨t, htK, hcovK⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (r x))
    fun x hx ↦ ball_mem_nhds x (hr x hx)
  exact ae_restrict_of_ae_restrict_of_subset hcovK
    ((ae_restrict_biUnion_finset_iff _ _ _).2 fun x hx ↦ hae x (htK x hx))

/-- Infinitesimal rigid motions have zero strain. -/
theorem strainVariation_eq_zero_of_mem_rigidMotions {R : E → E} (hR : R ∈ rigidMotions E) :
    strainVariation μ Ω R = 0 := by
  have hc : ContDiff ℝ 1 R := contDiff_of_mem_rigidMotions hR
  obtain ⟨A, b, hA, h⟩ := hR
  have hd : ∀ x, fderiv ℝ R x = A := fun x ↦ by
    rw [funext h]
    exact (A.hasFDerivAt.add_const b).fderiv
  have hs : HSHom.sym (HSHom.ofCLM E E A) = 0 := HSHom.ext_eval fun v ↦
    ext_inner_right ℝ fun z ↦ by
      rw [HSHom.sym_apply, map_smul, map_add, real_inner_smul_left, inner_add_left,
        HSHom.inner_eval_transpose, HSHom.eval_ofCLM, HSHom.eval_ofCLM, map_zero, inner_zero_left]
      have h1 := hA (v + z)
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hA, hA, zero_add,
        add_zero] at h1
      rw [real_inner_comm (A z) v, h1, mul_zero]
  rw [(hasWeakFDeriv_of_contDiff hc).strainVariation_eq]
  simp [hd, hs]

/-- **The kernel of the strain**: on a connected open set `Ω`, a locally integrable field `u` has
`|Eu|(Ω) = 0` iff it agrees a.e. with an infinitesimal rigid motion `x ↦ A x + b`, `A`
antisymmetric. -/
theorem strainVariation_eq_zero_iff (hΩ : IsPreconnected (Ω : Set E))
    (hu : LocallyIntegrableOn u Ω μ) :
    strainVariation μ Ω u = 0 ↔ ∃ R ∈ rigidMotions E, u =ᵐ[μ.restrict Ω] R := by
  refine ⟨fun h ↦ ?_, fun ⟨R, hR, h⟩ ↦ ?_⟩
  · refine exists_mem_ae_eq_of_forall_ball (S := (rigidMotions E : Set (E → E)))
      (fun f hf g hg x r hr hfg ↦ ?_) ⟨0, zero_mem _⟩ hΩ fun x hx ↦ ?_
    · exact eq_of_mem_rigidMotions_of_eqOn_ball hf hg hr
        (Measure.eqOn_open_of_ae_eq hfg isOpen_ball
          (contDiff_of_mem_rigidMotions (n := 0) hf).continuous.continuousOn
          (contDiff_of_mem_rigidMotions (n := 0) hg).continuous.continuousOn)
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
      exact ⟨r / 2, half_pos hr, exists_mem_rigidMotions_ae_eq_ball hu h (half_pos hr)
        ((closedBall_subset_ball (half_lt_self hr)).trans hsub)⟩
  · rw [strainVariation_congr_ae h, strainVariation_eq_zero_of_mem_rigidMotions hR]

end PDEResLib
