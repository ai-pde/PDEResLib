import PDEResLib.EllipticRegularity.Elliptic.Schauder.WeakDivergence
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Test functions for the half-space

Let `B` be an open set and `H = {c < ℓ}` an open half-space. A weak identity on `B ∩ H`, which holds
for test functions with compact support in `B ∩ H`, also holds for smooth functions that vanish on
the hyperplane `{ℓ = c}` and whose support meets the closed half-space inside `B`. For functions
whose extension by zero has a weak differential on `B`, the integration by parts holds for all
smooth functions with this condition on the support.

## Main definitions

* `halfSpace ℓ c`: the open half-space `{c < ℓ}`.

## Main results

* `integral_halfSpace_eq_zero`: the extension of the class of test functions for a weak identity.
* `integral_halfSpace_by_parts`: the integration by parts for functions with zero trace.
-/

open MeasureTheory TopologicalSpace Set Filter Metric
open scoped Distributions Topology ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

section Cutoff

/-- The derivative of the smooth transition is bounded. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |deriv Real.smoothTransition t| ≤ K := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hK t ht).trans (le_max_left _ _)
  · have h0 : deriv Real.smoothTransition t = 0 := by
      rcases lt_or_ge t 0 with h | h
      · have h1 : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 := by
          filter_upwards [Iio_mem_nhds h] with s hs using Real.smoothTransition.zero_of_nonpos hs.le
        rw [h1.deriv_eq, deriv_const]
      · have h2 : 1 < t := lt_of_not_ge fun h3 ↦ ht ⟨h, h3⟩
        have h1 : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 := by
          filter_upwards [Ioi_mem_nhds h2] with s hs using Real.smoothTransition.one_of_one_le hs.le
        rw [h1.deriv_eq, deriv_const]
    rw [h0, abs_zero]
    exact le_max_right _ _

end Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open **half-space** `{c < ℓ}`. -/
def halfSpace (ℓ : E →L[ℝ] ℝ) (c : ℝ) : Opens E :=
  ⟨{x | c < ℓ x}, isOpen_lt (by fun_prop) (by fun_prop)⟩

/-- Membership in the half-space. -/
theorem mem_halfSpace {ℓ : E →L[ℝ] ℝ} {c : ℝ} {x : E} : x ∈ halfSpace ℓ c ↔ c < ℓ x := Iff.rfl

/-- The cutoff functions which vanish near the hyperplane. -/
private def layerCutoff (ℓ : E →L[ℝ] ℝ) (c : ℝ) (n : ℕ) (x : E) : ℝ :=
  Real.smoothTransition ((n + 1 : ℝ) * (ℓ x - c) - 1)

variable {ℓ : E →L[ℝ] ℝ} {c : ℝ}

/-- The cutoff functions are smooth. -/
private theorem contDiff_layerCutoff (n : ℕ) : ContDiff ℝ ∞ (layerCutoff ℓ c n) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (ℓ.contDiff.sub contDiff_const)).sub contDiff_const)

/-- The differential of the cutoff functions. -/
private theorem fderiv_layerCutoff (n : ℕ) (x : E) : fderiv ℝ (layerCutoff ℓ c n) x =
    (deriv Real.smoothTransition ((n + 1 : ℝ) * (ℓ x - c) - 1) * (n + 1 : ℝ)) • ℓ := by
  have h1 : HasFDerivAt (fun x ↦ (n + 1 : ℝ) * (ℓ x - c) - 1) ((n + 1 : ℝ) • ℓ) x :=
    ((ℓ.hasFDerivAt.sub_const c).const_mul _).sub_const 1
  have h3 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((n + 1 : ℝ) * (ℓ x - c) - 1)) ((n + 1 : ℝ) * (ℓ x - c) - 1) :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) _).hasDerivAt
  have h2 : HasFDerivAt (layerCutoff ℓ c n)
      (deriv Real.smoothTransition ((n + 1 : ℝ) * (ℓ x - c) - 1) • ((n + 1 : ℝ) • ℓ)) x :=
    HasDerivAt.comp_hasFDerivAt (f := fun x ↦ (n + 1 : ℝ) * (ℓ x - c) - 1) x h3 h1
  rw [h2.fderiv, smul_smul]

/-- At every point of the half-space the cutoff functions are eventually equal to one near the
point. -/
private theorem eventually_layerCutoff_eq {x : E} (hx : c < ℓ x) : ∀ᶠ n : ℕ in atTop,
    layerCutoff ℓ c n x = 1 ∧ fderiv ℝ (layerCutoff ℓ c n) x = 0 := by
  have h1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * (ℓ x - c)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const (sub_pos.2 hx)
  filter_upwards [h1.eventually_gt_atTop 2] with n hn
  refine ⟨Real.smoothTransition.one_of_one_le (by linarith), ?_⟩
  have h2 : layerCutoff ℓ c n =ᶠ[𝓝 x] fun _ ↦ 1 := by
    have hc : ContinuousAt (fun y ↦ (n + 1 : ℝ) * (ℓ y - c)) x := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds hn)] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith)
  rw [h2.fderiv_eq, fderiv_const_apply]

/-- A `C¹` function with compact support which vanishes on the hyperplane is bounded by a multiple
of the height. -/
private theorem exists_abs_le_height {v : E} (hv : ℓ v = 1) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ x, ℓ x = c → ψ x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |ψ x| ≤ K * |ℓ x - c| := by
  obtain ⟨M, hM⟩ := (hψc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * ‖v‖, by positivity, fun x ↦ ?_⟩
  have h1 : ψ (x - (ℓ x - c) • v) = 0 := hψ0 _ (by simp [hv])
  have h2 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ψ) (C := M)
    (fun y _ ↦ hψ.differentiable (by simp) y) (fun y _ ↦ hM y) (mem_univ (x - (ℓ x - c) • v))
    (mem_univ x)
  rw [h1, sub_zero, sub_sub_cancel, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  linarith

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] {B : Opens E}

/-- **Test functions for a weak identity on a half-space.** If `∫ (Dφ(P) + q φ) = 0` over `B ∩ H`
for all test functions on `B ∩ H`, with integrable `P` and `q`, then the identity holds for every
smooth function `ψ` with compact support that vanishes on the hyperplane and whose support meets the
closed half-space inside `B`. -/
theorem integral_halfSpace_eq_zero {v : E} (hv : ℓ v = 1) {P : E → E} {q : E → ℝ}
    (hP : IntegrableOn P (B ⊓ halfSpace ℓ c : Opens E))
    (hq : IntegrableOn q (B ⊓ halfSpace ℓ c : Opens E))
    (h : ∀ φ : 𝓓((B ⊓ halfSpace ℓ c : Opens E), ℝ),
      ∫ x in (B ⊓ halfSpace ℓ c : Opens E), (fderiv ℝ φ x (P x) + q x * φ x) = 0)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ x, ℓ x = c → ψ x = 0)
    (hψB : ∀ x ∈ tsupport ψ, c ≤ ℓ x → x ∈ B) :
    ∫ x in (B ⊓ halfSpace ℓ c : Opens E), (fderiv ℝ ψ x (P x) + q x * ψ x) = 0 := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_abs_deriv_smoothTransition_le
  obtain ⟨K₂, hK₂, h2⟩ := exists_abs_le_height hv hψ hψc hψ0
  obtain ⟨M₀, hM₀⟩ := hψc.exists_bound_of_continuous hψ.continuous
  obtain ⟨M₁, hM₁⟩ := (hψc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  set χ : ℕ → E → ℝ := layerCutoff ℓ c with hχ
  have hχ1 : ∀ n x, |χ n x| ≤ 1 := fun n x ↦ by
    change |Real.smoothTransition _| ≤ 1
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  -- the products with the cutoff functions are test functions
  have hzero : ∀ (n : ℕ) (x : E), (n + 1 : ℝ) * (ℓ x - c) ≤ 1 → χ n x = 0 := fun n x hx ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hsupp : ∀ n, tsupport (fun x ↦ χ n x * ψ x) ⊆ (B ⊓ halfSpace ℓ c : Opens E) := by
    intro n x hx
    have h3 : x ∈ tsupport (χ n) := tsupport_mul_subset_left hx
    have h4 : x ∈ tsupport ψ := tsupport_mul_subset_right hx
    have h5 : 1 ≤ (n + 1 : ℝ) * (ℓ x - c) := by
      have h6 : IsClosed {y | 1 ≤ (n + 1 : ℝ) * (ℓ y - c)} :=
        isClosed_le (by fun_prop) (by fun_prop)
      refine closure_minimal (fun y hy ↦ ?_) h6 h3
      exact le_of_lt (lt_of_not_ge fun h7 ↦ hy (hzero n y h7))
    have h6 : c < ℓ x := by
      by_contra h7
      have h8 : (n + 1 : ℝ) * (ℓ x - c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    exact ⟨hψB x h4 h6.le, h6⟩
  have hprod : ∀ n, ContDiff ℝ ∞ fun x ↦ χ n x * ψ x := fun n ↦ (contDiff_layerCutoff n).mul hψ
  have hfd : ∀ n x, fderiv ℝ (fun x ↦ χ n x * ψ x) x =
      χ n x • fderiv ℝ ψ x + ψ x • fderiv ℝ (χ n) x := fun n x ↦
    fderiv_fun_mul ((contDiff_layerCutoff n).differentiable (by simp) x)
      (hψ.differentiable (by simp) x)
  have h0 : ∀ n, ∫ x in (B ⊓ halfSpace ℓ c : Opens E),
      ((χ n x • fderiv ℝ ψ x + ψ x • fderiv ℝ (χ n) x) (P x) + q x * (χ n x * ψ x)) = 0 :=
    fun n ↦ by
      rw [← h ⟨fun x ↦ χ n x * ψ x, hprod n, hψc.mul_left, hsupp n⟩]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (P x) + q x * (χ n x * ψ x)) (hfd n x).symm
  -- the bound of the term with the differential of the cutoff function
  have hlay : ∀ n x, ‖ψ x • fderiv ℝ (χ n) x‖ ≤ 2 * K₁ * K₂ * ‖ℓ‖ := fun n x ↦ by
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [hχ, fderiv_layerCutoff, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos hn]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hx : (n + 1 : ℝ) * |ℓ x - c| ≤ 2
    · calc |ψ x| * (|deriv Real.smoothTransition ((n + 1 : ℝ) * (ℓ x - c) - 1)| * (n + 1 : ℝ)) ≤
            K₂ * |ℓ x - c| * (K₁ * (n + 1 : ℝ)) := by
            gcongr
            exacts [h2 x, h1 _]
        _ = K₁ * K₂ * ((n + 1 : ℝ) * |ℓ x - c|) := by ring
        _ ≤ K₁ * K₂ * 2 := by gcongr
        _ = _ := by ring
    · have h3 : deriv Real.smoothTransition ((n + 1 : ℝ) * (ℓ x - c) - 1) = 0 := by
        rw [not_le] at hx
        rcases le_total 0 (ℓ x - c) with h4 | h4
        · rw [abs_of_nonneg h4] at hx
          have h5 : Real.smoothTransition =ᶠ[𝓝 ((n + 1 : ℝ) * (ℓ x - c) - 1)] fun _ ↦ 1 := by
            filter_upwards [Ioi_mem_nhds (by linarith : 1 < (n + 1 : ℝ) * (ℓ x - c) - 1)]
              with s hs using Real.smoothTransition.one_of_one_le hs.le
          rw [h5.deriv_eq, deriv_const]
        · have h5 : Real.smoothTransition =ᶠ[𝓝 ((n + 1 : ℝ) * (ℓ x - c) - 1)] fun _ ↦ 0 := by
            have h6 : (n + 1 : ℝ) * (ℓ x - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn.le h4
            filter_upwards [Iio_mem_nhds (by linarith : (n + 1 : ℝ) * (ℓ x - c) - 1 < 0)]
              with s hs using Real.smoothTransition.zero_of_nonpos hs.le
          rw [h5.deriv_eq, deriv_const]
      rw [h3, abs_zero, zero_mul, mul_zero]
      positivity
  -- the passage to the limit
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (fun x ↦ (M₁ + 2 * K₁ * K₂ * ‖ℓ‖) * ‖P x‖ + M₀ * ‖q x‖) (fun n ↦ ?_)
    ((hP.norm.const_mul _).add (hq.norm.const_mul _)) (fun n ↦ .of_forall fun x ↦ ?_) ?_)
    (tendsto_const_nhds.congr fun n ↦ (h0 n).symm)
  · have hc1 : Continuous fun x ↦ χ n x • fderiv ℝ ψ x + ψ x • fderiv ℝ (χ n) x :=
      ((contDiff_layerCutoff n).continuous.smul (hψ.continuous_fderiv (by simp))).add
        (hψ.continuous.smul ((contDiff_layerCutoff n).continuous_fderiv (by simp)))
    have hc2 : Continuous fun x ↦ χ n x * ψ x := (hprod n).continuous
    exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      hc1.aestronglyMeasurable hP.aestronglyMeasurable).add
      (hq.aestronglyMeasurable.mul hc2.aestronglyMeasurable)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ (hlay n x)))
          (norm_nonneg _))
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 n x)).trans (hM₁ x)
    · rw [norm_mul, mul_comm, norm_mul, Real.norm_eq_abs (χ n x)]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) (hχ1 n x)).trans
        (hM₀ x)) (norm_nonneg _)
  · refine (ae_restrict_iff' (B ⊓ halfSpace ℓ c : Opens E).isOpen.measurableSet).2
      (.of_forall fun x hx ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_layerCutoff_eq (ℓ := ℓ) (c := c) hx.2] with n hn
    simp [hχ, hn.1, hn.2]

/-- **Integration by parts for functions with zero trace.** If the extension by zero of `u` from `H`
has the weak differential `Du`, extended by zero, on `B`, then
`∫ u Dη(e) = −∫ η Du(e)` over `B ∩ H` for every smooth `η` with compact support whose support meets
the closed half-space inside `B`. -/
theorem integral_halfSpace_by_parts {u : E → ℝ} {Du : E → E →L[ℝ] ℝ}
    (hu : HasWeakFDeriv volume B ((halfSpace ℓ c : Set E).indicator u)
      ((halfSpace ℓ c : Set E).indicator Du)) {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηB : ∀ x ∈ tsupport η, c ≤ ℓ x → x ∈ B) (e : E) :
    ∫ x in (B ⊓ halfSpace ℓ c : Opens E), fderiv ℝ η x e * u x =
      -∫ x in (B ⊓ halfSpace ℓ c : Opens E), η x * Du x e := by
  -- a cutoff function which is one near the part of the support in the closed half-space
  have hKc : IsCompact (tsupport η ∩ {x | c ≤ ℓ x}) :=
    hηc.isCompact.inter_right (isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨ζ, hζ, hζc, hζB, hζ1⟩ : ∃ ζ : E → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ B ∧ ∀ᶠ x in 𝓝ˢ (tsupport η ∩ {x | c ≤ ℓ x}), ζ x = 1 := by
    obtain ⟨K₁, hK₁, h1, h1B⟩ := exists_compact_between hKc B.isOpen fun x hx ↦ hηB x hx.1 hx.2
    obtain ⟨K₂, hK₂, h2, h2B⟩ := exists_compact_between hK₁ B.isOpen h1B
    obtain ⟨ζ, hζ, -, hζs, hζ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (isOpen_interior (s := K₂)) hK₁.isClosed h2
    have h3 : tsupport ζ ⊆ K₂ := closure_minimal (hζs.trans_subset interior_subset) hK₂.isClosed
    refine ⟨ζ, hζ, hK₂.of_isClosed_subset (isClosed_tsupport ζ) h3, h3.trans h2B, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 h1)
      fun x hx ↦ (hζ1 x).1 (interior_subset hx)
  have hloc : ∀ x, c < ℓ x → (fun y ↦ ζ y * η y) =ᶠ[𝓝 x] η := fun x hx ↦ by
    by_cases hxη : x ∈ tsupport η
    · filter_upwards [(eventually_nhdsSet_iff_forall.1 hζ1) x ⟨hxη, hx.le⟩] with y hy
      rw [hy, one_mul]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxη] with y hy
      rw [hy, Pi.zero_apply, mul_zero]
  have hm : MeasurableSet (halfSpace ℓ c : Set E) := (halfSpace ℓ c).isOpen.measurableSet
  have hset : ((B ⊓ halfSpace ℓ c : Opens E) : Set E) = (B : Set E) ∩ halfSpace ℓ c := rfl
  have key := (hu.2 e).setIntegral_fderiv_smul_eq ⟨fun x ↦ ζ x * η x, hζ.mul hη, hζc.mul_right,
    tsupport_mul_subset_left.trans hζB⟩
  rw [hset, ← setIntegral_indicator hm, ← setIntegral_indicator hm]
  convert key using 2
  · funext x
    by_cases hx : x ∈ (halfSpace ℓ c : Set E)
    · rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul]
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L e * u x) (hloc x hx).fderiv_eq.symm
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ (halfSpace ℓ c : Set E)
    · simp only [indicator_of_mem hx, smul_eq_mul]
      exact congrArg (fun t : ℝ ↦ t * Du x e) (hloc x hx).eq_of_nhds.symm
    · simp [indicator_of_notMem hx]

end EllipticRegularity
