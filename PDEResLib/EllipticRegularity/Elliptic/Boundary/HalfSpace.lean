import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Equation.SingleIntegral
import PDEResLib.EllipticRegularity.Elliptic.Schauder.WeakDivergence
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Extension.HigherReflection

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
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |deriv Real.smoothTransition t| ≤ K :=
  let ⟨K, hK⟩ := PDEResLib.exists_abs_deriv_smoothTransition_le
  ⟨K, (abs_nonneg _).trans (hK 0), hK⟩

end Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open **half-space** `{c < ℓ}`. -/
def halfSpace (ℓ : E →L[ℝ] ℝ) (c : ℝ) : Opens E :=
  ⟨{x | c < ℓ x}, isOpen_lt (by fun_prop) (by fun_prop)⟩

/-- Membership in the half-space. -/
theorem mem_halfSpace {ℓ : E →L[ℝ] ℝ} {c : ℝ} {x : E} : x ∈ halfSpace ℓ c ↔ c < ℓ x := Iff.rfl



variable {ℓ : E →L[ℝ] ℝ} {c : ℝ}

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
  set U := B ⊓ halfSpace ℓ c
  have hℓ : ∀ x, ℓ (x - c • v) = ℓ x - c := fun x ↦ by simp [hv]
  set χ : ℕ → E → ℝ := fun n x ↦ halfSpaceCutoff ℓ (n + 1) (x - c • v) with hχ
  set d : ℕ → E → ℝ := fun n x ↦ deriv Real.smoothTransition ((n + 1 : ℕ) * (ℓ x - c) - 1)
  have hχs : ∀ n, ContDiff ℝ ∞ (χ n) := fun n ↦
    (contDiff_halfSpaceCutoff _).comp (contDiff_id.sub contDiff_const)
  -- the products with the cutoff functions are test functions
  have hsupp : ∀ n, tsupport (fun x ↦ ψ x * χ n x) ⊆ U := fun n x hx ↦ by
    have h1 : 1 ≤ ((n + 1 : ℕ) : ℝ) * ℓ (x - c • v) := tsupport_halfSpaceCutoff_subset (n + 1)
      (tsupport_comp_subset_preimage _ (by fun_prop : Continuous fun x ↦ x - c • v)
        (tsupport_mul_subset_right hx))
    rw [hℓ] at h1
    have h2 := sub_pos.1 (pos_of_mul_pos_right (zero_lt_one.trans_le h1) (Nat.cast_nonneg _))
    exact ⟨hψB x (tsupport_mul_subset_left hx) h2.le, h2⟩
  have hexp : ∀ n x, fderiv ℝ (fun x ↦ ψ x * χ n x) x (P x) + q x * (ψ x * χ n x) =
      χ n x * (fderiv ℝ ψ x (P x) + q x * ψ x) + d n x * ((n + 1 : ℕ) * ψ x) * ℓ (P x) :=
    fun n x ↦ by
      rw [fderiv_fun_mul (hψ.differentiable (by simp) x) ((hχs n).differentiable (by simp) x), hχ,
        fderiv_comp_sub, add_apply, smul_apply, smul_apply, fderiv_halfSpaceCutoff_apply, hℓ,
        smul_eq_mul, smul_eq_mul]
      ring
  -- the terms with the differential of the cutoff functions are bounded
  obtain ⟨L, hL⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc (by simp)
  obtain ⟨M, hM⟩ := exists_abs_deriv_smoothTransition_mul_le hv
    (hL.comp (isometry_add_right (c • v)).lipschitzWith) fun x hx ↦ hψ0 _ (by simp [hx, hv])
  have hM' : ∀ n, ∀ x ∈ U, |d n x * ((n + 1 : ℕ) * ψ x)| ≤ M := fun n x hx ↦ by
    simpa [hℓ, d] using hM (n + 1) (x - c • v) (by rw [hℓ]; exact sub_pos.2 hx.2)
  have hi := integrableOn_pairing hP hq hψ hψc
  have hU := U.isOpen.measurableSet
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (fun x ↦ ‖fderiv ℝ ψ x (P x) + q x * ψ x‖ + M * ‖ℓ (P x)‖)
    (fun n ↦ (integrableOn_pairing hP hq (hψ.mul (hχs n)) hψc.mul_right).aestronglyMeasurable)
    (hi.norm.add ((ℓ.integrable_comp hP).norm.const_mul _))
    (fun n ↦ ae_restrict_of_forall_mem hU fun x hx ↦ ?_)
    (ae_restrict_of_forall_mem hU fun x hx ↦ tendsto_const_nhds.congr' ?_))
    (tendsto_const_nhds.congr fun n ↦ (h ⟨_, hψ.mul (hχs n), hψc.mul_right, hsupp n⟩).symm)
  · rw [hexp]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_of_le_one_left (norm_nonneg _) (abs_halfSpaceCutoff_le_one _ _)
    · exact mul_le_mul_of_nonneg_right (hM' n x hx) (norm_nonneg _)
  · have ht : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (ℓ x - c)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const (sub_pos.2 hx.2)
    filter_upwards [ht.eventually_gt_atTop 2] with n hn
    have h1 : χ n x = 1 := halfSpaceCutoff_eq_one (by rw [hℓ]; exact hn.le)
    have h2 : d n x = 0 := deriv_smoothTransition_eq_zero (.inr (by linarith))
    rw [hexp, h1, h2, zero_mul, zero_mul, add_zero, one_mul]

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
  obtain ⟨K, hK, h1, hKB⟩ := exists_compact_between
    (hηc.isCompact.inter_right (isClosed_le continuous_const ℓ.continuous)) B.isOpen
    fun x hx ↦ hηB x hx.1 hx.2
  obtain ⟨ζ, hζ, hζc, hζB, hζ1⟩ := exists_contDiff_eqOn_one_tsupport_subset hK B.isOpen hKB
  have hloc : ∀ x, c < ℓ x → (fun y ↦ ζ y * η y) =ᶠ[𝓝 x] η := fun x hx ↦ by
    by_cases hxη : x ∈ tsupport η
    · filter_upwards [isOpen_interior.mem_nhds (h1 ⟨hxη, hx.le⟩)] with y hy
      rw [hζ1 (interior_subset hy), Pi.one_apply, one_mul]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxη] with y hy
      rw [hy, Pi.zero_apply, mul_zero]
  have hm : MeasurableSet (halfSpace ℓ c : Set E) := (halfSpace ℓ c).isOpen.measurableSet
  have key := (hu.2 e).setIntegral_fderiv_smul_eq ⟨fun x ↦ ζ x * η x, hζ.mul hη, hζc.mul_right,
    tsupport_mul_subset_left.trans hζB⟩
  rw [Opens.coe_inf, ← setIntegral_indicator hm, ← setIntegral_indicator hm]
  convert key using 2
  · funext x
    by_cases hx : x ∈ (halfSpace ℓ c : Set E)
    · rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul]
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L e * u x) (hloc x hx).fderiv_eq.symm
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
  · congr 1 with x
    by_cases hx : x ∈ (halfSpace ℓ c : Set E)
    · simp only [indicator_of_mem hx, smul_eq_mul]
      exact congrArg (fun t : ℝ ↦ t * Du x e) (hloc x hx).eq_of_nhds.symm
    · simp [indicator_of_notMem hx]

end EllipticRegularity
