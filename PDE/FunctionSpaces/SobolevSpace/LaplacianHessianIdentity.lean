import PDE.FunctionSpaces.SobolevSpace.BoundedDomainSmoothElements

/-!
# `∫|Δu|² = Σᵢⱼ ∫|∂ᵢⱼu|²` on `H²₀(Ω)`

For a test function `φ ∈ C_c^∞(Ω)`, two integrations by parts give
`∫ φ_{ii} φ_{jj} = −∫ φ_i φ_{ijj} = ∫ φ_{ij} φ_{ij}`, hence `∫ (Δφ)² = Σᵢⱼ ∫ φ_{ij}²`. Both sides are
continuous in the `H²` norm, so the identity extends to the closure `H²₀(Ω) = W₀^{2,2}(Ω)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The multi-index `(i, j)` as a map `Fin 2 → Fin d`. -/
def pair (i j : Fin d) : Fin 2 → Fin d := ![i, j]

/-- The second weak derivative `∂ᵢⱼ u ∈ L²(Ω)` of `u ∈ H²(Ω)`. -/
noncomputable def hess (u : WkpU d 2 2 U hU) (i j : Fin d) : Lp ℝ 2 (μU d U) :=
  WkpU.derivtoLp u 2 le_rfl (pair i j)

/-- The weak Laplacian `Δu = Σᵢ ∂ᵢᵢu ∈ L²(Ω)`. -/
noncomputable def weakLaplacian (u : WkpU d 2 2 U hU) : Lp ℝ 2 (μU d U) := ∑ i, hess u i i

set_option maxHeartbeats 1600000 in
/-- **Integration by parts for test functions**: `∫ φ_{ii} φ_{jj} = ∫ φ_{ij}²`. -/
theorem integral_iterated_ii_jj {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) (i j : Fin d) :
    ∫ x, iteratedFDeriv ℝ 2 φ x (unitSeq (pair i i)) * iteratedFDeriv ℝ 2 φ x (unitSeq (pair j j)) =
      ∫ x, iteratedFDeriv ℝ 2 φ x (unitSeq (pair i j)) ^ 2 := by
  obtain ⟨hφc, hφU, hφs⟩ := id hφ
  -- Helper for omega-level inequality proofs
  have hω_le : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast le_top
  have hle2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hle1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  -- Abbreviations for basis vectors
  set ei : Fin d → ℝ := Pi.single i 1
  set ej : Fin d → ℝ := Pi.single j 1
  -- Partial derivatives
  set φ_i : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ φ x ei with hφ_i_def
  set φ_j : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ φ x ej with hφ_j_def
  set φ_ij : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ φ_j x ei with hφ_ij_def
  -- Smoothness (omega level)
  have hφ_i_s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ_i :=
    (hφs.fderiv_right hω_le).clm_apply contDiff_const
  have hφ_j_s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ_j :=
    (hφs.fderiv_right hω_le).clm_apply contDiff_const
  have hφ_ij_s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ_ij :=
    (hφ_j_s.fderiv_right hω_le).clm_apply contDiff_const
  -- ContDiff at finite levels (for IBP and Schwarz)
  have hφ_2 : ContDiff ℝ 2 φ := hφs.of_le hle2
  have hφ_j_2 : ContDiff ℝ 2 φ_j := hφ_j_s.of_le hle2
  have hφ_i_1 : ContDiff ℝ 1 φ_i := hφ_i_s.of_le hle1
  have hφ_ij_1 : ContDiff ℝ 1 φ_ij := hφ_ij_s.of_le hle1
  -- Compact support
  have hφ_i_c : HasCompactSupport φ_i := hasCompactSupport_dirDeriv hφc ei
  have hφ_j_c : HasCompactSupport φ_j := hasCompactSupport_dirDeriv hφc ej
  have hφ_ij_c : HasCompactSupport φ_ij := hasCompactSupport_dirDeriv hφ_j_c ei
  -- ContDiffOn ℝ 1 for IBP g-argument (use univ since all functions are globally smooth)
  have hφ_jj_co1 : ContDiffOn ℝ 1 (fun x => fderiv ℝ φ_j x ej) Set.univ :=
    (contDiff_dirDeriv (hφ_j_s.of_le hle2) ej).contDiffOn
  have hφ_i_co1 : ContDiffOn ℝ 1 φ_i Set.univ := hφ_i_1.contDiffOn
  -- Rewrite iteratedFDeriv ℝ 2 in terms of fderiv
  -- iteratedFDeriv ℝ 2 φ x (unitSeq (pair a b)) = fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single b 1)) x (Pi.single a 1)
  simp_rw [iteratedFDeriv_succ_apply_right' hφs 1, iteratedFDeriv_one_apply]
  -- Simplify unitSeq/pair evaluations
  simp only [unitSeq, pair, Fin.init, Fin.last, sq]
  -- Goal: ∫ x, fderiv ℝ φ_i x ei * fderiv ℝ φ_j x ej = ∫ x, φ_ij x * φ_ij x
  -- Step 1: IBP: ∫ (∂_j∂_j φ) · fderiv(φ_i) · ei = −∫ fderiv(∂_j∂_j φ) · ei · φ_i
  have ibp1 : ∫ x, (fun y => fderiv ℝ φ_j y ej) x * fderiv ℝ φ_i x ei =
      - ∫ x, fderiv ℝ (fun y => fderiv ℝ φ_j y ej) x ei * φ_i x :=
    integral_mul_dirDeriv_eq_neg isOpen_univ hφ_jj_co1 hφ_i_1 hφ_i_c
      (Set.subset_univ _) ei
  -- Step 2: Schwarz on φ_j: ∂_i(∂_j(∂_j φ)) = ∂_j(∂_i(∂_j φ)) = ∂_j(φ_ij)
  have schwarz1 : ∀ x, fderiv ℝ (fun y => fderiv ℝ φ_j y ej) x ei =
      fderiv ℝ (fun y => fderiv ℝ φ_j y ei) x ej :=
    fun x => dirDeriv2_comm hφ_j_2 ej ei x
  -- Step 3: IBP: ∫ φ_i · fderiv(φ_ij) · ej = −∫ fderiv(φ_i) · ej · φ_ij
  have ibp2 : ∫ x, φ_i x * fderiv ℝ φ_ij x ej =
      - ∫ x, fderiv ℝ φ_i x ej * φ_ij x :=
    integral_mul_dirDeriv_eq_neg isOpen_univ hφ_i_co1 hφ_ij_1 hφ_ij_c
      (Set.subset_univ _) ej
  -- Step 4: Schwarz on φ: ∂_j(∂_i φ) = ∂_i(∂_j φ) = φ_ij
  have schwarz2 : ∀ x, fderiv ℝ φ_i x ej = φ_ij x :=
    fun x => dirDeriv2_comm hφ_2 ei ej x
  -- Combine the four steps
  calc ∫ x, fderiv ℝ φ_i x ei * fderiv ℝ φ_j x ej
      = ∫ x, fderiv ℝ φ_j x ej * fderiv ℝ φ_i x ei := by
        congr 1; ext x; ring
    _ = - ∫ x, fderiv ℝ (fun y => fderiv ℝ φ_j y ej) x ei * φ_i x := ibp1
    _ = - ∫ x, fderiv ℝ φ_ij x ej * φ_i x := by
        congr 2; ext x; rw [schwarz1 x]
    _ = - ∫ x, φ_i x * fderiv ℝ φ_ij x ej := by
        congr 2; ext x; ring
    _ = - (- ∫ x, fderiv ℝ φ_i x ej * φ_ij x) := by rw [ibp2]
    _ = ∫ x, fderiv ℝ φ_i x ej * φ_ij x := neg_neg _
    _ = ∫ x, φ_ij x * φ_ij x := by
        congr 1; ext x; rw [schwarz2 x]

-- ===== Infrastructure for identifying weak and classical second derivatives =====

set_option maxHeartbeats 1600000 in
/-- Self-adjointness of the order-2 derivative on test functions:
`∫ φ · ∂²ψ/∂s = ∫ ∂²φ/∂s · ψ` (two IBPs + Schwarz). -/
private lemma integral_mul_iteratedFDeriv2_comm {φ ψ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (hψ : ψ ∈ Cc_inftyU d U) (s : Fin 2 → Fin d) :
    ∫ x, φ x * iteratedFDeriv ℝ 2 ψ x (unitSeq s) =
    ∫ x, iteratedFDeriv ℝ 2 φ x (unitSeq s) * ψ x := by
  obtain ⟨hφc, _, hφs⟩ := id hφ
  obtain ⟨hψc, _, hψs⟩ := id hψ
  have hω : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  set i := s 0; set j := s 1
  set ei : Fin d → ℝ := Pi.single i 1; set ej : Fin d → ℝ := Pi.single j 1
  have hψ_j : ContDiff ℝ 1 (fun y => fderiv ℝ ψ y ej) :=
    ((hψs.fderiv_right hω).clm_apply contDiff_const).of_le h1
  have hφ_i : ContDiff ℝ 1 (fun y => fderiv ℝ φ y ei) :=
    ((hφs.fderiv_right hω).clm_apply contDiff_const).of_le h1
  -- Reduce iteratedFDeriv 2 to directional derivatives
  simp_rw [iteratedFDeriv_succ_apply_right' hψs 1, iteratedFDeriv_succ_apply_right' hφs 1,
           iteratedFDeriv_one_apply, unitSeq, Fin.init, Fin.last]
  -- IBP 1: ∫ g · fderiv(φ) eᵢ = −∫ fderiv(g) eᵢ · φ with g = ∂_j ψ, test = φ
  have ibp1 : ∫ x, (fun y => fderiv ℝ ψ y ej) x * fderiv ℝ φ x ei =
      -∫ x, fderiv ℝ (fun y => fderiv ℝ ψ y ej) x ei * φ x :=
    integral_mul_dirDeriv_eq_neg isOpen_univ hψ_j.contDiffOn (hφs.of_le h1) hφc
      (Set.subset_univ _) ei
  -- IBP 2: ∫ g · fderiv(ψ) eⱼ = −∫ fderiv(g) eⱼ · ψ with g = ∂_i φ, test = ψ
  have ibp2 : ∫ x, (fun y => fderiv ℝ φ y ei) x * fderiv ℝ ψ x ej =
      -∫ x, fderiv ℝ (fun y => fderiv ℝ φ y ei) x ej * ψ x :=
    integral_mul_dirDeriv_eq_neg isOpen_univ hφ_i.contDiffOn (hψs.of_le h1) hψc
      (Set.subset_univ _) ej
  -- Schwarz on φ: ∂_j(∂_i φ) = ∂_i(∂_j φ)
  have schwarz : ∀ x, fderiv ℝ (fun y => fderiv ℝ φ y ei) x ej =
      fderiv ℝ (fun y => fderiv ℝ φ y ej) x ei :=
    fun x => dirDeriv2_comm (hφs.of_le h2) ei ej x
  calc ∫ x, φ x * fderiv ℝ (fun y => fderiv ℝ ψ y ej) x ei
      = ∫ x, fderiv ℝ (fun y => fderiv ℝ ψ y ej) x ei * φ x := by congr 1; ext x; ring
    _ = -(∫ x, (fun y => fderiv ℝ ψ y ej) x * fderiv ℝ φ x ei) := by rw [ibp1]; ring
    _ = -(∫ x, (fun y => fderiv ℝ φ y ei) x * fderiv ℝ ψ x ej) := by congr 2; ext x; ring
    _ = -(-(∫ x, fderiv ℝ (fun y => fderiv ℝ φ y ei) x ej * ψ x)) := by rw [ibp2]
    _ = ∫ x, fderiv ℝ (fun y => fderiv ℝ φ y ei) x ej * ψ x := neg_neg _
    _ = ∫ x, fderiv ℝ (fun y => fderiv ℝ φ y ej) x ei * ψ x := by
        congr 1; ext x; rw [schwarz]

-- For a test function, the classical second derivative satisfies the order-2 weak derivative
-- IBP identity.
set_option maxHeartbeats 800000 in
private lemma isWeakMultiDerivU_two_of_Cc (hU : IsOpen U) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (s : Fin 2 → Fin d) :
    IsWeakMultiDerivU U s
      ⟨AEEqFun.mk φ hφ.2.2.continuous.aestronglyMeasurable, fun C hC hCU =>
        (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
          (AEEqFun.coeFn_mk φ _))).mpr
        (memLp_one_iff_integrable.mpr (hφ.2.2.continuous.continuousOn.integrableOn_compact hC))⟩
      ⟨AEEqFun.mk (fun x => iteratedFDeriv ℝ 2 φ x (unitSeq s))
        (((FderivCcinfty s hφ).2.2.continuous).aestronglyMeasurable), fun C hC hCU =>
        (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
          (AEEqFun.coeFn_mk _ _))).mpr
        (memLp_one_iff_integrable.mpr (((FderivCcinfty s hφ).2.2.continuous).continuousOn.integrableOn_compact hC))⟩ := by
  intro ψ hψ
  simp only [show (-1 : ℝ) ^ (2 : ℕ) = 1 from by norm_num, one_smul]
  -- Reduce to volume integrals
  have f_ae : ((AEEqFun.mk φ hφ.2.2.continuous.aestronglyMeasurable :
    (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ :=
    AEEqFun.coeFn_mk φ _
  have Df_ae : ((AEEqFun.mk (fun x => iteratedFDeriv ℝ 2 φ x (unitSeq s))
    ((FderivCcinfty s hφ).2.2.continuous.aestronglyMeasurable) :
    (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
    fun x => iteratedFDeriv ℝ 2 φ x (unitSeq s) :=
    AEEqFun.coeFn_mk _ _
  -- LHS: replace AEEqFun.mk coercion with φ, convert to volume, mul form
  have lhs_eq : ∫ x, (AEEqFun.mk φ hφ.2.2.continuous.aestronglyMeasurable :
      (Fin d → ℝ) →ₘ[μU d U] ℝ) x • (iteratedFDeriv ℝ 2 ψ x) (unitSeq s) ∂ μU d U
    = ∫ x, φ x * (iteratedFDeriv ℝ 2 ψ x) (unitSeq s) := by
    have h1 : ∫ x, (AEEqFun.mk φ hφ.2.2.continuous.aestronglyMeasurable :
        (Fin d → ℝ) →ₘ[μU d U] ℝ) x • (iteratedFDeriv ℝ 2 ψ x) (unitSeq s) ∂ μU d U =
      ∫ x, φ x • (iteratedFDeriv ℝ 2 ψ x) (unitSeq s) ∂ μU d U :=
      integral_congr_ae (f_ae.mono fun x hx => by simp only [hx])
    rw [h1, integral_muU_eq_volume_of_Cc hU hφ _]; simp_rw [smul_eq_mul]
  -- RHS: replace AEEqFun.mk coercion with classical derivative, convert to volume, mul form
  have rhs_eq : ∫ x, ψ x • (AEEqFun.mk (fun x => iteratedFDeriv ℝ 2 φ x (unitSeq s))
      ((FderivCcinfty s hφ).2.2.continuous.aestronglyMeasurable) :
      (Fin d → ℝ) →ₘ[μU d U] ℝ) x ∂ μU d U
    = ∫ x, ψ x * (iteratedFDeriv ℝ 2 φ x (unitSeq s)) := by
    have h1 : ∫ x, ψ x • (AEEqFun.mk (fun x => iteratedFDeriv ℝ 2 φ x (unitSeq s))
        ((FderivCcinfty s hφ).2.2.continuous.aestronglyMeasurable) :
        (Fin d → ℝ) →ₘ[μU d U] ℝ) x ∂ μU d U =
      ∫ x, ψ x • (iteratedFDeriv ℝ 2 φ x (unitSeq s)) ∂ μU d U :=
      integral_congr_ae (Df_ae.mono fun x hx => by simp only [hx])
    rw [h1, integral_muU_eq_volume_of_Cc hU hψ _]; simp_rw [smul_eq_mul]
  rw [lhs_eq, rhs_eq, integral_mul_iteratedFDeriv2_comm hφ hψ s]
  congr 1; ext x; ring

/-- For `u ∈ baseSet` with representative `φ`, the weak second derivative of `u` equals the
classical second derivative of `φ` a.e. on `U`. -/
private lemma weakDeriv_two_ae_eq_classical (hU : IsOpen U) {u : WkpU d 2 2 U hU}
    {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) (hrep : ⇑u =ᵐ[μU d U] φ)
    (s : Fin 2 → Fin d) :
    (WkpU.weakDeriv u 2 le_rfl s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => iteratedFDeriv ℝ 2 φ x (unitSeq s) := by
  -- The Lp_locU class whose coercion is φ
  set f_loc : Lp_locU d 1 U :=
    ⟨AEEqFun.mk φ hφ.2.2.continuous.aestronglyMeasurable, fun C hC hCU =>
      (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
        (AEEqFun.coeFn_mk φ _))).mpr
      (memLp_one_iff_integrable.mpr (hφ.2.2.continuous.continuousOn.integrableOn_compact hC))⟩
  -- The Lp_locU class whose coercion is the classical derivative
  set Df_loc : Lp_locU d 1 U :=
    ⟨AEEqFun.mk (fun x => iteratedFDeriv ℝ 2 φ x (unitSeq s))
      ((FderivCcinfty s hφ).2.2.continuous.aestronglyMeasurable), fun C hC hCU =>
      (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
        (AEEqFun.coeFn_mk _ _))).mpr
      (memLp_one_iff_integrable.mpr
        ((FderivCcinfty s hφ).2.2.continuous.continuousOn.integrableOn_compact hC))⟩
  -- f_loc and u.val are a.e. equal
  have hf_eq : (f_loc : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] (u.val : (Fin d → ℝ) → ℝ) := by
    exact (AEEqFun.coeFn_mk φ _).trans hrep.symm
  -- The classical derivative is a valid order-2 weak derivative of f_loc
  have hDf : IsWeakMultiDerivU U s f_loc Df_loc :=
    isWeakMultiDerivU_two_of_Cc hU hφ s
  -- Therefore it's also a valid order-2 weak derivative of u.val (by a.e. equality)
  have hDf_u : IsWeakMultiDerivU U s u.val Df_loc := by
    intro ψ hψ
    have h1 := hDf ψ hψ
    have h2 : ∫ x, (u.val : (Fin d → ℝ) → ℝ) x •
        (iteratedFDeriv ℝ 2 ψ x) (unitSeq s) ∂ μU d U =
      ∫ x, (f_loc : (Fin d → ℝ) → ℝ) x •
        (iteratedFDeriv ℝ 2 ψ x) (unitSeq s) ∂ μU d U :=
      integral_congr_ae (hf_eq.symm.mono fun x hx => by simp only [hx])
    rw [h2]; exact h1
  -- By uniqueness, the canonical weak derivative agrees a.e. with Df_loc
  have huniq := WeakmultiderivU_unique hU s u.val
    (WkpU.hasWeakDeriv u 2 le_rfl s) Df_loc hDf_u
  -- Chain: weakDeriv =ᵃᵉ Df_loc =ᵃᵉ classical
  exact huniq.trans (AEEqFun.coeFn_mk _ _)

/-- Convert `‖f‖² = ∫ f(x)² dμ` for `f : Lp ℝ 2 μ`. -/
private lemma norm_sq_eq_integral {μ : Measure (Fin d → ℝ)} {f : Lp ℝ 2 μ} :
    ‖f‖ ^ 2 = ∫ x, (f : (Fin d → ℝ) → ℝ) x * (f : (Fin d → ℝ) → ℝ) x ∂ μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [Real.inner_apply]

/-- For μU integrals, convert to volume when the integrand's support lies in U. -/
private lemma integral_muU_eq_vol_of_support_subset {f : (Fin d → ℝ) → ℝ}
    (hU : IsOpen U) (hf : tsupport f ⊆ U) :
    ∫ x, f x ∂ μU d U = ∫ x, f x := by
  rw [μU, ← MeasureTheory.integral_indicator hU.measurableSet]
  exact MeasureTheory.integral_congr_ae (ae_of_all _ fun x => by
    by_cases hx : x ∈ U
    · simp [Set.indicator_of_mem hx]
    · have : f x = 0 := by
        by_contra h; exact hx (hf (subset_tsupport f h))
      simp [Set.indicator_of_notMem hx, this])

-- ===== The main baseSet and closure proofs =====

set_option maxHeartbeats 3200000 in
/-- The identity for elements of `H²(Ω)` with a `C_c^∞` representative. -/
theorem norm_weakLaplacian_sq_of_baseSet {u : WkpU d 2 2 U hU}
    (hu : u ∈ WkpU0.baseSet d 2 2 U hU) :
    ‖weakLaplacian u‖ ^ 2 = ∑ i, ∑ j, ‖hess u i j‖ ^ 2 := by
  obtain ⟨φ, hφ_mem, hφ_ae⟩ := hu
  -- Weak second derivatives equal classical ones a.e.
  have hwd : ∀ (s : Fin 2 → Fin d), (WkpU.weakDeriv u 2 le_rfl s : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x => iteratedFDeriv ℝ 2 φ x (unitSeq s) :=
    weakDeriv_two_ae_eq_classical hU hφ_mem hφ_ae
  -- derivtoLp (which underlies hess) agrees a.e. with the classical derivative
  have hhess_ae : ∀ i j : Fin d,
      (hess u i j : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
        fun x => iteratedFDeriv ℝ 2 φ x (unitSeq (pair i j)) :=
    fun i j => ((WkpU.weakDeriv_memLp u 2 le_rfl (pair i j)).coeFn_toLp).trans (hwd (pair i j))
  -- Support facts for converting between μU and volume integrals
  have hsupp : ∀ (s : Fin 2 → Fin d),
      tsupport (fun x => iteratedFDeriv ℝ 2 φ x (unitSeq s)) ⊆ U :=
    fun s => (FderivCcinfty s hφ_mem).2.1
  have hsupp_prod : ∀ i j a b : Fin d,
      tsupport (fun x => iteratedFDeriv ℝ 2 φ x (unitSeq (pair i j)) *
        iteratedFDeriv ℝ 2 φ x (unitSeq (pair a b))) ⊆ U := fun i j a b =>
    (closure_mono (Function.support_mul_subset_left _ _)).trans (hsupp (pair i j))
  -- Express each ‖hess u i j‖² as an integral of the classical derivative
  have hnorm_hess : ∀ i j : Fin d,
      ‖hess u i j‖ ^ 2 =
        ∫ x, iteratedFDeriv ℝ 2 φ x (unitSeq (pair i j)) *
          iteratedFDeriv ℝ 2 φ x (unitSeq (pair i j)) := by
    intro i j
    rw [norm_sq_eq_integral]
    calc ∫ x, (hess u i j : (Fin d → ℝ) → ℝ) x * (hess u i j : (Fin d → ℝ) → ℝ) x ∂ μU d U
        = ∫ x, iteratedFDeriv ℝ 2 φ x (unitSeq (pair i j)) *
            iteratedFDeriv ℝ 2 φ x (unitSeq (pair i j)) ∂ μU d U := by
          exact integral_congr_ae ((hhess_ae i j).mul (hhess_ae i j))
      _ = ∫ x, iteratedFDeriv ℝ 2 φ x (unitSeq (pair i j)) *
            iteratedFDeriv ℝ 2 φ x (unitSeq (pair i j)) :=
          integral_muU_eq_vol_of_support_subset hU (hsupp_prod i j i j)
  -- Express ‖weakLaplacian u‖² via the inner product expansion
  -- weakLaplacian u = ∑ᵢ hess u i i, so ‖weakLaplacian u‖² = ∑ᵢⱼ ⟪hess u i i, hess u j j⟫
  have hlap_norm : ‖weakLaplacian u‖ ^ 2 =
      ∑ i, ∑ j, ∫ x, iteratedFDeriv ℝ 2 φ x (unitSeq (pair i i)) *
        iteratedFDeriv ℝ 2 φ x (unitSeq (pair j j)) := by
    have hlap : ‖weakLaplacian u‖ ^ 2 = @inner ℝ _ _ (weakLaplacian u) (weakLaplacian u) := by
      rw [real_inner_self_eq_norm_sq]
    rw [hlap, weakLaplacian, sum_inner]
    simp_rw [inner_sum, L2.inner_def, Real.inner_apply]
    congr 1; ext i; congr 1; ext j
    calc ∫ x, (hess u i i : (Fin d → ℝ) → ℝ) x * (hess u j j : (Fin d → ℝ) → ℝ) x ∂ μU d U
        = ∫ x, iteratedFDeriv ℝ 2 φ x (unitSeq (pair i i)) *
            iteratedFDeriv ℝ 2 φ x (unitSeq (pair j j)) ∂ μU d U := by
          refine integral_congr_ae (((hhess_ae i i).mul (hhess_ae j j)).mono fun x hx => hx)
      _ = ∫ x, iteratedFDeriv ℝ 2 φ x (unitSeq (pair i i)) *
            iteratedFDeriv ℝ 2 φ x (unitSeq (pair j j)) :=
          integral_muU_eq_vol_of_support_subset hU (hsupp_prod i i j j)
  rw [hlap_norm]
  congr 1; ext i; congr 1; ext j
  rw [hnorm_hess i j, integral_iterated_ii_jj hφ_mem i j]; congr 1; ext x; ring

/-- `hess` is Lipschitz in `u`. -/
private lemma hess_sub (u v : WkpU d 2 2 U hU) (i j : Fin d) :
    hess u i j - hess v i j = hess (u - v) i j := by
  simp only [hess]; exact (WkpU.derivToLp_sub u v 2 le_rfl (pair i j)).symm

private lemma continuous_hess (i j : Fin d) :
    Continuous (fun u : WkpU d 2 2 U hU => hess u i j) := by
  rw [Metric.continuous_iff]; intro u ε hε
  exact ⟨ε, hε, fun v hv => by
    rw [dist_eq_norm] at hv ⊢
    exact lt_of_le_of_lt
      (show ‖hess v i j - hess u i j‖ ≤ ‖v - u‖ from by
        rw [hess_sub]; exact WkpU.norm_derivtoLp_le (v - u) 2 le_rfl (pair i j)) hv⟩

/-- **`∫|Δu|² = Σᵢⱼ ∫|∂ᵢⱼu|²` on `H²₀(Ω)`.** -/
theorem norm_weakLaplacian_sq {u : WkpU d 2 2 U hU} (hu : u ∈ WkpU0 d 2 2 U hU) :
    ‖weakLaplacian u‖ ^ 2 = ∑ i, ∑ j, ‖hess u i j‖ ^ 2 := by
  -- The set of elements satisfying the identity is closed
  have hclosed : IsClosed {v : WkpU d 2 2 U hU |
      ‖weakLaplacian v‖ ^ 2 = ∑ i, ∑ j, ‖hess v i j‖ ^ 2} := by
    apply isClosed_eq
    · exact ((continuous_norm.comp
        (continuous_finsetSum _ fun i _ => continuous_hess i i)).pow 2)
    · exact continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (continuous_norm.comp (continuous_hess i j)).pow 2
  -- It contains baseSet
  exact closure_minimal (fun v hv => norm_weakLaplacian_sq_of_baseSet hv) hclosed hu

end Sobolev

/-! ## Public interface: test-function classes in `H²(U)` and their weak derivatives -/

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- For `u ∈ H²(U)` with a `C_c^∞(U)` representative `φ`, the weak second derivative of `u`
along `s` is the classical second derivative `∂ₛφ` a.e. on `U` (public form of
`weakDeriv_two_ae_eq_classical`). -/
theorem weakDeriv_two_ae_eq_classical_of_repr (hU : IsOpen U) {u : WkpU d 2 2 U hU}
    {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) (hrep : ⇑u =ᵐ[μU d U] φ)
    (s : Fin 2 → Fin d) :
    (WkpU.weakDeriv u 2 le_rfl s : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => iteratedFDeriv ℝ 2 φ x (unitSeq s) :=
  weakDeriv_two_ae_eq_classical hU hφ hrep s

/-- **A test-function class lies in `H²(U)`**: any `f ∈ L¹_loc(U)` with `f =ᵐ φ ∈ C_c^∞(U)`
belongs to `W^{2,2}(U)`. -/
theorem mem_W22_of_ae_eq_Cc (hU : IsOpen U) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U)
    {f : Lp_locU d 1 U} (hf : ((f : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ) :
    f ∈ WkpU d 2 2 U hU := by
  have hφc : Continuous φ := hφ.2.2.continuous
  refine ⟨(memLp_congr_ae hf).mpr
    ((hφc.memLp_of_hasCompactSupport hφ.1).mono_measure Measure.restrict_le_self), ?_⟩
  rintro ⟨nv, hpos⟩ hn s
  have hn' : nv ≤ 2 := hn
  have hcases : nv = 1 ∨ nv = 2 := by omega
  rcases hcases with h1 | h2
  · subst h1
    have hDCc := FderivCcinfty s hφ
    set Df : Lp_locU d 1 U := contClass (U := U) hDCc.2.2.continuous
    have hIs : IsWeakMultiDerivU U s f Df :=
      isWeakMultiDerivU_one_of_Cc hU hφ s hf (contClass_coe hDCc.2.2.continuous)
    refine ⟨⟨Df, hIs⟩, ?_⟩
    have huniq := WeakmultiderivU_unique hU s f ⟨Df, hIs⟩ Df hIs
    exact (memLp_congr_ae huniq).mpr ((memLp_congr_ae (contClass_coe hDCc.2.2.continuous)).mpr
      ((hDCc.2.2.continuous.memLp_of_hasCompactSupport hDCc.1).mono_measure
        Measure.restrict_le_self))
  · subst h2
    have hDCc := FderivCcinfty s hφ
    -- the class of `φ` used in `isWeakMultiDerivU_two_of_Cc`
    set F : Lp_locU d 1 U :=
      ⟨AEEqFun.mk φ hφc.aestronglyMeasurable, fun C hC hCU =>
        (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
          (AEEqFun.coeFn_mk φ _))).mpr
        (memLp_one_iff_integrable.mpr (hφc.continuousOn.integrableOn_compact hC))⟩
    set Df : Lp_locU d 1 U :=
      ⟨AEEqFun.mk (fun x => iteratedFDeriv ℝ 2 φ x (unitSeq s))
        (hDCc.2.2.continuous.aestronglyMeasurable), fun C hC hCU =>
        (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
          (AEEqFun.coeFn_mk _ _))).mpr
        (memLp_one_iff_integrable.mpr (hDCc.2.2.continuous.continuousOn.integrableOn_compact hC))⟩
    have hDf : IsWeakMultiDerivU U s F Df := isWeakMultiDerivU_two_of_Cc hU hφ s
    have hF_eq : ((F : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
        ((f : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) :=
      (AEEqFun.coeFn_mk φ _).trans hf.symm
    have hIs : IsWeakMultiDerivU U s f Df := by
      intro ψ hψ
      rw [← hDf ψ hψ]
      exact integral_congr_ae (hF_eq.mono fun x hx => by simp only [hx])
    refine ⟨⟨Df, hIs⟩, ?_⟩
    have huniq := WeakmultiderivU_unique hU s f ⟨Df, hIs⟩ Df hIs
    have hDf_coe : ((Df : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
        fun x => iteratedFDeriv ℝ 2 φ x (unitSeq s) := AEEqFun.coeFn_mk _ _
    exact (memLp_congr_ae huniq).mpr ((memLp_congr_ae hDf_coe).mpr
      ((hDCc.2.2.continuous.memLp_of_hasCompactSupport hDCc.1).mono_measure
        Measure.restrict_le_self))

end Sobolev

/-! ## Integral form of the identity

The main theorem is stated with `L²` norms of the classes `hess u i j`, `weakLaplacian u`.
The lemmas below identify these classes with the second weak derivatives `WkpU.weakDeriv u 2 _ s`
(as functions, a.e. on `U`), express the squared `L²` norms as integrals `∫_U |·|²`, and restate
the identity as `∫_U |Σᵢ ∂ᵢᵢu|² = Σᵢⱼ ∫_U |∂ᵢⱼu|²`, the form in which it appears in sources. -/

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

theorem pair_eq (i j : Fin d) : pair i j = ![i, j] := rfl

/-- `hess u i j` is (a.e.) the second weak derivative of `u` along `(i, j)`. -/
theorem hess_coeFn_ae (u : WkpU d 2 2 U hU) (i j : Fin d) :
    (hess u i j : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (WkpU.weakDeriv u 2 le_rfl (pair i j) : (Fin d → ℝ) → ℝ) :=
  (WkpU.weakDeriv_memLp u 2 le_rfl (pair i j)).coeFn_toLp

/-- The coefficient function of a finite sum in `Lᵖ(μ)` is a.e. the pointwise sum. -/
theorem Lp_coeFn_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {ι : Type*} (s : Finset ι) (F : ι → Lp ℝ p μ) :
    ((∑ i ∈ s, F i : Lp ℝ p μ) : α → ℝ) =ᵐ[μ] fun x => ∑ i ∈ s, (F i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx
    rw [hx, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x hx hx'
    rw [hx, Pi.add_apply, hx', Finset.sum_insert ha]

/-- `weakLaplacian u` is (a.e.) the pointwise sum `Σᵢ ∂ᵢᵢu` of the diagonal second weak
derivatives. -/
theorem weakLaplacian_coeFn_ae (u : WkpU d 2 2 U hU) :
    (weakLaplacian u : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => ∑ i, (WkpU.weakDeriv u 2 le_rfl (pair i i) : (Fin d → ℝ) → ℝ) x := by
  filter_upwards [Lp_coeFn_finset_sum Finset.univ (fun i => hess u i i),
    ae_all_iff.mpr fun i => hess_coeFn_ae u i i] with x hx hx'
  rw [weakLaplacian, hx]
  exact Finset.sum_congr rfl fun i _ => hx' i

/-- `‖f‖² = ∫ |f|² dμ` for `f ∈ L²(μ)`. -/
theorem Lp2_norm_sq_eq_integral_abs_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, |(f : α → ℝ) x| ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1; funext x; simp [sq]

/-- `‖∂ᵢⱼu‖²_{L²(U)} = ∫_U |∂ᵢⱼu|²`. -/
theorem norm_hess_sq_eq_integral (u : WkpU d 2 2 U hU) (i j : Fin d) :
    ‖hess u i j‖ ^ 2 =
      ∫ x, |(WkpU.weakDeriv u 2 le_rfl (pair i j) : (Fin d → ℝ) → ℝ) x| ^ 2 ∂ μU d U := by
  rw [Lp2_norm_sq_eq_integral_abs_sq]
  exact integral_congr_ae ((hess_coeFn_ae u i j).mono fun x hx => by simp only [hx])

/-- `‖Δu‖²_{L²(U)} = ∫_U |Σᵢ ∂ᵢᵢu|²`. -/
theorem norm_weakLaplacian_sq_eq_integral (u : WkpU d 2 2 U hU) :
    ‖weakLaplacian u‖ ^ 2 =
      ∫ x, |∑ i, (WkpU.weakDeriv u 2 le_rfl (pair i i) : (Fin d → ℝ) → ℝ) x| ^ 2 ∂ μU d U := by
  rw [Lp2_norm_sq_eq_integral_abs_sq]
  exact integral_congr_ae ((weakLaplacian_coeFn_ae u).mono fun x hx => by simp only [hx])

/-- **`∫_U |Δu|² = Σᵢⱼ ∫_U |∂ᵢⱼu|²` on `H²₀(U)`**, integral form of `norm_weakLaplacian_sq`
(`Δu = Σᵢ ∂ᵢᵢu`, `∂ᵢⱼu = WkpU.weakDeriv u 2 _ ![i, j]`). -/
theorem integral_sq_weakLaplacian_eq_sum {u : WkpU d 2 2 U hU} (hu : u ∈ WkpU0 d 2 2 U hU) :
    ∫ x, |∑ i, (WkpU.weakDeriv u 2 le_rfl (pair i i) : (Fin d → ℝ) → ℝ) x| ^ 2 ∂ μU d U =
      ∑ i, ∑ j,
        ∫ x, |(WkpU.weakDeriv u 2 le_rfl (pair i j) : (Fin d → ℝ) → ℝ) x| ^ 2 ∂ μU d U := by
  rw [← norm_weakLaplacian_sq_eq_integral, norm_weakLaplacian_sq hu]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => norm_hess_sq_eq_integral u i j

end Sobolev
