import PDE.FunctionSpaces.SobolevSpace.BoundedDomainSmoothElements

/-!
# Product rule for weak derivatives with a smooth factor

If `g = D_i f` weakly on an open set `U` (`f, g ∈ L¹_loc(U)`) and `φ ∈ C^∞(ℝᵈ)`, then
`φ f ∈ L¹_loc(U)` and `D_i(φ f) = φ g + f D_i φ` weakly: for a test function `ψ`, `φψ` is again a
test function and `∫ (φg + f D_iφ) ψ = −∫ f D_i(φψ) + ∫ f (D_iφ) ψ = −∫ φ f D_iψ`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- The product of a continuous function with an `L¹_loc(U)` element, as an `L¹_loc(U)` element. -/
noncomputable def contMul {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) (f : Lp_locU d 1 U) :
    Lp_locU d 1 U :=
  ⟨AEEqFun.mk (fun x => φ x * (f : (Fin d → ℝ) → ℝ) x)
      (hφ.aestronglyMeasurable.mul (f : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable),
   fun C hC hCU => by
    refine (memLp_congr_ae (ae_mono (Measure.restrict_mono hCU le_rfl)
      (AEEqFun.coeFn_mk _ _))).mpr ?_
    haveI : IsFiniteMeasure (volume.restrict C) := ⟨by simpa using hC.measure_lt_top⟩
    have hfC : Integrable (fun x => (f : (Fin d → ℝ) → ℝ) x) (volume.restrict C) :=
      (f.2 C hC hCU).integrable (hq1 := le_rfl)
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hφ.continuousOn
    rw [memLp_one_iff_integrable]
    exact Integrable.bdd_mul hfC hφ.aestronglyMeasurable.restrict
      ((ae_restrict_iff' hC.measurableSet).mpr (ae_of_all _ fun x hx => hM x hx))⟩

theorem contMul_coe {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ) (f : Lp_locU d 1 U) :
    ((contMul (U := U) hφ f : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => φ x * (f : (Fin d → ℝ) → ℝ) x :=
  AEEqFun.coeFn_mk _ _

/-- The partial derivative `D_iφ = x ↦ Dφ(x) eᵢ` of a `C^∞` function is continuous. -/
theorem continuous_partial {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- `φψ ∈ C_c^∞(U)` for `φ ∈ C^∞` and `ψ ∈ C_c^∞(U)`. -/
theorem smooth_mul_mem_Cc_inftyU {φ ψ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ψ ∈ Cc_inftyU d U) : (fun x => φ x * ψ x) ∈ Cc_inftyU d U :=
  ⟨hψ.1.mul_left,
   tsupport_mul_subset_right.trans hψ.2.1,
   hφ.mul hψ.2.2⟩

set_option maxHeartbeats 1600000 in
/-- **Product rule**: if `g = D_i f` weakly on `U` and `φ ∈ C^∞(ℝᵈ)`, then
`D_i(φ f) = φ g + f D_i φ` weakly on `U`. -/
theorem isWeakMultiDerivU_smooth_mul (hU : IsOpen U) {f g : Lp_locU d 1 U} (i : Fin d)
    (hfg : IsWeakMultiDerivU U (fun _ : Fin 1 => i) f g) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    IsWeakMultiDerivU U (fun _ : Fin 1 => i) (contMul (U := U) hφ.continuous f)
      (contMul (U := U) hφ.continuous g +
        contMul (U := U) (continuous_partial hφ i) f) := by
  rw [isWeakMultiDerivU_fin_one_iff] at hfg ⊢
  intro ψ hψ
  -- Local integrability
  have fint := LplocLocallyIntegU d 1 le_rfl U hU f.2
  have gint := LplocLocallyIntegU d 1 le_rfl U hU g.2
  -- Differentiability
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hψd : Differentiable ℝ ψ := hψ.2.2.differentiable (by simp)
  -- Diψ ∈ Cc_inftyU
  have hDiψ_mem : (fun x => fderiv ℝ ψ x (Pi.single i 1)) ∈ Cc_inftyU d U := by
    have := FderivCcinfty (fun _ : Fin 1 => i) hψ
    rwa [show (fun x => (iteratedFDeriv ℝ 1 ψ x) (unitSeq (fun _ : Fin 1 => i))) =
        (fun x => fderiv ℝ ψ x (Pi.single i 1)) from by
      ext x; simp [iteratedFDeriv_one_apply, unitSeq]] at this
  -- Product rule for fderiv
  have prod_rule : ∀ x, fderiv ℝ (fun x => φ x * ψ x) x (Pi.single i 1) =
      fderiv ℝ φ x (Pi.single i 1) * ψ x + φ x * fderiv ℝ ψ x (Pi.single i 1) := by
    intro x; change (fderiv ℝ (φ * ψ) x) (Pi.single i 1) = _
    rw [fderiv_mul (hφd x) (hψd x)]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  -- φψ ∈ Cc_inftyU and key equation from hfg
  have hφψ := smooth_mul_mem_Cc_inftyU hφ hψ
  have key := hfg _ hφψ
  simp_rw [prod_rule] at key
  -- Integrabilities (w.r.t. volume, restricted to U)
  have i1 : Integrable (fun x => fderiv ℝ φ x (Pi.single i 1) * ψ x *
      (f : (Fin d → ℝ) → ℝ) x) (volume.restrict U) :=
    (IntMulLocalintComp U fint hψ.1.mul_left (tsupport_mul_subset_right.trans hψ.2.1)
      ((continuous_partial hφ i).mul hψ.2.2.continuous)).mono_measure Measure.restrict_le_self
  have i2 : Integrable (fun x => φ x * fderiv ℝ ψ x (Pi.single i 1) *
      (f : (Fin d → ℝ) → ℝ) x) (volume.restrict U) :=
    (IntMulLocalintComp U fint hDiψ_mem.1.mul_left
      (tsupport_mul_subset_right.trans hDiψ_mem.2.1)
      (hφ.continuous.mul hDiψ_mem.2.2.continuous)).mono_measure Measure.restrict_le_self
  have i3 : Integrable (fun x => φ x * ψ x *
      (g : (Fin d → ℝ) → ℝ) x) (volume.restrict U) :=
    (IntMulLocalintComp U gint hφψ.1 hφψ.2.1 hφψ.2.2.continuous).mono_measure
      Measure.restrict_le_self
  -- Split key into separate integrals
  have key2 : (∫ x in U, fderiv ℝ φ x (Pi.single i 1) * ψ x * (f : (Fin d → ℝ) → ℝ) x) +
      (∫ x in U, φ x * fderiv ℝ ψ x (Pi.single i 1) * (f : (Fin d → ℝ) → ℝ) x) =
      -(∫ x in U, φ x * ψ x * (g : (Fin d → ℝ) → ℝ) x) := by
    rw [← integral_add i1 i2]
    trans ∫ x in U, (f : (Fin d → ℝ) → ℝ) x *
        (fderiv ℝ φ x (Pi.single i 1) * ψ x +
         φ x * fderiv ℝ ψ x (Pi.single i 1))
    · congr 1; ext x; ring
    trans -(∫ x in U, (g : (Fin d → ℝ) → ℝ) x * (φ x * ψ x))
    · exact key
    · congr 2; ext x; ring
  -- Convert LHS of goal using contMul_coe
  have lhs_eq : ∫ x in U, (contMul hφ.continuous f : (Fin d → ℝ) → ℝ) x *
        fderiv ℝ ψ x (Pi.single i 1) =
      ∫ x in U, φ x * fderiv ℝ ψ x (Pi.single i 1) * (f : (Fin d → ℝ) → ℝ) x := by
    apply integral_congr_ae
    filter_upwards [contMul_coe hφ.continuous f] with x hx
    rw [hx]; ring
  -- Convert RHS of goal using ae-equalities for the sum
  have rhs_eq : -(∫ x in U, ((contMul hφ.continuous g +
        contMul (continuous_partial hφ i) f : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x * ψ x) =
      -((∫ x in U, φ x * ψ x * (g : (Fin d → ℝ) → ℝ) x) +
        (∫ x in U, fderiv ℝ φ x (Pi.single i 1) * ψ x * (f : (Fin d → ℝ) → ℝ) x)) := by
    congr 1
    rw [← integral_add i3 i1]
    apply integral_congr_ae
    filter_upwards [AEEqFun.coeFn_add (contMul hφ.continuous g).1
        (contMul (continuous_partial hφ i) f).1,
      contMul_coe hφ.continuous g,
      contMul_coe (continuous_partial hφ i) f] with x hadd hcg hcf
    change ((contMul hφ.continuous g).1 +
        (contMul (continuous_partial hφ i) f).1 :
        (Fin d → ℝ) →ₘ[μU d U] ℝ) x * ψ x = _
    simp only [hadd, Pi.add_apply, hcg, hcf]; ring
  rw [lhs_eq, rhs_eq]; linarith [key2]

end Sobolev
