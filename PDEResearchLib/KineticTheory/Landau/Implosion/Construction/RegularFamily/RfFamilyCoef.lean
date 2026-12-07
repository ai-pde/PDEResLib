import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.RegularFamily.RfFamilyBounds
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.RegularTime
import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.RegularFamily.RfFamilyJoint

/-!
# Regular families: majorants for the coefficients `cᵢ` and `∂_s cᵢ`

Auxiliary for `rf_FE_family`, `rf_projMicro_family` (`Reformulation.lean`). For a regular family
`G`, on every window `s ∈ [−T, T]`:
* `rf_coef_maj` — `cᵢ(s) = ⟨G(s), Φᵢ(s)⟩_V` has a uniform integrable majorant of
  `⟨X⟩^{η+2n}|∇ⁿ cᵢ(s)|²` (`RfMaj`);
* `rf_hasDerivAt_coef` — `∂_s cᵢ = ⟨∂_s G, Φᵢ⟩_V + ⟨G, ∂_s Φᵢ⟩_V`;
* `rf_dcoef_maj` — the same majorant for `∂_s cᵢ(s)`.
-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos)
open Background.FMAux

/-- The weighted supremum `∫ sup_{|s| ≤ T} ⟨X⟩^{η+2|α|}|∂^α_X F(s, X, V)|² dV`. -/
def rfA (η T : ℝ) (F : ℝ → PhaseFn) (α : MI) (X : Vel 3) : ℝ≥0∞ :=
  ∫⁻ V, ⨆ σ ∈ Icc (-T) T, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ 0 *
    iteratedDeriv 0 (fun τ => pdXV α 0 (F τ) X V) σ ^ 2)

/-- If `F` is jointly smooth in time, position, and velocity, then `rfA η T F α` is measurable. -/
theorem rfA_measurable {η T : ℝ} {F : ℝ → PhaseFn} (hF : PhaseCalc.SmT F) (α : MI) :
    Measurable (rfA η T F α) := by
  have cJ : Continuous fun V : Vel 3 => bracket V := by unfold bracket; fun_prop
  have hc : ∀ σ, Continuous fun q : Vel 3 × Vel 3 => ENNReal.ofReal
      (bracket q.1 ^ (η + 2 * (α.abs : ℝ)) * bracket q.2 ^ 0 *
        iteratedDeriv 0 (fun τ => pdXV α 0 (F τ) q.1 q.2) σ ^ 2) := fun σ => by
    have hs : PhaseCalc.Sm (F σ) := PhaseCalc.SmT.slice hF σ
    have h1 : Continuous fun q : Vel 3 × Vel 3 => pdXV α 0 (F σ) q.1 q.2 := by
      have e : pdXV α 0 (F σ) = PhaseCalc.ddL (PhaseCalc.lst α 0) (F σ) :=
        PhaseCalc.pdXV_eq hs α 0
      rw [e]; exact (hs.ddLs _).continuous
    simp only [iteratedDeriv_zero]
    exact ENNReal.continuous_ofReal.comp ((((cJ.comp continuous_fst).rpow_const fun q =>
      Or.inl (bracket_pos _).ne').mul ((cJ.comp continuous_snd).pow 0)).mul
        (h1.pow 2))
  exact ((lowerSemicontinuous_biSup fun σ _ => (hc σ).lowerSemicontinuous).measurable
    ).lintegral_prod_right'

/-- **Majorant for the moments of a regular family against a Gaussian family**: for `F`
regular and `|∂^α_X φ(s)| ≤ K_α ⟨X⟩^{−|α|} e^{−a_α|V − Ū|²}` on `[−T, T]`, the moments
`∫ F(s) φ(s) dV` are smooth with a uniform integrable majorant. -/
theorem rf_sup_moment_maj (B : Background) {η : ℝ} {F φ : ℝ → PhaseFn}
    (hF : IsRegularFamily η F) (hφS : ∀ σ, PhaseCalc.Sm (φ σ)) (T : ℝ)
    (hφb : ∀ α : MI, ∃ K a : ℝ, 0 < a ∧ ∀ σ ∈ Icc (-T) T, ∀ X V,
      |pdXV α 0 (φ σ) X V| ≤ K * (bracket X)⁻¹ ^ α.abs * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2))) :
    (∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (Iv fun Y W => F σ Y W * φ σ Y W)) ∧
      RfMaj η T (fun σ => Iv fun Y W => F σ Y W * φ σ Y W) := by
  choose K a ha hb using hφb
  refine ⟨fun σ hσ => (rf_LDX_of_gauss B ha (hF.isPhaseRegular σ) (hφS σ)
    (fun α X V => hb α σ hσ X V)).contDiff, fun n => ?_⟩
  obtain ⟨C, hC, hle⟩ := rf_moment_deriv_le B η n K a ha
  have hS : PhaseCalc.SmT F := hF.1
  refine ⟨fun X => C * ∑ p ∈ miPairs n, rfA η T F p.1 X,
    (Finset.measurable_sum _ fun p _ => rfA_measurable hS p.1).const_mul C, ?_,
    fun σ hσ X => ?_⟩
  · rw [lintegral_const_mul' _ _ hC.ne,
      lintegral_finsetSum _ fun p _ => rfA_measurable hS p.1]
    exact ENNReal.mul_lt_top hC (ENNReal.sum_lt_top.2 fun p _ =>
      hF.2 T p.1 0 0 0)
  · refine (hle (F σ) (φ σ) (hF.isPhaseRegular σ) (hφS σ) (fun α X V => hb α σ hσ X V) X).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) zero_le)
    refine lintegral_mono fun V => le_trans (le_of_eq ?_) (le_iSup₂ (f := fun σ
      (_ : σ ∈ Icc (-T) T) => ENNReal.ofReal (bracket X ^ (η + 2 * (p.1.abs : ℝ)) * bracket V ^ 0 *
        iteratedDeriv 0 (fun τ => pdXV p.1 0 (F τ) X V) σ ^ 2)) σ hσ)
    simp

/-- The Gaussian bounds of `∂_s^j Φᵢ`, `j ≤ 1`, on a window. -/
theorem rf_basis_gauss (B : Background) (i : Fin 5) (T : ℝ) {j : ℕ} (hj : j ≤ 1) (α : MI) :
    ∃ K a : ℝ, 0 < a ∧ ∀ σ ∈ Icc (-T) T, ∀ X V,
      |pdXV α 0 (iterDtF j (fun τ => B.basis i τ) σ) X V| ≤
        K * (bracket X)⁻¹ ^ α.abs * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2)) := by
  obtain ⟨K, a, -, ha, h⟩ := SymCalcT.basis_time_bound B T i α 0 j hj
  refine ⟨K, a, ha, fun σ hσ X V => ?_⟩
  rw [rf_pdXV_iterDtF (SymCalcT.smT_basis B i)]
  exact h σ hσ X V

/-- `iterDtF j (fun τ => B.basis i τ) σ` is jointly smooth. -/
theorem rf_sm_iterDt_basis (B : Background) (i : Fin 5) (j : ℕ) (σ : ℝ) :
    PhaseCalc.Sm (iterDtF j (fun τ => B.basis i τ) σ) :=
  PhaseCalc.SmT.slice (aug_smT_iterDtF (SymCalcT.smT_basis B i) j) σ

/-- The map `fun X => rfCoef B G i σ X` equals `Iv fun Y W => G σ Y W * iterDtF 0 (fun τ =>
B.basis i τ) σ Y W`. -/
theorem rf_coef_eq_Iv (B : Background) (G : ℝ → PhaseFn) (i : Fin 5) (σ : ℝ) :
    (fun X => rfCoef B G i σ X) =
      Iv fun Y W => G σ Y W * iterDtF 0 (fun τ => B.basis i τ) σ Y W := by
  rw [rf_iterDtF_zero]; rfl

/-- **Majorant for the coefficients** `cᵢ(s)` of a regular family. -/
theorem rf_coef_maj (B : Background) {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G)
    (i : Fin 5) (T : ℝ) :
    (∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (fun X => rfCoef B G i σ X)) ∧
      RfMaj η T (fun σ X => rfCoef B G i σ X) := by
  have h := rf_sup_moment_maj B hG (rf_sm_iterDt_basis B i 0) T
    (rf_basis_gauss B i T (Nat.zero_le 1))
  have e : (fun σ X => rfCoef B G i σ X) = fun σ =>
      Iv fun Y W => G σ Y W * iterDtF 0 (fun τ => B.basis i τ) σ Y W :=
    funext fun σ => rf_coef_eq_Iv B G i σ
  rw [e]
  exact ⟨fun σ hσ => h.1 σ hσ, h.2⟩

/-- **Time derivative of the coefficients**: `∂_s cᵢ = ⟨∂_s G, Φᵢ⟩_V + ⟨G, ∂_s Φᵢ⟩_V`. -/
theorem rf_hasDerivAt_coef (B : Background) {η : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) (i : Fin 5) (σ : ℝ) (X : Vel 3) :
    HasDerivAt (fun τ => rfCoef B G i τ X)
      (Iv (fun Y W => iterDtF 1 G σ Y W * iterDtF 0 (fun τ => B.basis i τ) σ Y W) X +
        Iv (fun Y W => iterDtF 0 G σ Y W * iterDtF 1 (fun τ => B.basis i τ) σ Y W) X) σ := by
  obtain ⟨K0, a0, hK0, ha0, h0⟩ := SymCalcT.basis_time_bound B (|σ| + 1) i 0 0 0 (Nat.zero_le 1)
  obtain ⟨K1, a1, hK1, ha1, h1⟩ := SymCalcT.basis_time_bound B (|σ| + 1) i 0 0 1 le_rfl
  have hIcc : ∀ τ ∈ Metric.ball σ 1, τ ∈ Icc (-(|σ| + 1)) (|σ| + 1) := by
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have := abs_sub_lt_iff.1 hτ
    constructor <;> linarith [le_abs_self σ, neg_abs_le σ]
  have hp0 : ∀ (g : PhaseFn) Y W, pdXV 0 0 g Y W = g Y W := fun g Y W => by simp [pdXV]
  have hexp : ∀ (b : ℝ) (Y W : Vel 3), 0 < b →
      Real.exp (-(b * ‖W - B.Ubar Y‖ ^ 2)) ≤ 1 := fun b Y W hb =>
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖W - B.Ubar Y‖])
  have hGb : ∀ τ ∈ Metric.ball σ 1, ∀ V, |B.basis i τ X V| ≤ (K0 + K1) * bracket V ^ 0 ∧
      |deriv (fun σ' => B.basis i σ' X V) τ| ≤ (K0 + K1) * bracket V ^ 0 := by
    intro τ hτ V
    have e0 := h0 τ (hIcc τ hτ) X V
    have e1 := h1 τ (hIcc τ hτ) X V
    simp only [iteratedDeriv_zero, iteratedDeriv_one, hp0] at e0 e1
    have k0 := mul_le_of_le_one_right hK0 (hexp a0 X V ha0)
    have k1 := mul_le_of_le_one_right hK1 (hexp a1 X V ha1)
    simp only [miabs_zero, pow_zero, mul_one] at e0 e1 ⊢
    constructor <;> nlinarith
  have h := hasDerivAt_moment_time hG (SymCalcT.smT_basis B i) hGb
  refine h.congr_deriv ?_
  have hb0 := rf_basis_gauss B i |σ| (Nat.zero_le 1)
  have hb1 := rf_basis_gauss B i |σ| le_rfl
  have hσ : σ ∈ Icc (-|σ|) |σ| := ⟨neg_abs_le σ, le_abs_self σ⟩
  choose Ka aa haa hba using hb0
  choose Kb ab hab hbb using hb1
  have L1 := rf_LDX_of_gauss B haa ((hG.iterDt 1).isPhaseRegular σ)
    (rf_sm_iterDt_basis B i 0 σ) (fun α X V => hba α σ hσ X V)
  have L2 := rf_LDX_of_gauss B hab ((hG.iterDt 0).isPhaseRegular σ)
    (rf_sm_iterDt_basis B i 1 σ) (fun α X V => hbb α σ hσ X V)
  rw [Iv, Iv, ← integral_add (L1.integrable X) (L2.integrable X)]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp [iterDtF, iteratedDeriv_one]

/-- `∂_s cᵢ(s)` as a sum of two moments. -/
theorem rf_dcoef_eq (B : Background) {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G)
    (i : Fin 5) (σ : ℝ) :
    (fun X => deriv (fun τ => rfCoef B G i τ X) σ) = fun X =>
      Iv (fun Y W => iterDtF 1 G σ Y W * iterDtF 0 (fun τ => B.basis i τ) σ Y W) X +
        Iv (fun Y W => iterDtF 0 G σ Y W * iterDtF 1 (fun τ => B.basis i τ) σ Y W) X :=
  funext fun X => (rf_hasDerivAt_coef B hG i σ X).deriv

/-- **Majorant for the time derivatives** `∂_s cᵢ(s)` of the coefficients. -/
theorem rf_dcoef_maj (B : Background) {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G)
    (i : Fin 5) (T : ℝ) :
    (∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (fun X => deriv (fun τ => rfCoef B G i τ X) σ)) ∧
      RfMaj η T (fun σ X => deriv (fun τ => rfCoef B G i τ X) σ) := by
  have h1 := rf_sup_moment_maj B (hG.iterDt 1) (rf_sm_iterDt_basis B i 0) T
    (rf_basis_gauss B i T (Nat.zero_le 1))
  have h2 := rf_sup_moment_maj B (hG.iterDt 0) (rf_sm_iterDt_basis B i 1) T
    (rf_basis_gauss B i T le_rfl)
  have e : (fun σ X => deriv (fun τ => rfCoef B G i τ X) σ) = fun σ X =>
      Iv (fun Y W => iterDtF 1 G σ Y W * iterDtF 0 (fun τ => B.basis i τ) σ Y W) X +
        Iv (fun Y W => iterDtF 0 G σ Y W * iterDtF 1 (fun τ => B.basis i τ) σ Y W) X :=
    funext fun σ => rf_dcoef_eq B hG i σ
  refine ⟨fun σ hσ => ?_, ?_⟩
  · rw [rf_dcoef_eq B hG i σ]; exact (h1.1 σ hσ).add (h2.1 σ hσ)
  · rw [e]; exact h1.2.add h2.2 h1.1 h2.1

end KineticTheory.Landau.Implosion

end
