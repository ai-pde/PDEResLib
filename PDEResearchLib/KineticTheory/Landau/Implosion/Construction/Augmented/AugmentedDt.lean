import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.RegularFamily.RfFamilyFE
import PDEResearchLib.KineticTheory.Implosion.Calculus.SymbolCalculusTimeAll

/-!
# Construction: all time derivatives of the moments of a regular family

Auxiliary for `rf_FE_family` and `aug_FE_projMicro_dt_bound` (`AugmentedFinal.lean`). For a
regular family `G` (`IsRegularFamily η G`):

* `aug_basis_gauss` — `|∂^α_X ∂_s^m Φᵢ| ≤ K ⟨X⟩^{−|α|} e^{−a|V − Ū|²}` on `[−T, T]`, all `m`
  (`SymCalcT.basis_iterDt_bound`);
* `aug_hasDerivAt_mom` — `∂_s ⟨∂^l G, ∂^m Φᵢ⟩_V = ⟨∂^{l+1} G, ∂^m Φᵢ⟩_V + ⟨∂^l G, ∂^{m+1} Φᵢ⟩_V`;
* `aug_iterDt_coef` — `∂_s^j cᵢ = Σ_{p ∈ L_j} ⟨∂^{p₁} G, ∂^{p₂} Φᵢ⟩_V` for an explicit list `L_j`
  of pairs with `p₁ + p₂ = j` (`augL`, the Leibniz rule without binomial coefficients);
* `aug_iterDtW_FE` — `∂_s^j F_E(G) = Σᵢ (∂_s^j cᵢ) wᵢ`;
* `aug_FE_dt_regular_of` — `∂_s^j F_E(G)(s)` is macro-regular, every `s` (uniform majorants
  `RfMaj`, `rf_sup_moment_maj`);
* `rf_FE_family_of` — `F_E` of a rotation-invariant regular family is a macro family.
-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket)
open Background.FMAux

/-! ### The basis -/

/-- **Gaussian bounds for all time derivatives of the basis** on a window. -/
theorem aug_basis_gauss (B : Background) (i : Fin 5) (T : ℝ) (m : ℕ) (α : MI) :
    ∃ K a : ℝ, 0 < a ∧ ∀ σ ∈ Icc (-T) T, ∀ X V,
      |pdXV α 0 (iterDtF m (fun τ => B.basis i τ) σ) X V| ≤
        K * (bracket X)⁻¹ ^ α.abs * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2)) := by
  obtain ⟨K, a, -, ha, h⟩ := SymCalcT.basis_iterDt_bound B T i m α 0
  exact ⟨K, a, ha, fun σ hσ X V => h σ hσ X V⟩

/-- `iterDtF (m + 1) F τ X V` equals the derivative of `fun σ => iterDtF m F σ X V` at `τ`. -/
theorem aug_iterDtF_succ_apply (F : ℝ → PhaseFn) (m : ℕ) (τ : ℝ) (X V : Vel 3) :
    iterDtF (m + 1) F τ X V = deriv (fun σ => iterDtF m F σ X V) τ := by
  simp only [iterDtF, iteratedDeriv_succ]

/-! ### Moments -/

/-- The moment `⟨∂_s^{p₁} G, ∂_s^{p₂} Φᵢ⟩_V`. -/
def augMom (B : Background) (G : ℝ → PhaseFn) (i : Fin 5) (p : ℕ × ℕ) (σ : ℝ) (X : Vel 3) : ℝ :=
  Iv (fun Y W => iterDtF p.1 G σ Y W * iterDtF p.2 (fun τ => B.basis i τ) σ Y W) X

/-- **Time derivative of a moment**. -/
theorem aug_hasDerivAt_mom (B : Background) {η : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) (i : Fin 5) (p : ℕ × ℕ) (σ : ℝ) (X : Vel 3) :
    HasDerivAt (fun τ => augMom B G i p τ X)
      (augMom B G i (p.1 + 1, p.2) σ X + augMom B G i (p.1, p.2 + 1) σ X) σ := by
  obtain ⟨l, m⟩ := p
  obtain ⟨K0, a0, ha0, h0⟩ := aug_basis_gauss B i (|σ| + 1) m 0
  obtain ⟨K1, a1, ha1, h1⟩ := aug_basis_gauss B i (|σ| + 1) (m + 1) 0
  have hIcc : ∀ τ ∈ Metric.ball σ 1, τ ∈ Icc (-(|σ| + 1)) (|σ| + 1) := by
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have := abs_sub_lt_iff.1 hτ
    constructor <;> linarith [le_abs_self σ, neg_abs_le σ]
  have hp0 : ∀ (g : PhaseFn) Y W, pdXV 0 0 g Y W = g Y W := fun g Y W => by simp [pdXV]
  have hexp : ∀ (b : ℝ) (Y W : Vel 3), 0 < b →
      Real.exp (-(b * ‖W - B.Ubar Y‖ ^ 2)) ≤ 1 := fun b Y W hb =>
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖W - B.Ubar Y‖])
  have hGb : ∀ τ ∈ Metric.ball σ 1, ∀ V,
      |iterDtF m (fun τ => B.basis i τ) τ X V| ≤ (|K0| + |K1|) * bracket V ^ 0 ∧
      |deriv (fun σ' => iterDtF m (fun τ => B.basis i τ) σ' X V) τ| ≤
        (|K0| + |K1|) * bracket V ^ 0 := by
    intro τ hτ V
    have e0 := h0 τ (hIcc τ hτ) X V
    have e1 := h1 τ (hIcc τ hτ) X V
    rw [hp0] at e0 e1
    rw [aug_iterDtF_succ_apply] at e1
    simp only [miabs_zero, pow_zero, mul_one] at e0 e1 ⊢
    have k0 : K0 * Real.exp (-(a0 * ‖V - B.Ubar X‖ ^ 2)) ≤ |K0| :=
      (mul_le_mul_of_nonneg_right (le_abs_self K0) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg _) (hexp a0 X V ha0))
    have k1 : K1 * Real.exp (-(a1 * ‖V - B.Ubar X‖ ^ 2)) ≤ |K1| :=
      (mul_le_mul_of_nonneg_right (le_abs_self K1) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg _) (hexp a1 X V ha1))
    constructor <;> linarith [abs_nonneg K0, abs_nonneg K1]
  have h := hasDerivAt_moment_time (hG.iterDt l)
    (aug_smT_iterDtF (SymCalcT.smT_basis B i) m) hGb
  refine h.congr_deriv ?_
  have hσ : σ ∈ Icc (-|σ|) |σ| := ⟨neg_abs_le σ, le_abs_self σ⟩
  choose Ka aa haa hba using aug_basis_gauss B i |σ| m
  choose Kb ab hab hbb using aug_basis_gauss B i |σ| (m + 1)
  have L1 := rf_LDX_of_gauss B haa ((hG.iterDt (l + 1)).isPhaseRegular σ)
    (rf_sm_iterDt_basis B i m σ) (fun α X V => hba α σ hσ X V)
  have L2 := rf_LDX_of_gauss B hab ((hG.iterDt l).isPhaseRegular σ)
    (rf_sm_iterDt_basis B i (m + 1) σ) (fun α X V => hbb α σ hσ X V)
  simp only [augMom]
  rw [Iv, Iv, ← integral_add (L1.integrable X) (L2.integrable X)]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp only [aug_iterDtF_succ_apply]

/-! ### The Leibniz lists -/

/-- The list of index pairs of `∂_s^j ⟨G, Φᵢ⟩_V` (with repetitions). -/
def augL : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 0)]
  | j + 1 => (augL j).flatMap fun p => [(p.1 + 1, p.2), (p.1, p.2 + 1)]

/-- The sum `Σ_{p ∈ L} ⟨∂^{p₁} G, ∂^{p₂} Φᵢ⟩_V`. -/
def augSum (B : Background) (G : ℝ → PhaseFn) (i : Fin 5) (L : List (ℕ × ℕ)) (σ : ℝ)
    (X : Vel 3) : ℝ :=
  (L.map fun p => augMom B G i p σ X).sum

/-- If `IsRegularFamily η G`, then the derivative of `fun τ => augSum B G i L τ X` at `σ` is
`augSum B G i (L.flatMap fun p => [(p.1 + 1, p.2), (p.1, p.2 + 1)]) σ X`. -/
theorem aug_hasDerivAt_sum (B : Background) {η : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) (i : Fin 5) (L : List (ℕ × ℕ)) (σ : ℝ) (X : Vel 3) :
    HasDerivAt (fun τ => augSum B G i L τ X)
      (augSum B G i (L.flatMap fun p => [(p.1 + 1, p.2), (p.1, p.2 + 1)]) σ X) σ := by
  induction L with
  | nil => simpa [augSum] using hasDerivAt_const σ (0 : ℝ)
  | cons p L ih =>
    have h := (aug_hasDerivAt_mom B hG i p σ X).fun_add ih
    simp only [augSum, List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_nil, List.sum_nil, add_zero] at h ⊢
    exact h

/-- **The time derivatives of the coefficients**: `∂_s^j cᵢ = Σ_{p ∈ L_j} ⟨∂^{p₁}G, ∂^{p₂}Φᵢ⟩`. -/
theorem aug_iterDt_coef (B : Background) {η : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) (i : Fin 5) (j : ℕ) (X : Vel 3) :
    iteratedDeriv j (fun τ => rfCoef B G i τ X) = fun σ => augSum B G i (augL j) σ X := by
  induction j with
  | zero =>
    funext σ
    rw [iteratedDeriv_zero]
    simp only [augSum, augL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, augMom]
    exact congrFun (rf_coef_eq_Iv B G i σ) X
  | succ j ih =>
    funext σ
    rw [iteratedDeriv_succ, ih]
    exact (aug_hasDerivAt_sum B hG i (augL j) σ X).deriv

/-- If `IsRegularFamily η G`, then the derivative of `iteratedDeriv j (fun τ => rfCoef B G i τ X)`
at `σ` is `iteratedDeriv (j + 1) (fun τ => rfCoef B G i τ X) σ`. -/
theorem aug_hasDerivAt_iterDt_coef (B : Background) {η : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) (i : Fin 5) (j : ℕ) (σ : ℝ) (X : Vel 3) :
    HasDerivAt (iteratedDeriv j (fun τ => rfCoef B G i τ X))
      (iteratedDeriv (j + 1) (fun τ => rfCoef B G i τ X) σ) σ := by
  rw [aug_iterDt_coef B hG i (j + 1) X, aug_iterDt_coef B hG i j X]
  exact aug_hasDerivAt_sum B hG i (augL j) σ X

/-- **`∂_s^j F_E(G) = Σᵢ (∂_s^j cᵢ) wᵢ`**. -/
theorem aug_iterDtW_FE (B : Background) {η : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) (j : ℕ) (s : ℝ) (X : Vel 3) :
    iterDtW j (fun τ => B.FE τ (G τ)) s X = ∑ i, augSum B G i (augL j) s X • rfW i := by
  have key : ∀ j, iteratedDeriv j (fun τ => B.FE τ (G τ) X) =
      fun σ => ∑ i, iteratedDeriv j (fun τ => rfCoef B G i τ X) σ • rfW i := by
    intro j
    induction j with
    | zero =>
      funext σ
      simp only [iteratedDeriv_zero]
      exact rf_FE_family_eq B hG σ X
    | succ j ih =>
      funext σ
      rw [iteratedDeriv_succ, ih]
      exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (aug_hasDerivAt_iterDt_coef B hG i j σ X).smul_const (rfW i)).deriv
  show iteratedDeriv j (fun τ => B.FE τ (G τ) X) s = _
  rw [key j]
  simp only [aug_iterDt_coef B hG _ j X]

/-! ### Regularity -/

section Maj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {η T : ℝ}

/-- Finite sums of families satisfying the weighted derivative majorant retain the derivative
bounds and spatial smoothness. -/
theorem RfMaj.listSum {ι : Type*} (L : List ι) {c : ι → ℝ → Vel 3 → E}
    (hc : ∀ p ∈ L, RfMaj η T (c p))
    (hcs : ∀ p ∈ L, ∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (c p σ)) :
    RfMaj η T (fun σ X => (L.map fun p => c p σ X).sum) ∧
      ∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (fun X => (L.map fun p => c p σ X).sum) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨rf_maj_zero, fun _ _ => contDiff_const⟩
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := ih (fun q hq => hc q (List.mem_cons_of_mem p hq))
      (fun q hq => hcs q (List.mem_cons_of_mem p hq))
    simp only [List.map_cons, List.sum_cons]
    exact ⟨(hc p List.mem_cons_self).add h1 (hcs p List.mem_cons_self) h2,
      fun σ hσ => (hcs p List.mem_cons_self σ hσ).add (h2 σ hσ)⟩

end Maj

/-- Majorants for the moments `⟨∂^{p₁} G, ∂^{p₂} Φᵢ⟩_V`. -/
theorem aug_mom_maj (B : Background) {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G)
    (i : Fin 5) (p : ℕ × ℕ) (T : ℝ) :
    (∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (fun X => augMom B G i p σ X)) ∧
      RfMaj η T (fun σ X => augMom B G i p σ X) :=
  rf_sup_moment_maj B (hG.iterDt p.1) (rf_sm_iterDt_basis B i p.2) T
    (aug_basis_gauss B i T p.2)

/-- The `∂_s^j F_E` family of a regular family: smooth slices and the uniform majorant. -/
theorem aug_iterDtFE_maj (B : Background) {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G)
    (j : ℕ) (T : ℝ) :
    (∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (iterDtW j (fun τ => B.FE τ (G τ)) σ)) ∧
      RfMaj η T (iterDtW j fun τ => B.FE τ (G τ)) := by
  have e : (iterDtW j fun τ => B.FE τ (G τ)) = fun σ X =>
      ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (rfW i)) (augSum B G i (augL j) σ X) := by
    funext σ X
    rw [aug_iterDtW_FE B hG j σ X]
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  have hc := fun i => RfMaj.listSum (augL j) (fun p _ => (aug_mom_maj B hG i p T).2)
    (fun p _ => (aug_mom_maj B hG i p T).1)
  have hsm : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞
      (fun X => (ContinuousLinearMap.toSpanSingleton ℝ (rfW i)) (augSum B G i (augL j) σ X)) :=
    fun i _ σ hσ => (ContinuousLinearMap.toSpanSingleton ℝ (rfW i)).contDiff.comp
      ((hc i).2 σ hσ)
  rw [e]
  exact ⟨fun σ hσ => ContDiff.sum fun i hi => hsm i hi σ hσ,
    RfMaj.sum Finset.univ (fun i _ => (hc i).1.clm (hc i).2 _) hsm⟩

/-- **The time derivatives of `F_E(G)` are macro-regular** (every `s`). -/
theorem aug_FE_dt_regular_of (B' : Background) {η : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) (j : ℕ) (s : ℝ) :
    IsMacroRegular η (iterDtW j (fun τ => B'.FE τ (G τ)) s) := by
  have hs : s ∈ Icc (-|s|) |s| := ⟨neg_abs_le s, le_abs_self s⟩
  refine ⟨(aug_iterDtFE_maj B' hG j |s|).1 s hs, fun n => ?_⟩
  obtain ⟨Ψ, -, hi, hΨ⟩ := (aug_iterDtFE_maj B' hG j |s|).2 n
  exact lt_of_le_of_lt (lintegral_mono fun X => hΨ s hs X) hi

/-- **`F_E` of a rotation-invariant regular family is a macro family with locally uniform
bounds** (the statement of `rf_FE_family`; moved here from `RfFamilyFE.lean` since the time
derivatives of all orders, `aug_FE_dt_regular_of`, are part of the class). -/
theorem rf_FE_family_of (B' : Background) {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G)
    (hrot : ∀ s, IsRotInvariant (G s)) :
    IsMacroFamily η (fun s => B'.FE s (G s)) ∧ IsMacroFamilyLoc η (fun s => B'.FE s (G s)) := by
  have hj := rf_contDiff_FE B' hG
  refine ⟨⟨hj, fun s => ⟨⟨?_, fun n => ?_⟩, rf_FE_rot B' (hrot s) s⟩,
    fun j s _ => aug_FE_dt_regular_of B' hG j s⟩,
    ⟨hj, fun T n => (rf_FE_maj B' hG T).2.lintegral_sup_add_lt_top (rf_dtFE_maj B' hG T) n⟩⟩
  · exact (rf_FE_maj B' hG |s|).1 s ⟨neg_abs_le s, le_abs_self s⟩
  · obtain ⟨Ψ, -, hi, hΨ⟩ := (rf_FE_maj B' hG |s|).2 n
    exact lt_of_le_of_lt (lintegral_mono fun X => hΨ s ⟨neg_abs_le s, le_abs_self s⟩ X) hi

end KineticTheory.Landau.Implosion

end
