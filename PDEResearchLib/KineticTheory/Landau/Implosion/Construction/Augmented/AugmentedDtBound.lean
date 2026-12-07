import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.Augmented.AugmentedDtX
import PDEResearchLib.KineticTheory.Landau.Implosion.CollisionEnergy.T81Macro
import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.Augmented.AugmentedDt

/-!
# Construction: bounds on the time derivatives of `F_E(G)` and `P_m G`

The content of `aug_FE_projMicro_dt_bound` (`AugmentedFinal.lean`), for `ν > 0`
(`aug_FE_projMicro_dt_bound_pos`): on `[0, T]`, uniformly over regular families `G`,
`‖∂_s^j F_E(G)‖_{Xⁿ} + ‖∂_s^j P_m G‖_{Yⁿ} ≤ K Σ_{l ≤ j} ‖∂_s^l G‖_{Yⁿ}`.

* `aug_iterDtF_projMicro` — `∂_s^j P_m G = ∂_s^j G − Σᵢ Σ_{p ∈ L_j} (∂_s^{p₁} cᵢ) ∂_s^{p₂} Φᵢ`
  (Leibniz along the lists `augL`, `aug_hasDerivAt_listProd`);
* `aug_mom_lint_le` — `∫ ⟨X⟩^{η+2k}|Dᵏ⟨∂^{q₁}G, ∂^{q₂}Φᵢ⟩_V|² ≤ C Σ_{l ≤ j} ‖∂^l G‖²_{Yⁿ}`
  (`rf_moment_deriv_le` with the Gaussian bounds of all `∂_s^m Φᵢ`, `aug_lint_rfS_le`);
* `aug_FE_lint_le`, `aug_projMicro_Yk_le` — the squared bounds; `aug_FE_projMicro_dt_bound_pos`.
-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos bracket_rpow_nonneg)
open Background.FMAux

/-! ### Leibniz along lists -/

/-- If `∀ k τ, HasDerivAt (a k) (a (k + 1) τ) τ` and `∀ k τ, HasDerivAt (b k) (b (k + 1) τ) τ`,
then the derivative of `fun τ => (L.map fun p => a p.1 τ * b p.2 τ).sum` at `σ` is `((L.flatMap
fun p => [(p.1 + 1, p.2), (p.1, p.2 + 1)]).map fun p => a p.1 σ * b p.2 σ).sum`. -/
theorem aug_hasDerivAt_listProd {a b : ℕ → ℝ → ℝ}
    (ha : ∀ k τ, HasDerivAt (a k) (a (k + 1) τ) τ) (hb : ∀ k τ, HasDerivAt (b k) (b (k + 1) τ) τ)
    (L : List (ℕ × ℕ)) (σ : ℝ) :
    HasDerivAt (fun τ => (L.map fun p => a p.1 τ * b p.2 τ).sum)
      (((L.flatMap fun p => [(p.1 + 1, p.2), (p.1, p.2 + 1)]).map
        fun p => a p.1 σ * b p.2 σ).sum) σ := by
  induction L with
  | nil => simpa using hasDerivAt_const σ (0 : ℝ)
  | cons p L ih =>
    have h := ((ha p.1 σ).fun_mul (hb p.2 σ)).fun_add ih
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_nil, List.sum_nil, add_zero] at h ⊢
    exact h.congr_deriv (by ring)

/-- If `∀ k τ, HasDerivAt (a k) (a (k + 1) τ) τ`, then the derivative of order `j` of `a 0` equals
`a j`. -/
theorem aug_iteratedDeriv_tower {a : ℕ → ℝ → ℝ} (ha : ∀ k τ, HasDerivAt (a k) (a (k + 1) τ) τ)
    (j : ℕ) : iteratedDeriv j (a 0) = a j := by
  induction j with
  | zero => simp
  | succ j ih => funext τ; rw [iteratedDeriv_succ, ih]; exact (ha j τ).deriv

/-- If `F` is jointly smooth in time, position, and velocity, then the derivative of `fun σ =>
iterDtF k F σ X V` at `τ` is `iterDtF (k + 1) F τ X V`. -/
theorem aug_hasDerivAt_iterDtF {F : ℝ → PhaseFn} (hF : PhaseCalc.SmT F) (k : ℕ) (τ : ℝ)
    (X V : Vel 3) : HasDerivAt (fun σ => iterDtF k F σ X V) (iterDtF (k + 1) F τ X V) τ := by
  rw [aug_iterDtF_succ_apply]
  exact (PhaseCalc.hasDerivAt_T (aug_smT_iterDtF hF k) τ X V).differentiableAt.hasDerivAt

/-- `−∂_s^k cᵢ`. -/
def augA (B' : Background) (G : ℝ → PhaseFn) (i : Fin 5) (X : Vel 3) (k : ℕ) (τ : ℝ) : ℝ :=
  -iteratedDeriv k (fun σ => rfCoef B' G i σ X) τ

/-- `∂_s^m Φᵢ`. -/
def augB (B' : Background) (i : Fin 5) (X V : Vel 3) (m : ℕ) (τ : ℝ) : ℝ :=
  iterDtF m (fun σ => B'.basis i σ) τ X V

/-- The candidate for `∂_s^k P_m G`. -/
def augP (B' : Background) (G : ℝ → PhaseFn) (X V : Vel 3) (k : ℕ) (τ : ℝ) : ℝ :=
  iterDtF k G τ X V + ∑ i, ((augL k).map fun p => augA B' G i X p.1 τ * augB B' i X V p.2 τ).sum

/-- If `IsRegularFamily η G`, then the derivative of `augP B' G X V k` at `τ` is `augP B' G X V (k
+ 1) τ`. -/
theorem aug_hasDerivAt_augP (B' : Background) {η : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) (X V : Vel 3) (k : ℕ) (τ : ℝ) :
    HasDerivAt (augP B' G X V k) (augP B' G X V (k + 1) τ) τ := by
  have ha : ∀ i k τ, HasDerivAt (augA B' G i X k) (augA B' G i X (k + 1) τ) τ :=
    fun i k τ => (aug_hasDerivAt_iterDt_coef B' hG i k τ X).neg
  have hb : ∀ i m τ, HasDerivAt (augB B' i X V m) (augB B' i X V (m + 1) τ) τ :=
    fun i m τ => aug_hasDerivAt_iterDtF (SymCalcT.smT_basis B' i) m τ X V
  exact (aug_hasDerivAt_iterDtF hG.1 k τ X V).fun_add
    (HasDerivAt.fun_sum fun i _ => aug_hasDerivAt_listProd (ha i) (hb i) (augL k) τ)

/-- **`∂_s^j P_m G = ∂_s^j G − Σᵢ Σ_{p ∈ L_j} (∂_s^{p₁} cᵢ) ∂_s^{p₂} Φᵢ`**. -/
theorem aug_iterDtF_projMicro (B' : Background) {η : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) (j : ℕ) (s : ℝ) (X V : Vel 3) :
    iterDtF j (fun τ => B'.projMicro τ (G τ)) s X V = iterDtF j G s X V +
      ∑ i, ((augL j).map fun p => -augSum B' G i (augL p.1) s X *
        iterDtF p.2 (fun τ => B'.basis i τ) s X V).sum := by
  have h0 : augP B' G X V 0 = fun τ => B'.projMicro τ (G τ) X V := by
    funext τ
    simp [augP, augA, augB, augL, iterDtF, Background.projMicro, Background.projMacro, rfCoef,
      sub_eq_add_neg, Finset.sum_neg_distrib]
  have h := aug_iteratedDeriv_tower (aug_hasDerivAt_augP B' hG X V) j
  rw [h0] at h
  show iteratedDeriv j (fun τ => B'.projMicro τ (G τ) X V) s = _
  rw [h]
  simp only [augP, augA, augB, aug_iterDt_coef B' hG _ _ X]

/-! ### Smoothness -/

/-- If `∀ t, PhaseCalc.Sm (h t)`, then `fun X V => (L.map fun t => h t X V).sum` is jointly
smooth. -/
theorem aug_sm_listSum {ι : Type*} (L : List ι) (h : ι → PhaseFn)
    (hs : ∀ t, PhaseCalc.Sm (h t)) : PhaseCalc.Sm (fun X V => (L.map fun t => h t X V).sum) := by
  have : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => (L.map fun t => h t p.1 p.2).sum) := by
    induction L with
    | nil => simpa using contDiff_const
    | cons u L ih' =>
      simpa using ContDiff.add (f := fun p : Vel 3 × Vel 3 => h u p.1 p.2) (hs u) ih'
  exact this

/-- If `∀ t, PhaseCalc.Sm (h t)`, then `(fun X V => ∑ i, h i X V)` is jointly smooth. -/
theorem aug_sm_finSum (h : Fin 5 → PhaseFn) (hs : ∀ t, PhaseCalc.Sm (h t)) :
    PhaseCalc.Sm (fun X V => ∑ i, h i X V) := by
  have : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => ∑ i, h i p.1 p.2) :=
    ContDiff.sum fun i _ => hs i
  exact this

/-- If `∀ t, PhaseCalc.Sm (h t)`, then `B'.YkNormSq Wt s ν n η (fun X V => ∑ i, h i X V)` is
bounded above by `2 ^ 5 * ∑ i, B'.YkNormSq Wt s ν n η (h i)`. -/
theorem aug_Yk_finSum_le (B' : Background) (Wt : SpatialWeight) (s ν : ℝ) (n : ℕ) (η : ℝ)
    (h : Fin 5 → PhaseFn) (hs : ∀ t, PhaseCalc.Sm (h t)) :
    B'.YkNormSq Wt s ν n η (fun X V => ∑ i, h i X V) ≤
      2 ^ 5 * ∑ i, B'.YkNormSq Wt s ν n η (h i) := by
  have e : (fun X V => ∑ i, h i X V) = fun X V => ((List.finRange 5).map fun i => h i X V).sum :=
    funext fun X => funext fun V => Fin.sum_univ_def _
  rw [e, Fin.sum_univ_def]
  simpa using aug_Yk_listSum_le B' Wt s ν n η (List.finRange 5) h hs

/-! ### The moments -/

/-- If `c` is smooth, then the map `fun X => bracket X ^ (η + 2 * (k : ℝ)) * ‖iteratedFDeriv ℝ k c
X‖ ^ 2` is continuous. -/
theorem aug_continuous_wD {c : Vel 3 → ℝ} (hc : ContDiff ℝ ∞ c) (η : ℝ) (k : ℕ) :
    Continuous fun X => bracket X ^ (η + 2 * (k : ℝ)) * ‖iteratedFDeriv ℝ k c X‖ ^ 2 := by
  have cJ : Continuous fun X : Vel 3 => bracket X := by unfold bracket; fun_prop
  exact (cJ.rpow_const fun X => Or.inl (bracket_pos X).ne').mul
    ((hc.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2)

/-- `Σ_{l ≤ j} ‖∂_s^l G(s)‖²_{Yⁿ_η}`. -/
def augZ (B' : Background) (Wt : SpatialWeight) (ν : ℝ) (n j : ℕ) (η : ℝ) (G : ℝ → PhaseFn)
    (s : ℝ) : ℝ≥0∞ :=
  ∑ l ∈ Finset.range (j + 1), B'.YkNormSq Wt s ν n η (iterDtF l G s)

/-- If `l ≤ j`, then `B'.YkNormSq Wt s ν n η (iterDtF l G s)` is bounded above by `augZ B' Wt ν n
j η G s`. -/
theorem aug_le_augZ (B' : Background) (Wt : SpatialWeight) (ν : ℝ) (n j : ℕ) (η : ℝ)
    (G : ℝ → PhaseFn) (s : ℝ) {l : ℕ} (hl : l ≤ j) :
    B'.YkNormSq Wt s ν n η (iterDtF l G s) ≤ augZ B' Wt ν n j η G s :=
  Finset.single_le_sum (f := fun l => B'.YkNormSq Wt s ν n η (iterDtF l G s))
    (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))

/-- **Weighted `L²` bounds for the moments** `⟨∂_s^{q₁} G, ∂_s^{q₂} Φᵢ⟩_V`, uniformly over smooth
families and `s ∈ [0, T]`. -/
theorem aug_mom_lint_le (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν) (B' : Background)
    (n j : ℕ) (η T : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ G : ℝ → PhaseFn, IsRegularFamily η G → ∀ s ∈ Icc 0 T,
      ∀ (i : Fin 5) (q : ℕ × ℕ), q.1 ≤ j → q.2 ≤ j → ∀ k ≤ n,
        ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) *
          ‖iteratedFDeriv ℝ k (fun X => augMom B' G i q s X) X‖ ^ 2) ≤
          C * augZ B' Wt ν n j η G s := by
  have hbasis := fun (i : Fin 5) (m : ℕ) (α β : MI) => SymCalcT.basis_iterDt_bound B' |T| i m α β
  choose Kb ab hKb hab hbb using hbasis
  have hmom := fun (i : Fin 5) (m k : ℕ) => rf_moment_deriv_le B' η k (fun α => Kb i m α 0)
    (fun α => ab i m α 0) (fun α => hab i m α 0)
  choose Cm hCm hCmb using hmom
  obtain ⟨Cy, hCy, hCyb⟩ := aug_lint_rfS_le Wt hν n η
  set Cmax : ℝ≥0∞ := ∑ i : Fin 5, ∑ m ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (n + 1),
    Cm i m k with hCmax
  have hCmax : Cmax < ⊤ := ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun m _ =>
    ENNReal.sum_lt_top.2 fun k _ => hCm i m k
  refine ⟨Cmax * Cy, ENNReal.mul_lt_top hCmax hCy, fun G hG s hs i q hq1 hq2 k hk => ?_⟩
  have hsT : s ∈ Icc (-|T|) |T| := ⟨by linarith [hs.1, abs_nonneg T], hs.2.trans (le_abs_self T)⟩
  have hle : Cm i q.2 k ≤ Cmax := by
    have h1 : Cm i q.2 k ≤ ∑ k ∈ Finset.range (n + 1), Cm i q.2 k :=
      Finset.single_le_sum (f := fun k => Cm i q.2 k) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by omega))
    have h2 : ∑ k ∈ Finset.range (n + 1), Cm i q.2 k ≤
        ∑ m ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (n + 1), Cm i m k :=
      Finset.single_le_sum (f := fun m => ∑ k ∈ Finset.range (n + 1), Cm i m k)
        (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
    have h3 : ∑ m ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (n + 1), Cm i m k ≤ Cmax :=
      Finset.single_le_sum (f := fun i => ∑ m ∈ Finset.range (j + 1),
        ∑ k ∈ Finset.range (n + 1), Cm i m k) (fun _ _ => zero_le) (Finset.mem_univ i)
    exact h1.trans (h2.trans h3)
  have hreg := (hG.iterDt q.1).isPhaseRegular s
  have hpt : ∀ X : Vel 3, ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) *
      ‖iteratedFDeriv ℝ k (fun X => augMom B' G i q s X) X‖ ^ 2) ≤
      Cm i q.2 k * rfS η n (iterDtF q.1 G s) X := by
    intro X
    refine (hCmb i q.2 k (iterDtF q.1 G s) (iterDtF q.2 (fun τ => B'.basis i τ) s) hreg
      (rf_sm_iterDt_basis B' i q.2 s) (fun α X V => hbb i q.2 α 0 s hsT X V) X).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    unfold rfS
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => PhaseCalc.mem_miPairs.2
      ((PhaseCalc.mem_miPairs.1 hp).trans hk)) fun _ _ _ => zero_le
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) *
        ‖iteratedFDeriv ℝ k (fun X => augMom B' G i q s X) X‖ ^ 2)
      ≤ ∫⁻ X, Cm i q.2 k * rfS η n (iterDtF q.1 G s) X := lintegral_mono hpt
    _ = Cm i q.2 k * ∫⁻ X, rfS η n (iterDtF q.1 G s) X :=
        lintegral_const_mul' _ _ (hCm i q.2 k).ne
    _ ≤ Cmax * (Cy * B'.YkNormSq Wt s ν n η (iterDtF q.1 G s)) :=
        mul_le_mul' hle (hCyb B' s _ hreg.1)
    _ ≤ Cmax * (Cy * augZ B' Wt ν n j η G s) := by
        gcongr; exact aug_le_augZ B' Wt ν n j η G s hq1
    _ = Cmax * Cy * augZ B' Wt ν n j η G s := by ring

/-! ### `∂_s^j F_E(G)` -/

/-- `augXD n η W X` equals `ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n W
X‖ ^ 2) + ENNReal.ofReal (bracket X ^ (η + 2 * ((0 : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ 0 W X‖ ^ 2)`. -/
theorem aug_augXD_eq (n : ℕ) (η : ℝ) (W : MacroField) (X : Vel 3) :
    augXD n η W X = ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n W X‖ ^ 2) +
      ENNReal.ofReal (bracket X ^ (η + 2 * ((0 : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ 0 W X‖ ^ 2) := by
  simp [augXD, norm_iteratedFDeriv_zero]

/-- The weighted derivative bound of a finite combination `Σ_u m_u w_u`. -/
theorem aug_wD_fsum_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}
    (S : Finset ι) (m : ι → Vel 3 → ℝ) (w : ι → F) (hm : ∀ u, ContDiff ℝ ∞ (m u)) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ u ∈ S, ‖w u‖ ^ 2 ≤ R) (η : ℝ) (k : ℕ) (X : Vel 3) :
    ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) *
      ‖iteratedFDeriv ℝ k (fun Y => ∑ u ∈ S, m u Y • w u) X‖ ^ 2) ≤
      ENNReal.ofReal ((S.card : ℝ) * R) * ∑ u ∈ S,
        ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) * ‖iteratedFDeriv ℝ k (m u) X‖ ^ 2) := by
  have hw := bracket_rpow_nonneg X (η + 2 * (k : ℝ))
  have h := aug_norm_iteratedFDeriv_fsum_sq S m w hm k X
  have h2 : ‖iteratedFDeriv ℝ k (fun Y => ∑ u ∈ S, m u Y • w u) X‖ ^ 2 ≤
      (S.card : ℝ) * R * ∑ u ∈ S, ‖iteratedFDeriv ℝ k (m u) X‖ ^ 2 := by
    calc _ ≤ (S.card : ℝ) * ∑ u ∈ S, ‖w u‖ ^ 2 * ‖iteratedFDeriv ℝ k (m u) X‖ ^ 2 := h
      _ ≤ (S.card : ℝ) * ∑ u ∈ S, R * ‖iteratedFDeriv ℝ k (m u) X‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu =>
            mul_le_mul_of_nonneg_right (hR u hu) (sq_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by ring
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => mul_nonneg hw (sq_nonneg _)),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  calc bracket X ^ (η + 2 * (k : ℝ)) *
        ‖iteratedFDeriv ℝ k (fun Y => ∑ u ∈ S, m u Y • w u) X‖ ^ 2
      ≤ bracket X ^ (η + 2 * (k : ℝ)) *
          ((S.card : ℝ) * R * ∑ u ∈ S, ‖iteratedFDeriv ℝ k (m u) X‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hw
    _ = _ := by ring

/-- Each pair of derivative orders in the augmented list sums to the total order. -/
theorem augL_add : ∀ (j : ℕ), ∀ p ∈ augL j, p.1 + p.2 = j
  | 0, p, hp => by simp [augL] at hp; simp [hp]
  | j + 1, p, hp => by
    simp only [augL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    have := augL_add j q hq
    rcases hpq with rfl | rfl <;> simp <;> omega

/-- If `c` is smooth, then the map `fun X => ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) *
‖iteratedFDeriv ℝ k c X‖ ^ 2)` is measurable. -/
theorem aug_meas_wD {c : Vel 3 → ℝ} (hc : ContDiff ℝ ∞ c) (η : ℝ) (k : ℕ) :
    Measurable fun X => ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) *
      ‖iteratedFDeriv ℝ k c X‖ ^ 2) :=
  (aug_continuous_wD hc η k).measurable.ennreal_ofReal

/-- **`∫ ⟨X⟩^η (⟨X⟩^{2n}|Dⁿ ∂_s^j F_E(G)|² + |∂_s^j F_E(G)|²) ≤ C Σ_{l ≤ j} ‖∂_s^l G‖²_{Yⁿ}`**,
uniformly over regular families and `s ∈ [0, T]`. -/
theorem aug_FE_lint_le (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν) (B' : Background)
    (n j : ℕ) (η T : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ G : ℝ → PhaseFn, IsRegularFamily η G → ∀ s ∈ Icc 0 T,
      ∫⁻ X, augXD n η (iterDtW j (fun τ => B'.FE τ (G τ)) s) X ≤
        C * augZ B' Wt ν n j η G s := by
  obtain ⟨C, hC, hCb⟩ := aug_mom_lint_le Wt hν B' n j η T
  obtain ⟨N, hN⟩ : ∃ N, N = (augL j).length := ⟨_, rfl⟩
  set R : ℝ := ∑ i, ‖rfW i‖ ^ 2 with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hRi : ∀ u ∈ (Finset.univ : Finset (Fin 5 × Fin (augL j).length)), ‖rfW u.1‖ ^ 2 ≤ R :=
    fun u _ => Finset.single_le_sum (f := fun i => ‖rfW i‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ u.1)
  set M : ℝ≥0∞ := ENNReal.ofReal
    (((Finset.univ : Finset (Fin 5 × Fin (augL j).length)).card : ℝ) * R) with hM
  refine ⟨M * ((Finset.univ : Finset (Fin 5 × Fin (augL j).length)).card * (2 * C)),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (ENNReal.mul_lt_top (by simp) hC)), fun G hG s hs => ?_⟩
  have hsT : s ∈ Icc (-|T|) |T| := ⟨by linarith [hs.1, abs_nonneg T], hs.2.trans (le_abs_self T)⟩
  have hsm : ∀ u : Fin 5 × Fin (augL j).length,
      ContDiff ℝ ∞ (fun X => augMom B' G u.1 (augL j)[u.2] s X) :=
    fun u => (aug_mom_maj B' hG u.1 _ |T|).1 s hsT
  have hW : iterDtW j (fun τ => B'.FE τ (G τ)) s = fun X =>
      ∑ u : Fin 5 × Fin (augL j).length, augMom B' G u.1 (augL j)[u.2] s X • rfW u.1 := by
    funext X
    rw [aug_iterDtW_FE B' hG j s X, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [augSum, ← Fin.sum_univ_fun_getElem, Finset.sum_smul]
    rfl
  have hint : ∀ (u : Fin 5 × Fin (augL j).length) (k : ℕ), k ≤ n →
      ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) *
        ‖iteratedFDeriv ℝ k (fun X => augMom B' G u.1 (augL j)[u.2] s X) X‖ ^ 2) ≤
        C * augZ B' Wt ν n j η G s := by
    intro u k hk
    have hp : ((augL j)[u.2]).1 + ((augL j)[u.2]).2 = j := augL_add j _ (List.getElem_mem u.2.2)
    exact hCb G hG s hs u.1 _ (by omega) (by omega) k hk
  rw [hW]
  calc ∫⁻ X, augXD n η (fun X => ∑ u : Fin 5 × Fin (augL j).length,
        augMom B' G u.1 (augL j)[u.2] s X • rfW u.1) X
      ≤ ∫⁻ X, M * ((∑ u : Fin 5 × Fin (augL j).length, ENNReal.ofReal
          (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n
            (fun X => augMom B' G u.1 (augL j)[u.2] s X) X‖ ^ 2)) +
        (∑ u : Fin 5 × Fin (augL j).length, ENNReal.ofReal
          (bracket X ^ (η + 2 * ((0 : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ 0
            (fun X => augMom B' G u.1 (augL j)[u.2] s X) X‖ ^ 2))) := by
        refine lintegral_mono fun X => ?_
        rw [aug_augXD_eq, mul_add]
        exact add_le_add (aug_wD_fsum_le _ _ _ hsm hR0 hRi η n X)
          (aug_wD_fsum_le _ _ _ hsm hR0 hRi η 0 X)
    _ = M * ((∑ u : Fin 5 × Fin (augL j).length, ∫⁻ X, ENNReal.ofReal
          (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n
            (fun X => augMom B' G u.1 (augL j)[u.2] s X) X‖ ^ 2)) +
        (∑ u : Fin 5 × Fin (augL j).length, ∫⁻ X, ENNReal.ofReal
          (bracket X ^ (η + 2 * ((0 : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ 0
            (fun X => augMom B' G u.1 (augL j)[u.2] s X) X‖ ^ 2))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (Finset.measurable_sum _ fun u _ => aug_meas_wD (hsm u) η n),
          lintegral_finsetSum _ fun u _ => aug_meas_wD (hsm u) η n,
          lintegral_finsetSum _ fun u _ => aug_meas_wD (hsm u) η 0]
    _ ≤ M * ((∑ _u : Fin 5 × Fin (augL j).length, C * augZ B' Wt ν n j η G s) +
        (∑ _u : Fin 5 × Fin (augL j).length, C * augZ B' Wt ν n j η G s)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le
        · exact Finset.sum_le_sum fun u _ => hint u n le_rfl
        · exact Finset.sum_le_sum fun u _ => hint u 0 (Nat.zero_le n)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ### `∂_s^j P_m G` -/

/-- If `∀ t ∈ L, f t ≤ b`, then `(L.map f).sum` is bounded above by `L.length * b`. -/
theorem aug_listSum_le {ι : Type*} (L : List ι) (f : ι → ℝ≥0∞) (b : ℝ≥0∞)
    (h : ∀ t ∈ L, f t ≤ b) : (L.map f).sum ≤ L.length * b := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    rw [add_mul, one_mul, add_comm ((L.length : ℝ≥0∞) * b)]
    exact add_le_add (h t List.mem_cons_self) (ih fun u hu => h u (List.mem_cons_of_mem t hu))

/-- **`‖∂_s^j P_m G‖²_{Yⁿ} ≤ C Σ_{l ≤ j} ‖∂_s^l G‖²_{Yⁿ}`**, uniformly over regular families and
`s ∈ [0, T]`. -/
theorem aug_projMicro_Yk_le (Wt : SpatialWeight) {ν : ℝ} (hν : 0 < ν) (B' : Background)
    (n j : ℕ) (η T : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ G : ℝ → PhaseFn, IsRegularFamily η G → ∀ s ∈ Icc 0 T,
      B'.YkNormSq Wt s ν n η (iterDtF j (fun τ => B'.projMicro τ (G τ)) s) ≤
        C * augZ B' Wt ν n j η G s := by
  obtain ⟨C, hC, hCb⟩ := aug_mom_lint_le Wt hν B' n j η T
  have hbasis := fun (i : Fin 5) (m : ℕ) (α β : MI) => SymCalcT.basis_iterDt_bound B' |T| i m α β
  choose Kb ab hKb hab hbb using hbasis
  obtain ⟨KC, -, hKC⟩ := SymCalcT.Cs_upper_T B' |T|
  have hprod := fun (i : Fin 5) (m : ℕ) =>
    aug_Yk_mulX_le Wt ν n η (Kb i m) (ab i m) (hab i m) KC
  choose Cp hCp hCpb using hprod
  set Lm : ℝ≥0∞ := ∑ k ∈ Finset.range (j + 1), ((augL k).length : ℝ≥0∞) with hLm
  set CP : ℝ≥0∞ := ∑ i : Fin 5, ∑ m ∈ Finset.range (j + 1), Cp i m with hCP
  set D : ℝ≥0∞ := CP * (Lm * (((n + 1 : ℕ) : ℝ≥0∞) * (Lm * C))) with hD
  set E : ℝ≥0∞ := 2 + 2 * (2 ^ 5 * (5 * (2 ^ (augL j).length * ((augL j).length * D))))
    with hE
  have hLm : Lm < ⊤ := ENNReal.sum_lt_top.2 fun k _ => by simp
  have hCPt : CP < ⊤ := ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun m _ => hCp i m
  have hDt : D < ⊤ := ENNReal.mul_lt_top hCPt (ENNReal.mul_lt_top hLm
    (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top hLm hC)))
  refine ⟨E, ?_, fun G hG s hs => ?_⟩
  · simp only [hE]
    exact ENNReal.add_lt_top.2 ⟨by simp, ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top
      (by simp) (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp)
        (ENNReal.mul_lt_top (by simp) hDt))))⟩
  have hsT : s ∈ Icc (-|T|) |T| := ⟨by linarith [hs.1, abs_nonneg T], hs.2.trans (le_abs_self T)⟩
  set Z := augZ B' Wt ν n j η G s with hZ
  -- the coefficient `cᵢ^{(k)}` and the leaves
  have hsm : ∀ (i : Fin 5) (k : ℕ) (t : Fin (augL k).length),
      ContDiff ℝ ∞ (fun X => augMom B' G i (augL k)[t] s X) :=
    fun i k t => (aug_mom_maj B' hG i _ |T|).1 s hsT
  have hcs : ∀ (i : Fin 5) (k : ℕ), (fun X => augSum B' G i (augL k) s X) = fun X =>
      ∑ t : Fin (augL k).length, augMom B' G i (augL k)[t] s X • (1 : ℝ) := by
    intro i k; funext X; rw [augSum, ← Fin.sum_univ_fun_getElem]; simp
  have hc : ∀ (i : Fin 5) (k : ℕ), ContDiff ℝ ∞ (fun X => -augSum B' G i (augL k) s X) := by
    intro i k
    have h : ContDiff ℝ ∞ (fun X => augSum B' G i (augL k) s X) := by
      rw [hcs i k]; exact ContDiff.sum fun t _ => (hsm i k t).smul contDiff_const
    exact h.neg
  have hleafS : ∀ (i : Fin 5) (p : ℕ × ℕ), PhaseCalc.Sm (fun X V =>
      -augSum B' G i (augL p.1) s X * iterDtF p.2 (fun τ => B'.basis i τ) s X V) :=
    fun i p => ((hc i p.1).comp contDiff_fst).mul (rf_sm_iterDt_basis B' i p.2 s)
  have hleaf : ∀ (i : Fin 5) (p : ℕ × ℕ), p ∈ augL j → B'.YkNormSq Wt s ν n η (fun X V =>
      -augSum B' G i (augL p.1) s X * iterDtF p.2 (fun τ => B'.basis i τ) s X V) ≤ D * Z := by
    intro i p hp
    have hp12 := augL_add j p hp
    have h1 := hCpb i p.2 B' s (fun X => hKC s hsT X) (iterDtF p.2 (fun τ => B'.basis i τ) s)
      (rf_sm_iterDt_basis B' i p.2 s) (fun α β X V => hbb i p.2 α β s hsT X V) _ (hc i p.1)
    have h2 : ∀ (k : ℕ) (X : Vel 3), ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) *
        ‖iteratedFDeriv ℝ k (fun X => -augSum B' G i (augL p.1) s X) X‖ ^ 2) ≤
        ((augL p.1).length : ℝ≥0∞) * ∑ t : Fin (augL p.1).length,
          ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) *
            ‖iteratedFDeriv ℝ k (fun X => augMom B' G i (augL p.1)[t] s X) X‖ ^ 2) := by
      intro k X
      have e : ‖iteratedFDeriv ℝ k (fun X => -augSum B' G i (augL p.1) s X) X‖ =
          ‖iteratedFDeriv ℝ k (fun X => ∑ t : Fin (augL p.1).length,
            augMom B' G i (augL p.1)[t] s X • (1 : ℝ)) X‖ := by
        rw [← hcs i p.1]
        show ‖iteratedFDeriv ℝ k (-(fun X => augSum B' G i (augL p.1) s X)) X‖ = _
        rw [iteratedFDeriv_neg_apply, norm_neg]
      rw [e]
      have h := aug_wD_fsum_le Finset.univ _ (fun _ => (1 : ℝ)) (hsm i p.1) zero_le_one
        (fun _ _ => by simp) η k X
      simpa [Finset.card_univ, Fintype.card_fin] using h
    have hint : ∀ k ∈ Finset.range (n + 1), ∀ t : Fin (augL p.1).length,
        ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) *
          ‖iteratedFDeriv ℝ k (fun X => augMom B' G i (augL p.1)[t] s X) X‖ ^ 2) ≤ C * Z := by
      intro k hk t
      have hq : ((augL p.1)[t]).1 + ((augL p.1)[t]).2 = p.1 :=
        augL_add p.1 _ (List.getElem_mem t.2)
      exact hCb G hG s hs i _ (by omega) (by omega) k (by simp at hk; omega)
    have hCpi : Cp i p.2 ≤ CP := by
      have h1 : Cp i p.2 ≤ ∑ m ∈ Finset.range (j + 1), Cp i m :=
        Finset.single_le_sum (f := fun m => Cp i m) (fun _ _ => zero_le)
          (Finset.mem_range.2 (by omega))
      exact h1.trans (Finset.single_le_sum (f := fun i => ∑ m ∈ Finset.range (j + 1), Cp i m)
        (fun _ _ => zero_le) (Finset.mem_univ i))
    have hLp : ((augL p.1).length : ℝ≥0∞) ≤ Lm :=
      Finset.single_le_sum (f := fun k => ((augL k).length : ℝ≥0∞)) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by omega))
    calc _ ≤ Cp i p.2 * ∫⁻ X, ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal
          (bracket X ^ (η + 2 * (k : ℝ)) *
            ‖iteratedFDeriv ℝ k (fun X => -augSum B' G i (augL p.1) s X) X‖ ^ 2) := h1
      _ ≤ Cp i p.2 * ∫⁻ X, ∑ k ∈ Finset.range (n + 1),
          ((augL p.1).length : ℝ≥0∞) * ∑ t : Fin (augL p.1).length,
            ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) *
              ‖iteratedFDeriv ℝ k (fun X => augMom B' G i (augL p.1)[t] s X) X‖ ^ 2) := by
          gcongr with X k hk
          exact h2 k X
      _ = Cp i p.2 * (((augL p.1).length : ℝ≥0∞) * ∑ k ∈ Finset.range (n + 1),
          ∑ t : Fin (augL p.1).length, ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (k : ℝ)) *
            ‖iteratedFDeriv ℝ k (fun X => augMom B' G i (augL p.1)[t] s X) X‖ ^ 2)) := by
          congr 1
          rw [lintegral_finsetSum _ fun k _ => (Finset.measurable_sum
            (Finset.univ : Finset (Fin (augL p.1).length)) fun t _ =>
              aug_meas_wD (hsm i p.1 t) η k).const_mul _, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
            lintegral_finsetSum _ fun t _ => aug_meas_wD (hsm i p.1 t) η k]
      _ ≤ Cp i p.2 * (((augL p.1).length : ℝ≥0∞) * ∑ _k ∈ Finset.range (n + 1),
          ∑ _t : Fin (augL p.1).length, C * Z) := by
          gcongr with k hk t
          exact hint k hk t
      _ = Cp i p.2 * (((augL p.1).length : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞) *
          (((augL p.1).length : ℝ≥0∞) * (C * Z)))) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ CP * (Lm * (((n + 1 : ℕ) : ℝ≥0∞) * (Lm * (C * Z)))) := by gcongr
      _ = D * Z := by simp only [hD]; ring
  -- the sums
  have hg : ∀ i : Fin 5, B'.YkNormSq Wt s ν n η (fun X V => ((augL j).map fun p =>
      -augSum B' G i (augL p.1) s X * iterDtF p.2 (fun τ => B'.basis i τ) s X V).sum) ≤
      2 ^ (augL j).length * ((augL j).length * (D * Z)) := by
    intro i
    refine (aug_Yk_listSum_le B' Wt s ν n η (augL j) _ (hleafS i)).trans ?_
    gcongr
    exact aug_listSum_le _ _ _ fun p hp => hleaf i p hp
  have hsum : B'.YkNormSq Wt s ν n η (fun X V => ∑ i, ((augL j).map fun p =>
      -augSum B' G i (augL p.1) s X * iterDtF p.2 (fun τ => B'.basis i τ) s X V).sum) ≤
      2 ^ 5 * (5 * (2 ^ (augL j).length * ((augL j).length * (D * Z)))) := by
    refine (aug_Yk_finSum_le B' Wt s ν n η _ fun i => aug_sm_listSum _ _ (hleafS i)).trans ?_
    gcongr
    refine (Finset.sum_le_sum fun i _ => hg i).trans (le_of_eq ?_)
    simp [Finset.sum_const, nsmul_eq_mul]
  have e : iterDtF j (fun τ => B'.projMicro τ (G τ)) s = fun X V => iterDtF j G s X V +
      ∑ i, ((augL j).map fun p => -augSum B' G i (augL p.1) s X *
        iterDtF p.2 (fun τ => B'.basis i τ) s X V).sum :=
    funext fun X => funext fun V => aug_iterDtF_projMicro B' hG j s X V
  rw [e]
  calc _ ≤ 2 * B'.YkNormSq Wt s ν n η (iterDtF j G s) + 2 * B'.YkNormSq Wt s ν n η
        (fun X V => ∑ i, ((augL j).map fun p => -augSum B' G i (augL p.1) s X *
          iterDtF p.2 (fun τ => B'.basis i τ) s X V).sum) :=
        YkNormSq_add_le B' Wt s ν n η ((hG.iterDt j).isPhaseRegular s).1
          (aug_sm_finSum _ fun i => aug_sm_listSum _ _ (hleafS i))
    _ ≤ 2 * Z + 2 * (2 ^ 5 * (5 * (2 ^ (augL j).length * ((augL j).length * (D * Z))))) := by
        gcongr
        exact aug_le_augZ B' Wt ν n j η G s le_rfl
    _ = E * Z := by simp only [hE]; ring

/-! ### The bound -/

/-- **`aug_FE_projMicro_dt_bound` for `ν > 0`**: on `[0, T]`, uniformly over regular families,
`‖∂_s^j F_E(G)‖_{Xⁿ_{η̄}} + ‖∂_s^j P_m G‖_{Yⁿ_{η̄}} ≤ K Σ_{l ≤ j} ‖∂_s^l G‖_{Yⁿ_{η̄}}`. -/
theorem aug_FE_projMicro_dt_bound_pos (B : Background) (Wt : SpatialWeight) (ϖ : ℕ → ℝ → ℝ)
    {ν : ℝ} (hν : 0 < ν) {B' : Background} (hB : B.Sibling B') (n j : ℕ) (T : ℝ) :
    ∃ (n' : ℕ) (K : ℝ), ∀ G : ℝ → PhaseFn, IsRegularFamily (etaBar B.r) G → ∀ s ∈ Icc 0 T,
      XnNorm Wt n (etaBar B.r) (ϖ n (etaBar B.r))
          (iterDtW j (fun τ => B'.FE τ (G τ)) s) +
        B'.YkNorm Wt s ν n (etaBar B.r) (iterDtF j (fun τ => B'.projMicro τ (G τ)) s) ≤
      K * ∑ i ∈ Finset.range (j + 1), B'.YkNorm Wt s ν n' (etaBar B.r) (iterDtF i G s) := by
  obtain ⟨C1, hC1, hC1b⟩ := aug_FE_lint_le Wt hν B' n j (etaBar B.r) T
  obtain ⟨C2, hC2, hC2b⟩ := aug_projMicro_Yk_le Wt hν B' n j (etaBar B.r) T
  obtain ⟨CX, hCX0, hCXb⟩ := aug_XnInner_le Wt n (etaBar B.r) (ϖ n (etaBar B.r))
  refine ⟨n, √(CX * C1.toReal) + √C2.toReal, fun G hG s hs => ?_⟩
  have hfin : ∀ l, B'.YkNormSq Wt s ν n (etaBar B.r) (iterDtF l G s) ≠ ⊤ := fun l =>
    (lwp_YkNormSq_lt_top B Wt ν n (etaBar B.r) B' hB s hs.1 _
      ((hG.iterDt l).isPhaseRegular s)).ne
  set Z := augZ B' Wt ν n j (etaBar B.r) G s with hZdef
  have hZ : Z ≠ ⊤ := by
    simp only [hZdef, augZ]
    exact (ENNReal.sum_lt_top.2 fun l _ => (hfin l).lt_top).ne
  have hX := hCXb _ (aug_FE_dt_regular_of B' hG j s).1 (C1 * Z)
    (ENNReal.mul_ne_top hC1.ne hZ) (hC1b G hG s hs)
  have hY : (B'.YkNormSq Wt s ν n (etaBar B.r)
      (iterDtF j (fun τ => B'.projMicro τ (G τ)) s)).toReal ≤ (C2 * Z).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top hC2.ne hZ) (hC2b G hG s hs)
  have hZr : Z.toReal = ∑ l ∈ Finset.range (j + 1),
      (B'.YkNormSq Wt s ν n (etaBar B.r) (iterDtF l G s)).toReal := by
    simp only [hZdef, augZ]
    exact ENNReal.toReal_sum fun l _ => hfin l
  have hsq : √Z.toReal ≤ ∑ l ∈ Finset.range (j + 1),
      B'.YkNorm Wt s ν n (etaBar B.r) (iterDtF l G s) := by
    rw [hZr]
    exact T81.sqrt_sum_le_sum_sqrt _ _ fun l => ENNReal.toReal_nonneg
  unfold XnNorm Background.YkNorm at *
  calc √(XnInner Wt n (etaBar B.r) (ϖ n (etaBar B.r)) (iterDtW j (fun τ => B'.FE τ (G τ)) s)
        (iterDtW j (fun τ => B'.FE τ (G τ)) s)) + √(B'.YkNormSq Wt s ν n (etaBar B.r)
          (iterDtF j (fun τ => B'.projMicro τ (G τ)) s)).toReal
      ≤ √(CX * (C1 * Z).toReal) + √((C2 * Z).toReal) :=
        add_le_add (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY)
    _ = (√(CX * C1.toReal) + √C2.toReal) * √Z.toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_assoc,
          Real.sqrt_mul (mul_nonneg hCX0 ENNReal.toReal_nonneg),
          Real.sqrt_mul ENNReal.toReal_nonneg]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

end KineticTheory.Landau.Implosion

end
