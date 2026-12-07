import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.Augmented.AugmentedDtY
import PDEResearchLib.KineticTheory.Implosion.Calculus.Density
import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.Norms

/-!
# Construction: `Xⁿ` from weighted derivative bounds; sums in `Yⁿ`

Auxiliary for `aug_FE_projMicro_dt_bound` (`AugmentedFinal.lean`).

* `aug_XnInner_le` — `⟨W, W⟩_{Xⁿ_η} ≤ C ∫ (⟨X⟩^{η+2n}|DⁿW|² + ⟨X⟩^η|W|²) dX`
  (`CutoffDensity.abs_topPair_le`, `φ₁ ≲ ⟨X⟩`);
* `aug_norm_iteratedFDeriv_fsum_sq` — `|Dᵏ Σ_u m_u w_u|² ≤ #S Σ_u |w_u|² |Dᵏ m_u|²`;
* `aug_Yk_listSum_le` — `‖Σ_{t ∈ L} h_t‖²_{Yⁿ} ≤ 2^{|L|} Σ_{t ∈ L} ‖h_t‖²_{Yⁿ}`.
-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos bracket_rpow_nonneg)
open Background.FMAux

/-! ### `Xⁿ` -/

/-- The weighted integrand bounding `‖W‖²_{Xⁿ_η}`. -/
def augXD (n : ℕ) (η : ℝ) (W : MacroField) (X : Vel 3) : ℝ≥0∞ :=
  ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n W X‖ ^ 2) +
    ENNReal.ofReal (bracket X ^ η * ‖W X‖ ^ 2)

/-- The integrand of `⟨W, W⟩_{Xⁿ_η}`. -/
def augXnDens (Wt : SpatialWeight) (n : ℕ) (η ϖ : ℝ) (W : MacroField) (X : Vel 3) : ℝ :=
  bracket X ^ η * (Wt.φ X ^ (2 * n) * topPair n W W X + ϖ * macroPair id id W W X)

/-- The absolute value of `macroPair id id W W X` is bounded above by `4 * ‖W X‖ ^ 2`. -/
theorem aug_macroPair_le (W : MacroField) (X : Vel 3) :
    |macroPair id id W W X| ≤ 4 * ‖W X‖ ^ 2 := by
  have h1 : ‖(W X).1‖ ≤ ‖W X‖ := norm_fst_le _
  have h2 : |(W X).2.1| ≤ ‖W X‖ :=
    (Real.norm_eq_abs _).symm.le.trans ((norm_fst_le _).trans (norm_snd_le _))
  have h3 : |(W X).2.2| ≤ ‖W X‖ :=
    (Real.norm_eq_abs _).symm.le.trans ((norm_snd_le _).trans (norm_snd_le _))
  have e : macroPair id id W W X = ‖(W X).1‖ ^ 2 + (W X).2.1 ^ 2 + 3 / 2 * (W X).2.2 ^ 2 := by
    simp only [macroPair, id, real_inner_self_eq_norm_sq]; ring
  rw [e]
  have a1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have a2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have a3 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs] at a2 a3
  rw [abs_of_nonneg (by positivity)]
  nlinarith

/-- **`Xⁿ` from weighted derivative bounds.** -/
theorem aug_XnInner_le (Wt : SpatialWeight) (n : ℕ) (η ϖ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ A : ℝ≥0∞, A ≠ ⊤ →
      ∫⁻ X, augXD n η W X ≤ A → XnInner Wt n η ϖ W W ≤ C * A.toReal := by
  obtain ⟨c, Cφ, hc, hφ⟩ := Wt.comparable
  set Cp := max Cφ 1
  set A1 := Cp ^ (2 * n) * (12 * 9 ^ n)
  set A2 := 4 * |ϖ|
  refine ⟨max A1 A2, le_trans (by positivity) (le_max_right _ _), fun W hW A hA hint => ?_⟩
  have hpt : ∀ X, ENNReal.ofReal ‖augXnDens Wt n η ϖ W X‖ ≤
      ENNReal.ofReal (max A1 A2) * augXD n η W X := by
    intro X
    have hJ := bracket_pos X
    have hη := bracket_rpow_nonneg X η
    have hφ0 : 0 ≤ Wt.φ X := le_trans (by positivity) (hφ X).1
    have hφle : Wt.φ X ≤ Cp * bracket X :=
      (hφ X).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ.le)
    have hT' : |topPair n W W X| ≤ 12 * 9 ^ n * ‖iteratedFDeriv ℝ n W X‖ ^ 2 := by
      rw [sq]; exact CutoffDensity.abs_topPair_le hW hW n X
    have hφn : Wt.φ X ^ (2 * n) ≤ Cp ^ (2 * n) * bracket X ^ (2 * n) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hφ0 hφle _
    have e2 : bracket X ^ (η + 2 * (n : ℝ)) = bracket X ^ η * bracket X ^ (2 * n) := by
      rw [aug_rpow_split, ← pow_mul, mul_comm n 2]
    have hD : ‖augXnDens Wt n η ϖ W X‖ ≤
        A1 * (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n W X‖ ^ 2) +
          A2 * (bracket X ^ η * ‖W X‖ ^ 2) := by
      rw [augXnDens, Real.norm_eq_abs, abs_mul, abs_of_nonneg hη]
      have hm := aug_macroPair_le W X
      calc bracket X ^ η * |Wt.φ X ^ (2 * n) * topPair n W W X + ϖ * macroPair id id W W X|
          ≤ bracket X ^ η * (Wt.φ X ^ (2 * n) * |topPair n W W X| +
              |ϖ| * |macroPair id id W W X|) := by
            gcongr
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hφ0 _)]
        _ ≤ bracket X ^ η * (Cp ^ (2 * n) * bracket X ^ (2 * n) *
              (12 * 9 ^ n * ‖iteratedFDeriv ℝ n W X‖ ^ 2) +
              |ϖ| * (4 * ‖W X‖ ^ 2)) := by gcongr
        _ = _ := by rw [e2]; ring
    have hA1 : A1 ≤ max A1 A2 := le_max_left _ _
    have hA2 : A2 ≤ max A1 A2 := le_max_right _ _
    rw [augXD, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (le_trans (by positivity) hA2)]
    refine ENNReal.ofReal_le_ofReal (hD.trans ?_)
    have u1 : 0 ≤ bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n W X‖ ^ 2 := by positivity
    have u2 : 0 ≤ bracket X ^ η * ‖W X‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hA1 u1, mul_le_mul_of_nonneg_right hA2 u2]
  have hC0 : 0 ≤ max A1 A2 := le_trans (by positivity) (le_max_right _ _)
  calc XnInner Wt n η ϖ W W ≤ ‖XnInner Wt n η ϖ W W‖ := Real.le_norm_self _
    _ ≤ (∫⁻ X, ENNReal.ofReal ‖augXnDens Wt n η ϖ W X‖).toReal := by
        exact norm_integral_le_lintegral_norm _
    _ ≤ (ENNReal.ofReal (max A1 A2) * A).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) ?_
        calc ∫⁻ X, ENNReal.ofReal ‖augXnDens Wt n η ϖ W X‖
            ≤ ∫⁻ X, ENNReal.ofReal (max A1 A2) * augXD n η W X := lintegral_mono hpt
          _ = ENNReal.ofReal (max A1 A2) * ∫⁻ X, augXD n η W X :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ _ := by gcongr
    _ = max A1 A2 * A.toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]

/-! ### Finite sums -/

/-- `|Dᵏ Σ_u m_u w_u|² ≤ #S Σ_u |w_u|² |Dᵏ m_u|²`. -/
theorem aug_norm_iteratedFDeriv_fsum_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (S : Finset ι) (m : ι → Vel 3 → ℝ) (w : ι → F)
    (hm : ∀ u, ContDiff ℝ ∞ (m u)) (k : ℕ) (X : Vel 3) :
    ‖iteratedFDeriv ℝ k (fun Y => ∑ u ∈ S, m u Y • w u) X‖ ^ 2 ≤
      S.card * ∑ u ∈ S, ‖w u‖ ^ 2 * ‖iteratedFDeriv ℝ k (m u) X‖ ^ 2 := by
  have hsm : ∀ u, ContDiff ℝ ∞ (fun Y => m u Y • w u) := fun u => (hm u).smul contDiff_const
  have e : iteratedFDeriv ℝ k (fun Y => ∑ u ∈ S, m u Y • w u) X =
      ∑ u ∈ S, iteratedFDeriv ℝ k (fun Y => m u Y • w u) X := by
    rw [iteratedFDeriv_sum (fun u _ => (hsm u).of_le (by exact_mod_cast le_top))]
    simp
  have hle : ∀ u, ‖iteratedFDeriv ℝ k (fun Y => m u Y • w u) X‖ ≤
      ‖w u‖ * ‖iteratedFDeriv ℝ k (m u) X‖ := by
    intro u
    have h := (ContinuousLinearMap.toSpanSingleton ℝ (w u)).norm_iteratedFDeriv_comp_left
      (f := m u) (x := X) (n := k) (hm u).contDiffAt (by exact_mod_cast le_top)
    rw [ContinuousLinearMap.norm_toSpanSingleton] at h
    have e2 : (fun Y => m u Y • w u) = (ContinuousLinearMap.toSpanSingleton ℝ (w u)) ∘ m u := by
      funext Y; simp [ContinuousLinearMap.toSpanSingleton_apply]
    rw [e2]; exact h
  rw [e]
  have h1 := norm_sum_le S fun u => iteratedFDeriv ℝ k (fun Y => m u Y • w u) X
  have h2 : ‖∑ u ∈ S, iteratedFDeriv ℝ k (fun Y => m u Y • w u) X‖ ≤
      ∑ u ∈ S, ‖w u‖ * ‖iteratedFDeriv ℝ k (m u) X‖ :=
    h1.trans (Finset.sum_le_sum fun u _ => hle u)
  have h3 := sq_sum_le_card_mul_sum_sq (s := S)
    (f := fun u => ‖w u‖ * ‖iteratedFDeriv ℝ k (m u) X‖)
  calc ‖∑ u ∈ S, iteratedFDeriv ℝ k (fun Y => m u Y • w u) X‖ ^ 2
      ≤ (∑ u ∈ S, ‖w u‖ * ‖iteratedFDeriv ℝ k (m u) X‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ _ := by
        refine h3.trans (le_of_eq ?_)
        congr 1
        exact Finset.sum_congr rfl fun u _ => by ring

/-- `B'.YkNormSq Wt s ν n η (fun _ _ => 0)` vanishes. -/
theorem aug_YkNormSq_zero (B' : Background) (Wt : SpatialWeight) (s ν : ℝ) (n : ℕ) (η : ℝ) :
    B'.YkNormSq Wt s ν n η (fun _ _ => 0) = 0 := by
  have h0 : ∀ l, PhaseCalc.ddL l (fun (_ : Vel 3) (_ : Vel 3) => (0 : ℝ)) = fun _ _ => 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons u l ih => rw [PhaseCalc.ddL_cons, ih]; funext X V; simp [PhaseCalc.dd]
  have hz : PhaseCalc.Sm (fun (_ : Vel 3) (_ : Vel 3) => (0 : ℝ)) := contDiff_const
  unfold Background.YkNormSq
  refine Finset.sum_eq_zero fun p _ => ?_
  have hD : B'.Dab Wt s p.1 p.2 (fun _ _ => 0) = fun _ _ => 0 := by
    funext X V
    simp only [Background.Dab]
    rw [PhaseCalc.pdXV_eq hz, h0]
    simp
  rw [hD]
  simp [YNormSq]

/-- **`‖Σ_{t ∈ L} h_t‖²_{Yⁿ} ≤ 2^{|L|} Σ_{t ∈ L} ‖h_t‖²_{Yⁿ}`** for smooth `h_t`. -/
theorem aug_Yk_listSum_le (B' : Background) (Wt : SpatialWeight) (s ν : ℝ) (n : ℕ) (η : ℝ)
    {ι : Type*} (L : List ι) (h : ι → PhaseFn) (hs : ∀ t, PhaseCalc.Sm (h t)) :
    B'.YkNormSq Wt s ν n η (fun X V => (L.map fun t => h t X V).sum) ≤
      2 ^ L.length * (L.map fun t => B'.YkNormSq Wt s ν n η (h t)).sum := by
  induction L with
  | nil => simp [aug_YkNormSq_zero]
  | cons t L ih =>
    have hsL : PhaseCalc.Sm (fun X V => (L.map fun t => h t X V).sum) := by
      have : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => (L.map fun t => h t p.1 p.2).sum) := by
        clear ih
        induction L with
        | nil => simpa using contDiff_const
        | cons u L ih' =>
          simpa using ContDiff.add (f := fun p : Vel 3 × Vel 3 => h u p.1 p.2) (hs u) ih'
      exact this
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc B'.YkNormSq Wt s ν n η (fun X V => h t X V + (L.map fun t => h t X V).sum)
        ≤ 2 * B'.YkNormSq Wt s ν n η (h t) +
            2 * B'.YkNormSq Wt s ν n η (fun X V => (L.map fun t => h t X V).sum) :=
          YkNormSq_add_le B' Wt s ν n η (hs t) hsL
      _ ≤ 2 * B'.YkNormSq Wt s ν n η (h t) +
            2 * (2 ^ L.length * (L.map fun t => B'.YkNormSq Wt s ν n η (h t)).sum) := by
          gcongr
      _ = 2 * B'.YkNormSq Wt s ν n η (h t) +
            2 ^ (L.length + 1) * (L.map fun t => B'.YkNormSq Wt s ν n η (h t)).sum := by
          rw [pow_succ]; ring
      _ ≤ 2 ^ (L.length + 1) * B'.YkNormSq Wt s ν n η (h t) +
            2 ^ (L.length + 1) * (L.map fun t => B'.YkNormSq Wt s ν n η (h t)).sum := by
          gcongr
          calc (2 : ℝ≥0∞) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (L.length + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by ring

end KineticTheory.Landau.Implosion

end
