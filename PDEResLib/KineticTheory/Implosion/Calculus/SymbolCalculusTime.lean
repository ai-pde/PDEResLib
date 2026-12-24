import PDEResLib.KineticTheory.Implosion.Calculus.SymbolCalculus
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# The symbol calculus on a time window `τ ∈ [−T, T]` (negative times included)

BCGJVY (arXiv 2602.05981), Appendix C, on the window `τ ∈ [−T, T]` instead of `s ≥ 0`. The
calculus of `SymbolCalculus.lean` is uniform over siblings and `s ≥ 0`, where `R_s ≥ 1`; regular
families (`IsRegularFamily`) need bounds for `τ ∈ [−T, T]`, where `R_τ < 1` is possible. On the
window, `R_τ ∈ [R_{−T}, R_T]` is bounded above and below, and the cutoff estimates hold with
constants depending on `T` (`cutoff_deriv_T`, `symb_Cs_T`).

Index type `ℝ` (the time `τ`), admissible set `τ ∈ [−T, T]` (`AdmT`), basic scales `(⟨X⟩, C̄_τ)`
(`TSym`), Gaussian scales `(⟨X⟩⟨V̊⟩⁻², C̄_τ⟨V̊⟩⁻¹)` (`TGSym`). Building blocks as in
`SymbolCalculus.lean` (`gsymT_basis`), the time derivative `∂_τ C̄_τ` (`symT_dCs`) and
`∂_τ Φᵢ` (`gsymT_dtBasis`). Main output:

* `basis_time_bound`: for `j ≤ 1`, `τ ∈ [−T, T]`,
  `|∂_τ^j ∂^α_X ∂^β_V Φᵢ(τ, X, V)| ≤ K ⟨X⟩^{−|α|} e^{−a|V − Ū(X)|²}`.
-/

open Real Set Finset
open scoped ContDiff

noncomputable section

open PDEResLib (bracket bracket_le_one_add bracket_pos bracket_pow_mul_exp_le norm_le_bracket
  one_le_bracket)

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion (soundField)
open PhaseSpace (IsSymbol IsDSymbol isSymbol_const isSymbol_of_X isSymbol_coordV
  isSymbol_coordX)

namespace SymCalcT

variable (B : Background) (T : ℝ)

/-! ### The window and the scales -/

/-- The admissible times `τ ∈ [−T, T]`. -/
def AdmT (τ : ℝ) : Prop := τ ∈ Icc (-T) T

/-- `V̊` at time `τ`. -/
def vrT (τ : ℝ) (X V : Vel 3) : Vel 3 := B.Vring τ X V

/-- `⟨V̊⟩` at time `τ`. -/
def jvT (τ : ℝ) (X V : Vel 3) : ℝ := bracket (vrT B τ X V)

/-- The basic `X`-scale `⟨X⟩`. -/
def tX : ℝ → PhaseFn := fun _ X _ => bracket X

/-- The basic `V`-scale `C̄_τ`. -/
def tV : ℝ → PhaseFn := fun τ X _ => B.Cs τ X

/-- The wide `V`-scale `C̄_τ⟨V̊⟩`. -/
def tVw : ℝ → PhaseFn := fun τ X V => B.Cs τ X * jvT B τ X V

/-- The Gaussian `X`-scale `⟨X⟩⟨V̊⟩⁻²`. -/
def gXt : ℝ → PhaseFn := fun τ X V => bracket X * (jvT B τ X V)⁻¹ ^ 2

/-- The Gaussian `V`-scale `C̄_τ⟨V̊⟩⁻¹`. -/
def gVt : ℝ → PhaseFn := fun τ X V => B.Cs τ X * (jvT B τ X V)⁻¹

/-- Symbols at the basic scales, uniformly on `[−T, T]`. -/
abbrev TSym (m f : ℝ → PhaseFn) : Prop := IsSymbol (AdmT T) tX (tV B) m f

/-- Symbols at the Gaussian scales, uniformly on `[−T, T]`. -/
abbrev TGSym (m f : ℝ → PhaseFn) : Prop := IsSymbol (AdmT T) (gXt B) (gVt B) m f

/-- `1` is bounded above by `jvT B τ X V`. -/
theorem one_le_jvT (τ : ℝ) (X V : Vel 3) : 1 ≤ jvT B τ X V := one_le_bracket _

/-- `jvT B τ X V` is positive. -/
theorem jvT_pos (τ : ℝ) (X V : Vel 3) : 0 < jvT B τ X V := bracket_pos _

/-- The absolute value of `vrT B τ X V i` is bounded above by `jvT B τ X V`. -/
theorem abs_vrT_le (τ : ℝ) (X V : Vel 3) (i : Fin 3) : |vrT B τ X V i| ≤ jvT B τ X V :=
  ((PiLp.norm_apply_le (vrT B τ X V) i).trans (norm_le_bracket _))

/-- `gXt B τ X V` is bounded above by the velocity bracket of `X`. -/
theorem gXt_le (τ : ℝ) (X V : Vel 3) : gXt B τ X V ≤ bracket X := by
  have h := bracket_pos X
  have : (jvT B τ X V)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by have := jvT_pos B τ X V; positivity)
    (inv_le_one_of_one_le₀ (one_le_jvT B τ X V))
  exact mul_le_of_le_one_right h.le this

/-- `gXt B τ X V` is nonnegative. -/
theorem gXt_nonneg (τ : ℝ) (X V : Vel 3) : 0 ≤ gXt B τ X V := by
  have := jvT_pos B τ X V; have := bracket_pos X; simp only [gXt]; positivity

/-- `gVt B τ X V` is nonnegative. -/
theorem gVt_nonneg (τ : ℝ) (X V : Vel 3) : 0 ≤ gVt B τ X V := by
  have := jvT_pos B τ X V; have := B.Cs_pos τ X; simp only [gVt]; positivity

/-- Basic-scale symbols are Gaussian-scale symbols. -/
theorem scale_basic_to_gauss {m f : ℝ → PhaseFn} (h : TSym B T m f) : TGSym B T m f := by
  refine h.scale_mono le_rfl (fun _ _ X _ => bracket_pos X) (fun τ _ X _ => B.Cs_pos τ X)
    (fun τ _ X V => ⟨gXt_nonneg B τ X V, by rw [one_mul]; exact gXt_le B τ X V⟩)
    (fun τ _ X V => ⟨gVt_nonneg B τ X V, ?_⟩)
  rw [one_mul]
  exact mul_le_of_le_one_right (B.Cs_pos τ X).le (inv_le_one_of_one_le₀ (one_le_jvT B τ X V))

/-! ### The radius `R_τ` and the cutoff on the window -/

/-- If `τ ≤ τ'`, then `B.Rs τ` is bounded above by `B.Rs τ'`. -/
theorem Rs_mono {τ τ' : ℝ} (h : τ ≤ τ') : B.Rs τ ≤ B.Rs τ' := by
  unfold Background.Rs
  have hr : 0 < B.r := by linarith [B.P.one_lt_r]
  have := B.Rs_pos 0
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right h hr.le))
    (by linarith [B.one_le_R0])

/-- **Derivatives of a rescaled cutoff `ψ(R⁻¹X)` for `R ≥ ρ > 0`** (`SpAux.cutoff_deriv` for
`R ≥ 1`): `‖Dᵏ ψ(R⁻¹·)‖ ≤ M ⟨X⟩^{−k}`, supported in `⟨X⟩ ≤ (2 + ρ⁻¹) R`. -/
theorem cutoff_deriv_T (ψ : Vel 3 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hloc : ∀ y : Vel 3, (‖y‖ < 1 ∨ 2 < ‖y‖) → ∃ c, ψ =ᶠ[nhds y] fun _ => c) {k : ℕ}
    (hk : k ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, ρ ≤ R → ∀ X : Vel 3,
      ‖iteratedFDeriv ℝ k (fun Z => ψ (R⁻¹ • Z)) X‖ ≤ M * (bracket X)⁻¹ ^ k ∧
      (iteratedFDeriv ℝ k (fun Z => ψ (R⁻¹ • Z)) X ≠ 0 → bracket X ≤ (2 + ρ⁻¹) * R) := by
  have hc : Continuous (iteratedFDeriv ℝ k ψ) :=
    hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vel 3) 2).exists_bound_of_continuousOn
    hc.continuousOn
  have hzero : ∀ y : Vel 3, (‖y‖ < 1 ∨ 2 < ‖y‖) → iteratedFDeriv ℝ k ψ y = 0 := by
    intro y hy
    obtain ⟨c, hc⟩ := hloc y hy
    rw [(hc.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, iteratedFDeriv_const_of_ne hk]
    rfl
  set κ : ℝ := 2 + ρ⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨max M 0 * κ ^ k, by positivity, fun R hR X => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le hρ hR
  set L : Vel 3 →L[ℝ] Vel 3 := R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)
  have hL : (fun Z => ψ (R⁻¹ • Z)) = ψ ∘ L := rfl
  have hLn : ‖L‖ ≤ R⁻¹ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  rw [hL, L.iteratedFDeriv_comp_right hψ X (by exact_mod_cast le_top)]
  by_cases hz : iteratedFDeriv ℝ k ψ (L X) = 0
  · have h0 : (iteratedFDeriv ℝ k ψ (L X)).compContinuousLinearMap (fun _ => L) = 0 := by
      rw [hz]; ext m; simp
    rw [h0, norm_zero]
    exact ⟨by have := bracket_pos X; positivity, fun h => absurd rfl h⟩
  have hy : 1 ≤ ‖L X‖ ∧ ‖L X‖ ≤ 2 := by
    by_contra h
    rw [not_and_or, not_le, not_le] at h
    exact hz (hzero _ h)
  have hny : ‖L X‖ = R⁻¹ * ‖X‖ := by
    rw [show L X = R⁻¹ • X from rfl, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
  rw [hny] at hy
  have hX2 : ‖X‖ ≤ 2 * R := by have := hy.2; rw [inv_mul_le_iff₀ hR0] at this; linarith
  have hJR : bracket X ≤ κ * R := by
    have h1 := bracket_le_one_add X
    have h2 : 1 ≤ ρ⁻¹ * R := by rw [le_inv_mul_iff₀ hρ, mul_one]; exact hR
    nlinarith
  have hJ := bracket_pos X
  have hRinv : R⁻¹ ≤ κ * (bracket X)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hR0]
    calc (1 : ℝ) = κ * (bracket X)⁻¹ * (bracket X / κ) := by field_simp
      _ ≤ κ * (bracket X)⁻¹ * R := by
        gcongr; rw [div_le_iff₀ hκ0]; linarith
  refine ⟨?_, fun _ => hJR⟩
  calc ‖(iteratedFDeriv ℝ k ψ (L X)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ k ψ (L X)‖ * ∏ _i : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ max M 0 * ∏ _i : Fin k, (κ * (bracket X)⁻¹) := by
        gcongr
        · exact (hM _ (by rw [Metric.mem_closedBall, dist_zero_right, hny]; linarith)).trans
            (le_max_left _ _)
        · exact hLn.trans hRinv
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]; ring

/-- `R^{−r+1} ≲ ⟨X⟩^{−r+1}` where `⟨X⟩ ≤ κ R`. -/
theorem rpow_le_of_bracket_le_T {R κ : ℝ} (_hR : 0 < R) (hκ : 0 < κ) {X : Vel 3}
    (hJR : bracket X ≤ κ * R) : R ^ (-B.r + 1) ≤ κ ^ (B.r - 1) * bracket X ^ (-B.r + 1) := by
  have hJ := bracket_pos X
  have e1 : R ^ (-B.r + 1) ≤ (bracket X / κ) ^ (-B.r + 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_le_iff₀ hκ]; linarith)
      (by linarith [B.P.one_lt_r])
  rw [Real.div_rpow hJ.le hκ.le] at e1
  have e2 : κ ^ (-B.r + 1) = (κ ^ (B.r - 1))⁻¹ := by
    rw [← Real.rpow_neg hκ.le]; congr 1; ring
  rw [e2, div_inv_eq_mul, mul_comm] at e1
  exact e1

/-- The lower radius on the window: `ρ_T = min(R_{−T}, 1)`. -/
def rhoT : ℝ := min (B.Rs (-T)) 1

/-- `rhoT B T` is positive. -/
theorem rhoT_pos : 0 < rhoT B T := lt_min (B.Rs_pos _) one_pos

/-- If `AdmT T τ`, then `rhoT B T` is bounded above by `B.Rs τ`. -/
theorem rhoT_le {τ : ℝ} (hτ : AdmT T τ) : rhoT B T ≤ B.Rs τ :=
  (min_le_left _ _).trans (Rs_mono B hτ.1)

open Background.SpAux (SymbFam) in
/-- **`C̄_τ` is in the class on the window**: `|Dᵏ C̄_τ| ≲ₖ C̄_τ ⟨X⟩^{−k}` for `τ ∈ [−T, T]`
(the proof of `SpAux.symb_Cs` with `R_τ ≥ ρ_T` in place of `R_s ≥ 1`). -/
theorem symb_Cs_T : SymbFam (AdmT T) (fun τ => B.Cs τ) (fun τ => B.Cs τ) := by
  refine ⟨fun τ _ => Background.SpAux.contDiff_Cs B τ, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, fun τ _ X => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (B.Cs_pos τ X).le]; simp
  obtain ⟨c, Kc, hc, hKc, hb⟩ := Background.SpAux.Cs_bounds B
  choose Ksd hKsd using B.P.sound_decay
  have hρ := rhoT_pos B T
  set κ : ℝ := 2 + (rhoT B T)⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  have hlocψ : ∀ y : Vel 3, (‖y‖ < 1 ∨ 2 < ‖y‖) →
      ∃ c, (fun y => 1 - B.χ y) =ᶠ[nhds y] fun _ => c := by
    intro y hy
    obtain ⟨c, hc⟩ := Background.SpAux.locConst_χ B y hy
    exact ⟨1 - c, hc.mono fun z hz => by simp [hz]⟩
  choose Mχ hMχ0 hMχ using fun i (hi : i ≠ 0) =>
    cutoff_deriv_T B.χ B.contDiff_χ (Background.SpAux.locConst_χ B) hi hρ
  obtain ⟨Mψ, hMψ0, hMψ⟩ := cutoff_deriv_T (fun y => 1 - B.χ y)
    (contDiff_const.sub B.contDiff_χ) hlocψ hk.ne' hρ
  set Mχ' : ℕ → ℝ := fun i => if h : i = 0 then 1 else Mχ i h with hMχ'
  have hMχ'0 : ∀ i, 0 ≤ Mχ' i := fun i => by
    simp only [hMχ']; split_ifs with h
    · exact zero_le_one
    · exact hMχ0 i h
  set A : ℝ := (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (|Ksd i| * Mχ' (k - i))) +
    κ ^ (B.r - 1) * Mψ with hA
  refine ⟨A / c, fun τ hτ X => ?_⟩
  set R := B.Rs τ with hRdef
  have hR1 : rhoT B T ≤ R := rhoT_le B T hτ
  have hR0 : 0 < R := B.Rs_pos τ
  set sf := soundField B.P.C with hsf
  set cR := R ^ (-B.r + 1) with hcR
  have hcR0 : 0 < cR := rpow_pos_of_pos hR0 _
  set χR : Vel 3 → ℝ := fun Z => B.χ (R⁻¹ • Z) with hχR
  set ψR : Vel 3 → ℝ := fun Z => (fun y => 1 - B.χ y) (R⁻¹ • Z) with hψR
  have hJ := bracket_pos X
  have hJi : 0 ≤ (bracket X)⁻¹ := inv_nonneg.2 hJ.le
  set J := bracket X ^ (-B.r + 1) with hJdef
  have hJ0 : 0 < J := rpow_pos_of_pos hJ _
  have hCs : B.Cs τ = (fun Z => sf Z * χR Z) + cR • ψR := by
    funext Z; simp only [Background.Cs, hsf, hχR, hψR, hcR, hRdef, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  have hsfc : ContDiff ℝ ∞ sf := B.P.contDiff_sound
  have hχc : ContDiff ℝ ∞ χR := B.contDiff_χ.comp (contDiff_id.const_smul _)
  have hψc : ContDiff ℝ ∞ ψR := (contDiff_const.sub B.contDiff_χ).comp (contDiff_id.const_smul _)
  have hkle : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hA1 : ContDiffAt ℝ k (fun Z => sf Z * χR Z) X := (hsfc.mul hχc).contDiffAt.of_le hkle
  have hA2 : ContDiffAt ℝ k (cR • ψR) X := (hψc.const_smul cR).contDiffAt.of_le hkle
  show ‖iteratedFDeriv ℝ k (B.Cs τ) X‖ ≤ _
  conv_lhs => rw [hCs, _root_.iteratedFDeriv_add_apply hA1 hA2,
    iteratedFDeriv_const_smul_apply (hψc.contDiffAt.of_le hkle)]
  have h1 : ‖iteratedFDeriv ℝ k (fun Z => sf Z * χR Z) X‖ ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (|Ksd i| * Mχ' (k - i))) * J *
        (bracket X)⁻¹ ^ k := by
    refine (norm_iteratedFDeriv_mul_le hsfc hχc X hkle).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hik : i ≤ k := by simp at hi; omega
    have e : (bracket X)⁻¹ ^ k = (bracket X)⁻¹ ^ i * (bracket X)⁻¹ ^ (k - i) := by
      rw [← pow_add]; congr 1; omega
    have hs1 : ‖iteratedFDeriv ℝ i sf X‖ ≤ |Ksd i| * J * (bracket X)⁻¹ ^ i := by
      have e1 := hKsd i X
      have e2 : bracket X ^ (-B.P.r + 1 - (i : ℝ)) = J * (bracket X)⁻¹ ^ i := by
        rw [Real.rpow_sub hJ, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
      rw [e2] at e1
      refine e1.trans ?_
      have hp : 0 ≤ J * (bracket X)⁻¹ ^ i := mul_nonneg hJ0.le (pow_nonneg hJi _)
      nlinarith [le_abs_self (Ksd i)]
    have hs2 : ‖iteratedFDeriv ℝ (k - i) χR X‖ ≤ Mχ' (k - i) * (bracket X)⁻¹ ^ (k - i) := by
      by_cases h0 : k - i = 0
      · rw [h0, norm_iteratedFDeriv_zero]
        simp only [hMχ', dite_true, pow_zero, mul_one, Real.norm_eq_abs]
        rw [abs_of_nonneg (B.χ_nonneg _)]; exact B.χ_le_one _
      · simp only [hMχ', h0, dite_false]
        exact (hMχ (k - i) h0 R hR1 X).1
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i sf X‖ * ‖iteratedFDeriv ℝ (k - i) χR X‖
        ≤ (k.choose i : ℝ) * (|Ksd i| * J * (bracket X)⁻¹ ^ i) *
          (Mχ' (k - i) * (bracket X)⁻¹ ^ (k - i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg _)) hs2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) hJ0.le)
              (pow_nonneg hJi _)))
      _ = _ := by rw [e]; ring
  have h2 : ‖cR • iteratedFDeriv ℝ k ψR X‖ ≤ κ ^ (B.r - 1) * Mψ * J * (bracket X)⁻¹ ^ k := by
    rw [norm_smul, Real.norm_of_nonneg hcR0.le]
    by_cases hz : iteratedFDeriv ℝ k ψR X = 0
    · rw [hz, norm_zero, mul_zero]; positivity
    obtain ⟨hb1, hb2⟩ := hMψ R hR1 X
    have hcRle := rpow_le_of_bracket_le_T B hR0 hκ0 (hb2 hz)
    calc cR * ‖iteratedFDeriv ℝ k ψR X‖ ≤ (κ ^ (B.r - 1) * J) * (Mψ * (bracket X)⁻¹ ^ k) :=
          mul_le_mul hcRle hb1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hcs := (hb B ⟨rfl, rfl⟩ τ X).1
  calc ‖iteratedFDeriv ℝ k (fun Z => sf Z * χR Z) X + cR • iteratedFDeriv ℝ k ψR X‖
      ≤ A * J * (bracket X)⁻¹ ^ k := by
        refine (norm_add_le _ _).trans ?_
        rw [hA]; nlinarith [h1, h2]
    _ ≤ A * (B.Cs τ X / c) * (bracket X)⁻¹ ^ k := by
        have hA0 : 0 ≤ A := by
          rw [hA]
          refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
          exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _) (hMχ'0 _))
        gcongr; rw [le_div_iff₀ hc]; linarith
    _ = A / c * B.Cs τ X * (bracket X)⁻¹ ^ k := by ring

/-! ### Bounds on `C̄_τ` on the window -/

/-- `C̄_τ ≤ K_T` on the window. -/
theorem Cs_upper_T : ∃ K : ℝ, 0 < K ∧ ∀ τ, AdmT T τ → ∀ X, B.Cs τ X ≤ K := by
  obtain ⟨c, Ks, hc, h⟩ := B.P.sound_comparable
  set K := max (max Ks 0) (rhoT B T ^ (-B.r + 1) + 1)
  have hρ := rhoT_pos B T
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun τ hτ X => ?_⟩
  have hR := rhoT_le B T hτ
  have hR0 := B.Rs_pos τ
  have ht0 := B.χ_nonneg ((B.Rs τ)⁻¹ • X)
  have ht1 := B.χ_le_one ((B.Rs τ)⁻¹ • X)
  have hJ1 : bracket X ^ (-B.r + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (one_le_bracket X) (by linarith [B.P.one_lt_r])
  have hJ0 : 0 ≤ bracket X ^ (-B.r + 1) := (rpow_pos_of_pos (bracket_pos X) _).le
  have hS : soundField B.P.C X ≤ K := by
    refine (h X).2.trans ?_
    calc Ks * bracket X ^ (-B.r + 1) ≤ max Ks 0 * bracket X ^ (-B.r + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hJ0
      _ ≤ max Ks 0 * 1 := mul_le_mul_of_nonneg_left hJ1 (le_max_right _ _)
      _ ≤ K := by rw [mul_one]; exact le_max_left _ _
  have hRr : B.Rs τ ^ (-B.r + 1) ≤ K :=
    (Real.rpow_le_rpow_of_nonpos hρ hR (by linarith [B.P.one_lt_r])).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
  unfold Background.Cs
  nlinarith

/-- `C̄_τ ≥ c_T > 0` on the window. -/
theorem Cs_lower_T : ∃ c : ℝ, 0 < c ∧ ∀ τ, AdmT T τ → ∀ X, c ≤ B.Cs τ X := by
  obtain ⟨c0, Ks, hc0, h⟩ := B.P.sound_comparable
  set RT := B.Rs T
  have hRT := B.Rs_pos T
  set c := min (min c0 1 * (1 + 2 * RT) ^ (-B.r + 1)) (RT ^ (-B.r + 1))
  refine ⟨c, lt_min (by positivity) (rpow_pos_of_pos hRT _), fun τ hτ X => ?_⟩
  have hR0 := B.Rs_pos τ
  have hRle : B.Rs τ ≤ RT := Rs_mono B hτ.2
  by_cases hX : ‖X‖ ≤ 2 * RT
  · have h1 := Background.SpAux.Cs_lower_of B (fun X => (h X).1) τ X
    have hJ : bracket X ≤ 1 + 2 * RT := (bracket_le_one_add X).trans (by linarith)
    have h2 : (1 + 2 * RT) ^ (-B.r + 1) ≤ bracket X ^ (-B.r + 1) :=
      Real.rpow_le_rpow_of_nonpos (bracket_pos X) hJ (by linarith [B.P.one_lt_r])
    calc c ≤ min c0 1 * (1 + 2 * RT) ^ (-B.r + 1) := min_le_left _ _
      _ ≤ min c0 1 * bracket X ^ (-B.r + 1) :=
          mul_le_mul_of_nonneg_left h2 (le_min hc0.le zero_le_one)
      _ ≤ _ := h1
  · have hχ : B.χ ((B.Rs τ)⁻¹ • X) = 0 := by
      refine B.χ_eq_zero _ ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, le_inv_mul_iff₀ hR0]
      have hX' := not_le.1 hX; nlinarith
    have e : B.Cs τ X = B.Rs τ ^ (-B.r + 1) := by
      unfold Background.Cs; rw [hχ]; ring
    rw [e]
    exact (min_le_right _ _).trans
      (Real.rpow_le_rpow_of_nonpos hR0 hRle (by linarith [B.P.one_lt_r]))

/-! ### Building blocks (as in `SymbolCalculus.lean`, on the window) -/

/-- **Coefficients of `X`** (`SymCalc.symX` on the window, `X`-scale `≤ ⟨X⟩`). -/
theorem symXt {a b : ℝ → PhaseFn} (ha : ∀ τ X V, 0 ≤ a τ X V ∧ a τ X V ≤ bracket X)
    {w F : ℝ → Vel 3 → ℝ} (hw : ∀ τ, AdmT T τ → ContDiff ℝ ∞ (w τ))
    (hF : ∀ τ, AdmT T τ → ∀ X, 0 ≤ F τ X)
    (hb : ∀ k : ℕ, ∃ A, ∀ τ, AdmT T τ → ∀ X,
      ‖iteratedFDeriv ℝ k (w τ) X‖ ≤ A * F τ X * (bracket X)⁻¹ ^ k) :
    IsSymbol (AdmT T) a b (fun τ X _ => F τ X) (fun τ X _ => w τ X) := by
  refine isSymbol_of_X hw (fun τ _ X V => (ha τ X V).1) (fun τ hτ X _ => hF τ hτ X)
    fun k => ?_
  obtain ⟨A, hA⟩ := hb k
  refine ⟨|A|, fun τ hτ X V => ?_⟩
  have hJ := bracket_pos X
  have hF0 := hF τ hτ X
  calc ‖iteratedFDeriv ℝ k (w τ) X‖ * a τ X V ^ k
      ≤ (|A| * F τ X * (bracket X)⁻¹ ^ k) * bracket X ^ k :=
        mul_le_mul ((hA τ hτ X).trans (by gcongr; exact le_abs_self _))
          (pow_le_pow_left₀ (ha τ X V).1 (ha τ X V).2 k) (pow_nonneg (ha τ X V).1 k)
          (by positivity)
    _ = |A| * F τ X := by rw [inv_pow]; field_simp

/-- If `∀ τ X V, 0 ≤ a τ X V ∧ a τ X V ≤ bracket X`, then `fun τ X _ => B.Cs τ X` is a symbol of
order `fun τ X _ => B.Cs τ X` at scales `a` and `b`, uniformly on `AdmT T`. -/
theorem symT_Cs {a b : ℝ → PhaseFn} (ha : ∀ τ X V, 0 ≤ a τ X V ∧ a τ X V ≤ bracket X) :
    IsSymbol (AdmT T) a b (fun τ X _ => B.Cs τ X) (fun τ X _ => B.Cs τ X) :=
  symXt T ha (symb_Cs_T B T).1 (fun τ _ X => (B.Cs_pos τ X).le) (symb_Cs_T B T).2

/-- If `∀ τ X V, 0 ≤ a τ X V ∧ a τ X V ≤ bracket X`, then `fun τ X _ => B.Cs τ X ^ p` is a symbol
of order `fun τ X _ => B.Cs τ X ^ p` at scales `a` and `b`, uniformly on `AdmT T`. -/
theorem symT_Cs_rpow {a b : ℝ → PhaseFn} (ha : ∀ τ X V, 0 ≤ a τ X V ∧ a τ X V ≤ bracket X)
    (p : ℝ) : IsSymbol (AdmT T) a b (fun τ X _ => B.Cs τ X ^ p) (fun τ X _ => B.Cs τ X ^ p) :=
  (symT_Cs B T ha).rpow (fun τ _ X _ => B.Cs_pos τ X) p

/-- `Ūᵢ` is a symbol of order `C̄_τ`. -/
theorem symT_Ubar {a b : ℝ → PhaseFn} (ha : ∀ τ X V, 0 ≤ a τ X V ∧ a τ X V ≤ bracket X)
    (i : Fin 3) : IsSymbol (AdmT T) a b (fun τ X _ => B.Cs τ X) (fun _ X _ => B.Ubar X i) := by
  obtain ⟨c, Kc, hc, -, hCb⟩ := Background.SpAux.Cs_bounds B
  have hL : ‖(EuclideanSpace.proj i : Vel 3 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact PiLp.norm_apply_le v i
  refine symXt T ha (w := fun _ X => B.Ubar X i)
    (fun _ _ => (contDiff_apply ℝ (fun _ => ℝ) i).comp (PiLp.contDiff_ofLp.comp B.contDiff_Ubar))
    (fun τ _ X => (B.Cs_pos τ X).le) fun k => ?_
  obtain ⟨K, hK⟩ := B.P.vel_decay k
  refine ⟨|K| / c, fun τ _ X => ?_⟩
  have hU : B.Ubar = FluidEquations.CompressibleEuler.Implosion.velField B.P.U := by
    funext Y
    simp [Background.Ubar, FluidEquations.CompressibleEuler.Implosion.ImplodingProfile.vel]
  have hJ := bracket_pos X
  have h1 : ‖iteratedFDeriv ℝ k (fun Y => B.Ubar Y i) X‖ ≤ ‖iteratedFDeriv ℝ k B.Ubar X‖ := by
    have := (EuclideanSpace.proj i : Vel 3 →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left
      (f := B.Ubar) (x := X) (n := k) B.contDiff_Ubar.contDiffAt
      (by exact_mod_cast le_top)
    exact this.trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have h2 := (hCb B ⟨rfl, rfl⟩ τ X).1
  have e : bracket X ^ (-B.P.r + 1 - k) = bracket X ^ (-B.r + 1) * (bracket X)⁻¹ ^ k := by
    rw [Real.rpow_sub hJ, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
  calc ‖iteratedFDeriv ℝ k (fun Y => B.Ubar Y i) X‖ ≤ K * bracket X ^ (-B.P.r + 1 - k) := by
        rw [hU] at h1 ⊢; exact h1.trans (hK X)
    _ ≤ |K| * (bracket X ^ (-B.r + 1) * (bracket X)⁻¹ ^ k) := by
        rw [e]; exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ |K| * (B.Cs τ X / c * (bracket X)⁻¹ ^ k) := by
        gcongr; rw [le_div_iff₀ hc]; linarith
    _ = |K| / c * B.Cs τ X * (bracket X)⁻¹ ^ k := by ring

/-- `Vᵢ` is a symbol of order `C̄_τ⟨V̊⟩` at the wide scales. -/
theorem symT_coordV (i : Fin 3) : IsSymbol (AdmT T) tX (tVw B)
    (fun τ X V => B.Cs τ X * jvT B τ X V) (fun _ _ V => V i) := by
  obtain ⟨K, hK, hV⟩ := Background.SpAux.norm_V_le B
  refine isSymbol_coordV i (fun τ _ X V => (mul_pos (B.Cs_pos τ X) (jvT_pos B τ X V)).le)
    (C := K + 1) (by positivity) (fun τ _ X V => ?_) (fun τ _ X V => ?_)
  · have h := (PiLp.norm_apply_le V i).trans (hV B ⟨rfl, rfl⟩ τ X V)
    rw [Real.norm_eq_abs] at h
    have : 0 ≤ B.Cs τ X * jvT B τ X V := (mul_pos (B.Cs_pos τ X) (jvT_pos B τ X V)).le
    simp only [jvT, vrT] at this ⊢
    nlinarith
  · have : 0 ≤ B.Cs τ X * jvT B τ X V := (mul_pos (B.Cs_pos τ X) (jvT_pos B τ X V)).le
    simp only [tVw]; nlinarith

/-- `vrT B τ X V i` equals `(B.Cs τ X)⁻¹ * V i - (B.Cs τ X)⁻¹ * B.Ubar X i`. -/
theorem vrT_apply (τ : ℝ) (X V : Vel 3) (i : Fin 3) :
    vrT B τ X V i = (B.Cs τ X)⁻¹ * V i - (B.Cs τ X)⁻¹ * B.Ubar X i := by
  simp [vrT, Background.Vring, mul_sub]

/-- `V̊ᵢ` is a symbol of order `⟨V̊⟩` at the wide scales. -/
theorem symT_Vring_wide (i : Fin 3) : IsSymbol (AdmT T) tX (tVw B) (jvT B)
    (fun τ X V => vrT B τ X V i) := by
  have ha : ∀ τ X V, 0 ≤ tX τ X V ∧ tX τ X V ≤ bracket X :=
    fun _ X _ => ⟨(bracket_pos X).le, le_rfl⟩
  have hi := (symT_Cs B T (b := tVw B) ha).inv fun τ _ X _ => B.Cs_pos τ X
  have h1 := (hi.mul (symT_coordV B T i)).mono (m' := jvT B) zero_le_one fun τ _ X V => by
    have := B.Cs_pos τ X; rw [one_mul, ← mul_assoc, inv_mul_cancel₀ this.ne', one_mul]
  have h2 := (hi.mul (symT_Ubar B T ha i)).mono (m' := jvT B) zero_le_one fun τ _ X V => by
    have := B.Cs_pos τ X; rw [one_mul, inv_mul_cancel₀ this.ne']; exact one_le_jvT B τ X V
  exact (h1.sub h2).congr fun τ _ X V => (vrT_apply B τ X V i).symm

/-- `V̊ᵢ` is a symbol of order `⟨V̊⟩` at the basic scales. -/
theorem symT_Vring (i : Fin 3) : TSym B T (jvT B) (fun τ X V => vrT B τ X V i) :=
  (symT_Vring_wide B T i).scale_mono le_rfl (fun _ _ X _ => bracket_pos X)
    (fun τ _ X V => mul_pos (B.Cs_pos τ X) (jvT_pos B τ X V))
    (fun _ _ X _ => ⟨(bracket_pos X).le, by simp [tX]⟩)
    (fun τ _ X V => ⟨(B.Cs_pos τ X).le, by
      simp only [tV, tVw, one_mul]
      exact le_mul_of_one_le_right (B.Cs_pos τ X).le (one_le_jvT B τ X V)⟩)

/-- `fun τ X V => vrT B τ X V i` satisfies the Gaussian symbol bounds of order `jvT B` for
background `B` on the time window `T`. -/
theorem gsymT_Vring (i : Fin 3) : TGSym B T (jvT B) (fun τ X V => vrT B τ X V i) :=
  scale_basic_to_gauss B T (symT_Vring B T i)

/-- `gVt B τ X V` equals `(jvT B τ X V)⁻¹ ^ 2 * tVw B τ X V`. -/
theorem gVt_eq (τ : ℝ) (X V : Vel 3) : gVt B τ X V = (jvT B τ X V)⁻¹ ^ 2 * tVw B τ X V := by
  have := jvT_pos B τ X V; simp only [gVt, tVw]; field_simp

/-- `|V̊|²` is a log-symbol of order `1` at the Gaussian scales. -/
theorem dsymT_normSq : IsDSymbol (AdmT T) (gXt B) (gVt B) (fun _ _ _ => 1)
    (fun τ X V => ∑ i : Fin 3, vrT B τ X V i ^ 2) := by
  have hg : ∀ i, IsDSymbol (AdmT T) (gXt B) (gVt B)
      (fun τ X V => (jvT B τ X V)⁻¹ ^ 2 * jvT B τ X V) (fun τ X V => vrT B τ X V i) := fun i =>
    (symT_Vring_wide B T i).toD.scale_gain (fun _ _ X _ => bracket_pos X)
      (fun τ _ X V => mul_pos (B.Cs_pos τ X) (jvT_pos B τ X V))
      (fun τ _ X V => ⟨by have := jvT_pos B τ X V; positivity,
        pow_le_one₀ (by have := jvT_pos B τ X V; positivity)
          (inv_le_one_of_one_le₀ (one_le_jvT B τ X V))⟩)
      (fun τ _ X V => ⟨gXt_nonneg B τ X V, by simp only [gXt, tX]; rw [mul_comm]⟩)
      (fun τ _ X V => ⟨gVt_nonneg B τ X V, le_of_eq (gVt_eq B τ X V)⟩)
  refine IsDSymbol.sum Finset.univ fun i _ => ?_
  have hm := (hg i).mul (hg i) zero_le_one
    (fun τ _ X V => by rw [one_mul]; exact abs_vrT_le B τ X V i)
    (fun τ _ X V => by rw [one_mul]; exact abs_vrT_le B τ X V i)
    (fun τ _ X V => by have := jvT_pos B τ X V; positivity)
    (fun τ _ X V => by have := jvT_pos B τ X V; positivity)
    (fun τ _ X V => (jvT_pos B τ X V).le) (fun τ _ X V => (jvT_pos B τ X V).le)
  refine (hm.mono (C := 3) (by norm_num) fun τ _ X V => ?_).congr fun τ _ X V => (sq _).symm
  have h1 := one_le_jvT B τ X V
  have h0 := jvT_pos B τ X V
  have e : (jvT B τ X V)⁻¹ ^ 2 * jvT B τ X V = (jvT B τ X V)⁻¹ := by field_simp
  rw [e, mul_one]
  have : (jvT B τ X V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have : (jvT B τ X V)⁻¹ * (jvT B τ X V)⁻¹ ≤ 1 := mul_le_one₀ this (by positivity) this
  have : jvT B τ X V * (jvT B τ X V)⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  linarith

/-- `fun τ X V => Real.exp (-(5 / 6) * ‖vrT B τ X V‖ ^ 2)` satisfies the Gaussian symbol bounds of
order `fun τ X V => Real.exp (-(5 / 6) * ‖vrT B τ X V‖ ^ 2)` for background `B` on the time window
`T`. -/
theorem gsymT_expV : TGSym B T (fun τ X V => Real.exp (-(5 / 6) * ‖vrT B τ X V‖ ^ 2))
    (fun τ X V => Real.exp (-(5 / 6) * ‖vrT B τ X V‖ ^ 2)) := by
  have h := (dsymT_normSq B T).const_mul (-(5 / 6))
  refine (h.exp.congr fun τ _ X V => ?_).congr_order fun τ _ X V => ?_ <;>
  · rw [EuclideanSpace.real_norm_sq_eq]

/-- `B.M1 τ X V` equals `Background.muConst * (B.Cs τ X ^ (-3 : ℝ) * Real.exp (-(5 / 6) * ‖vrT B τ
X V‖ ^ 2))`. -/
theorem M1_eq_expT (τ : ℝ) (X V : Vel 3) : B.M1 τ X V = Background.muConst *
    (B.Cs τ X ^ (-3 : ℝ) * Real.exp (-(5 / 6) * ‖vrT B τ X V‖ ^ 2)) :=
  SymCalc.M1_eq_exp (B, τ) X V

/-- `fun τ X V => B.M1 τ X V` satisfies the Gaussian symbol bounds of order `fun τ X V => B.M1 τ X
V` for background `B` on the time window `T`. -/
theorem gsymT_M1 : TGSym B T (fun τ X V => B.M1 τ X V) (fun τ X V => B.M1 τ X V) := by
  have ha : ∀ τ X V, 0 ≤ gXt B τ X V ∧ gXt B τ X V ≤ bracket X := fun τ X V =>
    ⟨gXt_nonneg B τ X V, gXt_le B τ X V⟩
  have h := (((symT_Cs_rpow B T (b := gVt B) ha (-3)).mul (gsymT_expV B T)).const_mul
    Background.muConst).congr fun τ _ X V => (M1_eq_expT B τ X V).symm
  refine h.mono (C := Background.muConst⁻¹) (inv_nonneg.2 SymCalc.muConst_pos.le)
    fun τ _ X V => ?_
  rw [M1_eq_expT, ← mul_assoc, inv_mul_cancel₀ SymCalc.muConst_pos.ne', one_mul]

/-- `fun τ X V => √(B.M1 τ X V)` satisfies the Gaussian symbol bounds of order `fun τ X V =>
√(B.M1 τ X V)` for background `B` on the time window `T`. -/
theorem gsymT_sqrtM1 : TGSym B T (fun τ X V => √(B.M1 τ X V)) (fun τ X V => √(B.M1 τ X V)) :=
  (gsymT_M1 B T).sqrt fun τ _ X V => B.M1_pos τ X V

/-- `fun _ _ _ => 1` satisfies the Gaussian symbol bounds of order `fun τ X V => jvT B τ X V ^ p`
for background `B` on the time window `T`. -/
theorem gsymT_one_le (p : ℕ) : TGSym B T (fun τ X V => jvT B τ X V ^ p) (fun _ _ _ => 1) :=
  (isSymbol_const 1).mono zero_le_one fun τ _ X V => by
    rw [one_mul]; exact one_le_pow₀ (one_le_jvT B τ X V)

/-- `fun τ X V => vrT B τ X V i` satisfies the Gaussian symbol bounds of order `fun τ X V => jvT B
τ X V ^ 2` for background `B` on the time window `T`. -/
theorem gsymT_Vring_sq (i : Fin 3) : TGSym B T (fun τ X V => jvT B τ X V ^ 2)
    (fun τ X V => vrT B τ X V i) :=
  (gsymT_Vring B T i).mono zero_le_one fun τ _ X V => by
    rw [one_mul]; nlinarith [one_le_jvT B τ X V]

/-- `fun τ X V => ‖vrT B τ X V‖ ^ 2` satisfies the Gaussian symbol bounds of order `fun τ X V =>
jvT B τ X V ^ 2` for background `B` on the time window `T`. -/
theorem gsymT_normSq : TGSym B T (fun τ X V => jvT B τ X V ^ 2)
    (fun τ X V => ‖vrT B τ X V‖ ^ 2) :=
  (IsSymbol.sum Finset.univ fun i (_ : i ∈ Finset.univ) => ((gsymT_Vring B T i).mul
    (gsymT_Vring B T i)).congr_order (m' := fun τ X V => jvT B τ X V ^ 2)
      fun _ _ _ _ => (sq _).symm).congr fun τ _ X V => by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [sq]

/-- `fun τ X V => refPoly i (vrT B τ X V)` satisfies the Gaussian symbol bounds of order `fun τ X
V => jvT B τ X V ^ 2` for background `B` on the time window `T`. -/
theorem gsymT_refPoly (i : Fin 5) : TGSym B T (fun τ X V => jvT B τ X V ^ 2)
    (fun τ X V => refPoly i (vrT B τ X V)) := by
  fin_cases i
  · exact gsymT_one_le B T 2
  · exact (gsymT_Vring_sq B T 0).const_mul _
  · exact (gsymT_Vring_sq B T 1).const_mul _
  · exact (gsymT_Vring_sq B T 2).const_mul _
  · refine ((((gsymT_normSq B T).const_mul kappa).sub
      ((gsymT_one_le B T 2).const_mul 3)).const_mul (√6)⁻¹).congr fun τ _ X V => ?_
    simp only [refPoly]; ring

/-- `Φᵢ` is a symbol of order `⟨V̊⟩² M₁^{1/2}` at the Gaussian scales, on the window. -/
theorem gsymT_basis (i : Fin 5) :
    TGSym B T (fun τ X V => jvT B τ X V ^ 2 * √(B.M1 τ X V)) (fun τ => B.basis i τ) :=
  (gsymT_refPoly B T i).mul (gsymT_sqrtM1 B T)

/-! ### The time derivative of `C̄_τ` -/

/-- `χ(R_τ⁻¹ X)`. -/
def chiR (τ : ℝ) (X : Vel 3) : ℝ := B.χ ((B.Rs τ)⁻¹ • X)

/-- `Dχ(R_τ⁻¹X)(R_τ⁻¹X) = X·∇_X[χ(R_τ⁻¹X)]`. -/
def dchiR (τ : ℝ) (X : Vel 3) : ℝ := fderiv ℝ B.χ ((B.Rs τ)⁻¹ • X) ((B.Rs τ)⁻¹ • X)

/-- **`∂_τ C̄_τ` in symbol form**:
`−(1/r)[X·∇C̄_τ − (X·∇C̄)χ_R] + ((1 − r)/r)(C̄_τ − C̄χ_R)` (`hasDerivAt_Cs_T`). -/
def dCsT (τ : ℝ) (X : Vel 3) : ℝ :=
  -(1 / B.r) * (fderiv ℝ (B.Cs τ) X X - fderiv ℝ (soundField B.P.C) X X * chiR B τ X) +
    (1 - B.r) / B.r * (B.Cs τ X - soundField B.P.C X * chiR B τ X)

/-- The derivative of `fun σ => B.Rs σ` at `τ` is `B.Rs τ / B.r`. -/
theorem hasDerivAt_Rs (τ : ℝ) : HasDerivAt (fun σ => B.Rs σ) (B.Rs τ / B.r) τ := by
  have h := (((hasDerivAt_id τ).div_const B.r).exp).const_mul B.R0
  refine h.congr_deriv ?_
  simp only [Background.Rs, id]; ring

/-- The derivative of `fun σ => (B.Rs σ)⁻¹` at `τ` is `-((B.Rs τ)⁻¹ / B.r)`. -/
theorem hasDerivAt_Rs_inv (τ : ℝ) :
    HasDerivAt (fun σ => (B.Rs σ)⁻¹) (-((B.Rs τ)⁻¹ / B.r)) τ := by
  have h := (hasDerivAt_Rs B τ).inv (B.Rs_pos τ).ne'
  refine h.congr_deriv ?_
  have := (B.Rs_pos τ).ne'
  field_simp

/-- The derivative of `fun σ => B.Rs σ ^ (-B.r + 1)` at `τ` is `(-B.r + 1) / B.r * B.Rs τ ^ (-B.r
+ 1)`. -/
theorem hasDerivAt_Rs_rpow (τ : ℝ) : HasDerivAt (fun σ => B.Rs σ ^ (-B.r + 1))
    ((-B.r + 1) / B.r * B.Rs τ ^ (-B.r + 1)) τ := by
  have hR := B.Rs_pos τ
  have h := (hasDerivAt_Rs B τ).rpow_const (p := -B.r + 1) (Or.inl hR.ne')
  refine h.congr_deriv ?_
  rw [Real.rpow_sub_one hR.ne']
  field_simp

/-- `X·∇C̄_τ = (X·∇C̄)χ_R + (C̄ − R_τ^{1−r}) Dχ(R⁻¹X)(R⁻¹X)`. -/
theorem fderiv_Cs_self (τ : ℝ) (X : Vel 3) : fderiv ℝ (B.Cs τ) X X =
    fderiv ℝ (soundField B.P.C) X X * chiR B τ X +
      (soundField B.P.C X - B.Rs τ ^ (-B.r + 1)) * dchiR B τ X := by
  set R := B.Rs τ
  have hS : HasFDerivAt (soundField B.P.C) (fderiv ℝ (soundField B.P.C) X) X :=
    (B.P.contDiff_sound.differentiable (by simp) X).hasFDerivAt
  have hL : HasFDerivAt (fun Y : Vel 3 => R⁻¹ • Y) (R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)) X :=
    (hasFDerivAt_id X).const_smul R⁻¹
  have hχ : HasFDerivAt (fun Y : Vel 3 => B.χ (R⁻¹ • Y))
      ((fderiv ℝ B.χ (R⁻¹ • X)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3))) X :=
    (B.contDiff_χ.differentiable (by simp) _).hasFDerivAt.comp X hL
  have hC : HasFDerivAt (B.Cs τ) _ X :=
    (hS.mul hχ).add ((hχ.const_sub 1).const_mul (R ^ (-B.r + 1)))
  have e : B.Cs τ = fun Y => soundField B.P.C Y * B.χ (R⁻¹ • Y) +
      R ^ (-B.r + 1) * (1 - B.χ (R⁻¹ • Y)) := rfl
  rw [e] at hC ⊢
  rw [hC.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_eq_mul,
    chiR, dchiR, ContinuousLinearMap.coe_id', id]
  ring

/-- **`∂_τ C̄_τ = dCsT`**. -/
theorem hasDerivAt_Cs_T (τ : ℝ) (X : Vel 3) :
    HasDerivAt (fun σ => B.Cs σ X) (dCsT B τ X) τ := by
  set R := B.Rs τ
  have hu : HasDerivAt (fun σ => (B.Rs σ)⁻¹ • X) ((-((B.Rs τ)⁻¹ / B.r)) • X) τ :=
    (hasDerivAt_Rs_inv B τ).smul_const X
  have hχ : HasDerivAt (fun σ => B.χ ((B.Rs σ)⁻¹ • X))
      (fderiv ℝ B.χ ((B.Rs τ)⁻¹ • X) ((-((B.Rs τ)⁻¹ / B.r)) • X)) τ :=
    (B.contDiff_χ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ hu
  have hχ' : fderiv ℝ B.χ ((B.Rs τ)⁻¹ • X) ((-((B.Rs τ)⁻¹ / B.r)) • X) =
      -(1 / B.r) * dchiR B τ X := by
    rw [show (-((B.Rs τ)⁻¹ / B.r)) • X = (-(1 / B.r)) • ((B.Rs τ)⁻¹ • X) by
      rw [smul_smul]; congr 1; ring, map_smul, smul_eq_mul]; rfl
  rw [hχ'] at hχ
  have h := (hχ.const_mul (soundField B.P.C X)).add
    ((hasDerivAt_Rs_rpow B τ).mul (hχ.const_sub 1))
  refine h.congr_deriv ?_
  rw [dCsT, fderiv_Cs_self]
  simp only [chiR, Background.Cs]
  ring

/-! ### `∂_τ C̄_τ` as a symbol -/

open Background.SpAux (SymbFam) in
/-- `χ(R_τ⁻¹ ·)` is in the class of order `1` on the window. -/
theorem symb_chi_T : SymbFam (AdmT T) (fun τ => chiR B τ) (fun _ _ => 1) := by
  refine ⟨fun τ _ => B.contDiff_χ.comp (contDiff_id.const_smul _), fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, fun τ _ X => ?_⟩
    show ‖iteratedFDeriv ℝ 0 (chiR B τ) X‖ ≤ 1 * 1 * (bracket X)⁻¹ ^ 0
    rw [norm_iteratedFDeriv_zero, chiR, Real.norm_of_nonneg (B.χ_nonneg _)]
    simpa using B.χ_le_one _
  obtain ⟨M, -, hM⟩ := cutoff_deriv_T B.χ B.contDiff_χ (Background.SpAux.locConst_χ B) hk.ne'
    (rhoT_pos B T)
  exact ⟨M, fun τ hτ X => by rw [mul_one]; exact (hM _ (rhoT_le B T hτ) X).1⟩

open Background.SpAux (SymbFam) in
/-- The profile sound speed `C̄` is in the class of order `⟨X⟩^{1−r}` (3.1a). -/
theorem symb_sound_T : SymbFam (AdmT T) (fun _ => soundField B.P.C)
    (fun _ X => bracket X ^ (-B.r + 1)) := by
  refine ⟨fun _ _ => B.P.contDiff_sound, fun k => ?_⟩
  obtain ⟨K, hK⟩ := B.P.sound_decay k
  refine ⟨|K|, fun τ _ X => ?_⟩
  have hJ := bracket_pos X
  have e : bracket X ^ (-B.P.r + 1 - k) = bracket X ^ (-B.r + 1) * (bracket X)⁻¹ ^ k := by
    rw [Real.rpow_sub hJ, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
  refine (hK X).trans ?_
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K)
    (by positivity)) (by positivity)

/-- `tX τ X V` is nonnegative and `tX τ X V` is bounded above by the velocity bracket of `X`. -/
theorem tX_bounds (τ : ℝ) (X V : Vel 3) : 0 ≤ tX τ X V ∧ tX τ X V ≤ bracket X :=
  ⟨(bracket_pos X).le, le_rfl⟩

/-- The rescaled spatial cutoff is a symbol of order one uniformly on the time window. -/
theorem symT_chi : TSym B T (fun _ _ _ => 1) (fun τ X _ => chiR B τ X) :=
  symXt T (tX_bounds) (symb_chi_T B T).1 (fun _ _ _ => zero_le_one) (symb_chi_T B T).2

/-- `⟨X⟩^{1−r} ≤ c⁻¹ C̄_τ` (`SpAux.Cs_bounds`). -/
theorem bracket_rpow_le_Cs : ∃ c : ℝ, 0 < c ∧ ∀ τ X, bracket X ^ (-B.r + 1) ≤ c⁻¹ * B.Cs τ X := by
  obtain ⟨c, Kc, hc, -, hb⟩ := Background.SpAux.Cs_bounds B
  exact ⟨c, hc, fun τ X => by rw [le_inv_mul_iff₀ hc]; exact (hb B ⟨rfl, rfl⟩ τ X).1⟩

/-- The sound field satisfies the time-uniform symbol bounds with the local sound speed as order.
-/
theorem symT_sound : TSym B T (fun τ X _ => B.Cs τ X) (fun _ X _ => soundField B.P.C X) := by
  obtain ⟨c, hc, hcs⟩ := bracket_rpow_le_Cs B
  exact (symXt T (tX_bounds) (symb_sound_T B T).1 (fun _ _ X => (Real.rpow_pos_of_pos
    (bracket_pos X) _).le) (symb_sound_T B T).2).mono (inv_nonneg.2 hc.le)
      fun τ _ X _ => hcs τ X

/-- **Euler operator**: `X·∇_X` preserves basic-scale symbols. -/
theorem TSym.euler {m f : ℝ → PhaseFn} (h : TSym B T m f) :
    TSym B T m (fun τ X V => ∑ k : Fin 3, X k * pdX k (f τ) X V) := by
  refine IsSymbol.sum Finset.univ fun k _ => ?_
  have hX : TSym B T tX (fun _ X _ => X k) :=
    isSymbol_coordX k (fun _ _ X _ => (bracket_pos X).le) (C := 1) zero_le_one
      (fun _ _ X _ => by
        rw [one_mul]; exact (PiLp.norm_apply_le X k).trans (norm_le_bracket X))
      (fun _ _ _ _ => by rw [one_mul])
  have hd := h.pdX k (fun _ _ X _ => bracket_pos X)
  refine (hX.mul hd).congr_order fun τ _ X V => ?_
  simp only [tX]
  field_simp [(bracket_pos X).ne']

/-- `Σₖ Xₖ ∂ₖ w = Dw(X) X`. -/
theorem sum_pdX_eq_fderiv (w : Vel 3 → ℝ) (X V : Vel 3) :
    ∑ k : Fin 3, X k * pdX k (fun Y (_ : Vel 3) => w Y) X V = fderiv ℝ w X X := by
  have e : fderiv ℝ w X X = fderiv ℝ w X (∑ k : Fin 3, X k • EuclideanSpace.single k (1 : ℝ)) :=
    congrArg _ (Background.vec_eq_sum X)
  rw [e, map_sum]
  simp only [map_smul, smul_eq_mul, pdX]

/-- **`∂_τ C̄_τ` is a symbol of order `C̄_τ`** on the window. -/
theorem symT_dCs : TSym B T (fun τ X _ => B.Cs τ X) (fun τ X _ => dCsT B τ X) := by
  obtain ⟨c, hc, hcs⟩ := bracket_rpow_le_Cs B
  have hC := symT_Cs B T (b := tV B) (tX_bounds)
  have hS := symT_sound B T
  have hχ := symT_chi B T
  have e1 := (TSym.euler B T hC).congr fun τ _ X V => sum_pdX_eq_fderiv (B.Cs τ) X V
  have e2 := ((TSym.euler B T hS).congr fun τ _ X V =>
    sum_pdX_eq_fderiv (soundField B.P.C) X V).mul hχ
  have e3 := hS.mul hχ
  have e2' := e2.congr_order (m' := fun τ X _ => B.Cs τ X) fun _ _ _ _ => mul_one _
  have e3' := e3.congr_order (m' := fun τ X _ => B.Cs τ X) fun _ _ _ _ => mul_one _
  refine ((((e1.sub e2').const_mul (-(1 / B.r))).add
    ((hC.sub e3').const_mul ((1 - B.r) / B.r)))).congr fun τ _ X _ => ?_
  rfl

/-- `∂_τ C̄_τ / C̄_τ` is a symbol of order `1`. -/
theorem symT_dCs_div : TSym B T (fun _ _ _ => 1) (fun τ X _ => dCsT B τ X / B.Cs τ X) := by
  have hi := (symT_Cs B T (b := tV B) (tX_bounds)).inv fun τ _ X _ => B.Cs_pos τ X
  refine ((symT_dCs B T).mul hi).congr_order (fun τ _ X _ => ?_) |>.congr fun τ _ X _ => ?_
  · exact mul_inv_cancel₀ (B.Cs_pos τ X).ne'
  · rw [div_eq_mul_inv]

/-! ### `∂_τ Φᵢ` -/

/-- The polynomials `pᵢ` are smooth. -/
theorem contDiff_refPoly_T (i : Fin 5) : ContDiff ℝ ∞ (refPoly i) := by
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ (fun v : Vel 3 => v j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.mul (hc 0)
  · exact contDiff_const.mul (hc 1)
  · exact contDiff_const.mul (hc 2)
  · show ContDiff ℝ ∞ (fun v : Vel 3 => (kappa * ‖v‖ ^ 2 - 3) / √6)
    exact ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const _

/-- `pᵢ µ^{1/2}` is smooth. -/
theorem contDiff_refBasis_T (i : Fin 5) : ContDiff ℝ ∞ (refBasis i) := by
  have e : refBasis i = fun v => refPoly i v *
      (√Background.muConst * Real.exp (-(5 / 12) * ‖v‖ ^ 2)) := by
    funext v
    rw [refBasis, SymCalc.mu_eq_exp, Real.sqrt_mul SymCalc.muConst_pos.le,
      Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
    ring_nf
  rw [e]
  exact (contDiff_refPoly_T i).mul (contDiff_const.mul
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).exp))

/-- `Φᵢ = C̄_τ^{−3/2} (pᵢµ^{1/2})(V̊)`. -/
theorem basis_eq_rpow (i : Fin 5) (τ : ℝ) (X V : Vel 3) :
    B.basis i τ X V = B.Cs τ X ^ (-(3 / 2) : ℝ) * refBasis i (B.Vring τ X V) := by
  have hC := B.Cs_pos τ X
  rw [Background.basis, Background.M1_eq_mu, refBasis,
    Real.sqrt_mul (pow_nonneg (inv_pos.2 hC).le 3)]
  have e : √((B.Cs τ X)⁻¹ ^ 3) = B.Cs τ X ^ (-(3 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.2 hC).le,
      Real.inv_rpow hC.le, ← Real.rpow_neg hC.le]
    norm_num
  rw [e]; ring

/-- The velocity derivative `∂_{V_k} Φᵢ = C̄^{−3/2} C̄⁻¹ D(pᵢµ^{1/2})(V̊) e_k`. -/
theorem pdV_basis_eq (i : Fin 5) (τ : ℝ) (X V : Vel 3) (k : Fin 3) :
    pdV k (B.basis i τ) X V = B.Cs τ X ^ (-(3 / 2) : ℝ) *
      fderiv ℝ (refBasis i) (B.Vring τ X V) ((B.Cs τ X)⁻¹ • EuclideanSpace.single k 1) := by
  set C := B.Cs τ X
  have hf : B.basis i τ X = fun W => C ^ (-(3 / 2) : ℝ) * refBasis i (C⁻¹ • (W - B.Ubar X)) :=
    funext fun W => basis_eq_rpow B i τ X W
  have hin : HasFDerivAt (fun W : Vel 3 => C⁻¹ • (W - B.Ubar X))
      (C⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)) V :=
    ((hasFDerivAt_id V).sub_const _).const_smul C⁻¹
  have hψ := ((contDiff_refBasis_T i).differentiable (by simp) (C⁻¹ • (V - B.Ubar X)))
    |>.hasFDerivAt
  have h : HasFDerivAt (fun W => C ^ (-(3 / 2) : ℝ) * refBasis i (C⁻¹ • (W - B.Ubar X))) _ V :=
    (hψ.comp V hin).const_mul (C ^ (-(3 / 2) : ℝ))
  simp only [pdV]
  rw [hf, h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    ContinuousLinearMap.coe_id', id]
  rfl

/-- The explicit `∂_τ Φᵢ`: `(Ċ/C̄)[−(3/2)Φᵢ − C̄ Σₖ V̊ₖ ∂_{V_k}Φᵢ]`. -/
def dtBasis (i : Fin 5) (τ : ℝ) (X V : Vel 3) : ℝ :=
  dCsT B τ X / B.Cs τ X * (-(3 / 2) * B.basis i τ X V -
    B.Cs τ X * ∑ k : Fin 3, vrT B τ X V k * pdV k (B.basis i τ) X V)

/-- **`∂_τ Φᵢ = dtBasis`**. -/
theorem hasDerivAt_basis_T (i : Fin 5) (τ : ℝ) (X V : Vel 3) :
    HasDerivAt (fun σ => B.basis i σ X V) (dtBasis B i τ X V) τ := by
  have hC0 : 0 < B.Cs τ X := B.Cs_pos τ X
  have hCd := hasDerivAt_Cs_T B τ X
  have h1 := hCd.rpow_const (p := (-(3 / 2) : ℝ)) (Or.inl hC0.ne')
  have h2 : HasDerivAt (fun σ => B.Vring σ X V)
      ((-dCsT B τ X / B.Cs τ X ^ 2) • (V - B.Ubar X)) τ :=
    (hCd.inv hC0.ne').smul_const (V - B.Ubar X)
  have hψ := ((contDiff_refBasis_T i).differentiable (by simp) (B.Vring τ X V)).hasFDerivAt
  have h3 := hψ.comp_hasDerivAt τ h2
  have h := h1.mul h3
  have e : (fun σ => B.basis i σ X V) =
      fun σ => B.Cs σ X ^ (-(3 / 2) : ℝ) * refBasis i (B.Vring σ X V) :=
    funext fun σ => basis_eq_rpow B i σ X V
  rw [e]
  refine h.congr_deriv ?_
  have hV : V - B.Ubar X = B.Cs τ X • B.Vring τ X V := by
    rw [Background.Vring, smul_smul, mul_inv_cancel₀ hC0.ne', one_smul]
  have hsum : ∑ k : Fin 3, vrT B τ X V k * pdV k (B.basis i τ) X V =
      B.Cs τ X ^ (-(3 / 2) : ℝ) * ((B.Cs τ X)⁻¹ *
        fderiv ℝ (refBasis i) (B.Vring τ X V) (B.Vring τ X V)) := by
    simp_rw [pdV_basis_eq B i τ X V, map_smul, smul_eq_mul]
    have e2 : fderiv ℝ (refBasis i) (B.Vring τ X V) (B.Vring τ X V) = ∑ k : Fin 3,
        B.Vring τ X V k * fderiv ℝ (refBasis i) (B.Vring τ X V) (EuclideanSpace.single k 1) := by
      rw [show fderiv ℝ (refBasis i) (B.Vring τ X V) (B.Vring τ X V) =
        fderiv ℝ (refBasis i) (B.Vring τ X V) (∑ k : Fin 3, B.Vring τ X V k •
          EuclideanSpace.single k (1 : ℝ)) from congrArg _ (Background.vec_eq_sum _), map_sum]
      simp only [map_smul, smul_eq_mul]
    rw [e2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [vrT]; ring
  rw [dtBasis, hsum, basis_eq_rpow B i τ X V, hV, Real.rpow_sub_one hC0.ne']
  simp only [Function.comp_apply, map_smul, smul_eq_mul]
  field_simp
  ring

/-- **`∂_τ Φᵢ` is a symbol of order `⟨V̊⟩⁴ M₁^{1/2}`** at the Gaussian scales, on the window. -/
theorem gsymT_dtBasis (i : Fin 5) : TGSym B T (fun τ X V => jvT B τ X V ^ 4 * √(B.M1 τ X V))
    (fun τ => dtBasis B i τ) := by
  have hb := gsymT_basis B T i
  have hga : ∀ τ X V, 0 ≤ gXt B τ X V ∧ gXt B τ X V ≤ bracket X := fun τ X V =>
    ⟨gXt_nonneg B τ X V, gXt_le B τ X V⟩
  have hCs := symT_Cs B T (b := gVt B) hga
  have hterm : ∀ k : Fin 3, TGSym B T (fun τ X V => jvT B τ X V ^ 4 * √(B.M1 τ X V))
      (fun τ X V => B.Cs τ X * (vrT B τ X V k * pdV k (B.basis i τ) X V)) := fun k => by
    have hpd := hb.pdV k fun τ _ X V => by
      have := jvT_pos B τ X V; have := B.Cs_pos τ X; simp only [gVt]; positivity
    refine (hCs.mul ((gsymT_Vring B T k).mul hpd)).congr_order fun τ _ X V => ?_
    have := jvT_pos B τ X V; have := B.Cs_pos τ X
    simp only [gVt]
    field_simp
  have hmain := (((hb.mono (C := 1) zero_le_one fun τ _ X V => by
    have h1 := one_le_jvT B τ X V
    have h0 := Real.sqrt_nonneg (B.M1 τ X V)
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num)) h0).const_mul
      (-(3 / 2))).sub (IsSymbol.sum Finset.univ fun k _ => hterm k))
  refine ((scale_basic_to_gauss B T (symT_dCs_div B T)).mul hmain).congr_order
    (fun τ _ X V => one_mul _) |>.congr fun τ _ X V => ?_
  simp only [dtBasis, Finset.mul_sum]

/-! ### The pointwise bound on the window -/

/-- `Φᵢ` is jointly smooth in `(τ, X, V)`. -/
theorem smT_basis (i : Fin 5) : PhaseCalc.SmT (fun σ => B.basis i σ) := by
  have hV : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 => B.Vring p.1 p.2.1 p.2.2) := by
    unfold Background.Vring
    exact (B.contDiff_Cs3.inv fun p => (B.Cs_pos _ _).ne').smul
      (contDiff_snd.snd.sub (B.contDiff_Ubar.comp contDiff_snd.fst))
  exact ((contDiff_refPoly_T i).comp hV).mul B.contDiff_sqrtM1

/-- `PhaseCalc.dt (fun σ => B.basis i σ) τ` equals `dtBasis B i τ`. -/
theorem dt_basis (i : Fin 5) (τ : ℝ) : PhaseCalc.dt (fun σ => B.basis i σ) τ = dtBasis B i τ := by
  funext X V
  exact (hasDerivAt_basis_T B i τ X V).deriv

/-- `∂_τ^j ∂^α_X ∂^β_V Φᵢ = ∂^α_X ∂^β_V (∂_τ^j Φᵢ)` for `j ≤ 1`. -/
theorem iteratedDeriv_pdXV_basis (i : Fin 5) (α β : MI) (τ : ℝ) (X V : Vel 3) :
    iteratedDeriv 1 (fun σ => pdXV α β (B.basis i σ) X V) τ =
      pdXV α β (dtBasis B i τ) X V := by
  rw [iteratedDeriv_one, ← dt_basis B i τ, PhaseCalc.pdXV_dt (smT_basis B i)]
  rfl

/-- On the window, `⟨V̊⟩^N M₁^{1/2} ≤ K e^{−a|V − Ū|²}`. -/
theorem jvT_pow_sqrtM1_le (N : ℕ) : ∃ K a : ℝ, 0 ≤ K ∧ 0 < a ∧ ∀ τ, AdmT T τ → ∀ X V,
    jvT B τ X V ^ N * √(B.M1 τ X V) ≤ K * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2)) := by
  obtain ⟨c, hc, hcs⟩ := Cs_lower_T B T
  obtain ⟨KT, hKT, hKs⟩ := Cs_upper_T B T
  obtain ⟨K, hK0, hK⟩ := bracket_pow_mul_exp_le (E := Vel 3) N (b := 5 / 12) (by norm_num)
  refine ⟨√Background.muConst * c ^ (-(3 / 2) : ℝ) * K, 5 / 24 / KT ^ 2, by positivity,
    by positivity, fun τ hτ X V => ?_⟩
  have hC := B.Cs_pos τ X
  have hcC := hcs τ hτ X
  have hCK := hKs τ hτ X
  have hM : √(B.M1 τ X V) = √Background.muConst * B.Cs τ X ^ (-(3 / 2) : ℝ) *
      Real.exp (-(5 / 12 * ‖vrT B τ X V‖ ^ 2)) := by
    have e1 : √(B.Cs τ X ^ (-3 : ℝ)) = B.Cs τ X ^ (-(3 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hC.le]; norm_num
    have e2 : √(Real.exp (-(5 / 6) * ‖vrT B τ X V‖ ^ 2)) =
        Real.exp (-(5 / 12 * ‖vrT B τ X V‖ ^ 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
    rw [M1_eq_expT, Real.sqrt_mul SymCalc.muConst_pos.le,
      Real.sqrt_mul (Real.rpow_pos_of_pos hC _).le, e1, e2]
    ring
  have hCp : B.Cs τ X ^ (-(3 / 2) : ℝ) ≤ c ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hc hcC (by norm_num)
  have hvr : ‖V - B.Ubar X‖ ^ 2 / KT ^ 2 ≤ ‖vrT B τ X V‖ ^ 2 := by
    have e : ‖vrT B τ X V‖ = (B.Cs τ X)⁻¹ * ‖V - B.Ubar X‖ := by
      rw [vrT, Background.Vring, norm_smul, Real.norm_of_nonneg (inv_pos.2 hC).le]
    rw [e, mul_pow, inv_pow, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hC.le hCK 2)
  have hexp : Real.exp (-(5 / 12 / 2 * ‖vrT B τ X V‖ ^ 2)) ≤
      Real.exp (-(5 / 24 / KT ^ 2 * ‖V - B.Ubar X‖ ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have : 5 / 24 / KT ^ 2 * ‖V - B.Ubar X‖ ^ 2 = 5 / 24 * (‖V - B.Ubar X‖ ^ 2 / KT ^ 2) := by
      ring
    rw [this]; nlinarith
  have hJ := hK (vrT B τ X V)
  calc jvT B τ X V ^ N * √(B.M1 τ X V)
      = √Background.muConst * B.Cs τ X ^ (-(3 / 2) : ℝ) *
          (bracket (vrT B τ X V) ^ N * Real.exp (-(5 / 12 * ‖vrT B τ X V‖ ^ 2))) := by
        rw [hM, jvT]; ring
    _ ≤ √Background.muConst * c ^ (-(3 / 2) : ℝ) *
          (K * Real.exp (-(5 / 12 / 2 * ‖vrT B τ X V‖ ^ 2))) := by
        have := bracket_pos (vrT B τ X V)
        gcongr
    _ ≤ √Background.muConst * c ^ (-(3 / 2) : ℝ) *
          (K * Real.exp (-(5 / 24 / KT ^ 2 * ‖V - B.Ubar X‖ ^ 2))) := by
        gcongr
    _ = _ := by ring

/-- **Bridge**: a Gaussian-scale symbol of order `⟨V̊⟩⁴ M₁^{1/2}` on the window satisfies
`|∂^α_X ∂^β_V f| ≤ K ⟨X⟩^{−|α|} e^{−a|V − Ū|²}`. -/
theorem TGSym.pdXV_gauss_le {f : ℝ → PhaseFn}
    (hf : TGSym B T (fun τ X V => jvT B τ X V ^ 4 * √(B.M1 τ X V)) f) (α β : MI) :
    ∃ K a : ℝ, 0 ≤ K ∧ 0 < a ∧ ∀ τ, AdmT T τ → ∀ X V,
      |pdXV α β (f τ) X V| ≤ K * (bracket X)⁻¹ ^ α.abs * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2)) := by
  obtain ⟨C, hC0, h⟩ := hf.pdXV_le α β
  obtain ⟨c, hc, hcs⟩ := Cs_lower_T B T
  set na := α.abs
  set nb := β.abs
  obtain ⟨K, a, hK0, ha, hK⟩ := jvT_pow_sqrtM1_le B T (4 + 2 * na + nb)
  refine ⟨C * (c ^ nb)⁻¹ * K, a, by positivity, ha, fun τ hτ X V => ?_⟩
  have h1 := h τ hτ X V
  rw [← PhaseCalc.pdXV_gen, ← PhaseCalc.abs_gen, ← PhaseCalc.abs_gen] at h1
  have hJ := bracket_pos X
  have hv := jvT_pos B τ X V
  have hCs := B.Cs_pos τ X
  have hG : gXt B τ X V ^ na * gVt B τ X V ^ nb =
      bracket X ^ na * B.Cs τ X ^ nb * (jvT B τ X V ^ (2 * na + nb))⁻¹ := by
    simp only [gXt, gVt, mul_pow, inv_pow, ← pow_mul, pow_add]
    ring
  have hGpos : 0 < bracket X ^ na * B.Cs τ X ^ nb * (jvT B τ X V ^ (2 * na + nb))⁻¹ := by
    positivity
  rw [hG, abs_mul, abs_of_pos hGpos] at h1
  have h2 : |pdXV α β (f τ) X V| ≤ C * (jvT B τ X V ^ 4 * √(B.M1 τ X V)) /
      (bracket X ^ na * B.Cs τ X ^ nb * (jvT B τ X V ^ (2 * na + nb))⁻¹) := by
    rw [le_div_iff₀ hGpos, mul_comm]; exact h1
  have hM := Real.sqrt_nonneg (B.M1 τ X V)
  have e : C * (jvT B τ X V ^ 4 * √(B.M1 τ X V)) /
      (bracket X ^ na * B.Cs τ X ^ nb * (jvT B τ X V ^ (2 * na + nb))⁻¹) =
      C * (B.Cs τ X ^ nb)⁻¹ * (bracket X ^ na)⁻¹ *
        (jvT B τ X V ^ (4 + 2 * na + nb) * √(B.M1 τ X V)) := by
    rw [pow_add, pow_add, pow_add]; field_simp
  have hcb : (B.Cs τ X ^ nb)⁻¹ ≤ (c ^ nb)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hc.le (hcs τ hτ X) nb)
  refine h2.trans (e.le.trans ?_)
  calc C * (B.Cs τ X ^ nb)⁻¹ * (bracket X ^ na)⁻¹ *
        (jvT B τ X V ^ (4 + 2 * na + nb) * √(B.M1 τ X V))
      ≤ C * (c ^ nb)⁻¹ * (bracket X ^ na)⁻¹ *
        (K * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2))) :=
        mul_le_mul (by gcongr) (hK τ hτ X V) (by positivity) (by positivity)
    _ = _ := by rw [inv_pow]; ring

/-- **The basis on the window**: for `j ≤ 1` and `τ ∈ [−T, T]`,
`|∂_τ^j ∂^α_X ∂^β_V Φᵢ(τ, X, V)| ≤ K ⟨X⟩^{−|α|} e^{−a|V − Ū(X)|²}` (`K`, `a` depend on `T`). -/
theorem basis_time_bound (i : Fin 5) (α β : MI) (j : ℕ) (hj : j ≤ 1) :
    ∃ K a : ℝ, 0 ≤ K ∧ 0 < a ∧ ∀ τ ∈ Icc (-T) T, ∀ X V,
      |iteratedDeriv j (fun σ => pdXV α β (B.basis i σ) X V) τ| ≤
        K * (bracket X)⁻¹ ^ α.abs * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2)) := by
  interval_cases j
  · have hb := (gsymT_basis B T i).mono (C := 1)
      (m' := fun τ X V => jvT B τ X V ^ 4 * √(B.M1 τ X V)) zero_le_one fun τ _ X V => by
      have h1 := one_le_jvT B τ X V
      have h0 := Real.sqrt_nonneg (B.M1 τ X V)
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num)) h0
    obtain ⟨K, a, hK, ha, h⟩ := TGSym.pdXV_gauss_le B T hb α β
    exact ⟨K, a, hK, ha, fun τ hτ X V => by rw [iteratedDeriv_zero]; exact h τ hτ X V⟩
  · obtain ⟨K, a, hK, ha, h⟩ := TGSym.pdXV_gauss_le B T (gsymT_dtBasis B T i) α β
    exact ⟨K, a, hK, ha, fun τ hτ X V => by
      rw [iteratedDeriv_pdXV_basis]; exact h τ hτ X V⟩

end SymCalcT

end KineticTheory.Implosion
