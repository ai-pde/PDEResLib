import PDEResLib.KineticTheory.Implosion.Spaces.DerivDM
import PDEResLib.KineticTheory.Implosion.Spaces.ProjMacroAux

/-!
# Lemma C.13 and Lemma A.1: auxiliary material

Laplacian bounds and a tail integral (`Background.LapAux`), the error bounds of `C̄_s³`
(`SpAux.Cs3_error_deriv_le`), and the auxiliary material for `‖F_M(W)‖_{Y^k_η} ≍ ‖W‖_{X^k_η}`
(`Background.FMAux`: coordinates of `F_M(W)`, `F_M(W)` as a sum `Σ wᵢ Φᵢ`, the `L²` bounds of
its weighted derivatives, the integrands of `Xᵏ_η`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal Laplacian

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos bracket_rpow_sub_nat contDiff_bracket_rpow norm_le_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

open FluidEquations.CompressibleEuler.Implosion (soundField velField)

/-! ### Appendix C.3 and A.1 -/


/-! ### Laplacian bounds and a tail integral (auxiliary) -/

namespace LapAux

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The tail integral `∫_{|X| ≥ R} |X|^p = R^{p+3} ∫_{|X| ≥ 1} |X|^p`, `p < −3`. -/
theorem tail_integral {p : ℝ} (hp : p < -3) : ∃ I : ℝ, ∀ R : ℝ, 1 ≤ R →
    Integrable (Set.indicator {X : Vel 3 | R ≤ ‖X‖} fun X => ‖X‖ ^ p) ∧
    ∫ X, Set.indicator {X : Vel 3 | R ≤ ‖X‖} (fun X => ‖X‖ ^ p) X = R ^ (p + 3) * I := by
  refine ⟨∫ X, Set.indicator {X : Vel 3 | 1 ≤ ‖X‖} (fun X => ‖X‖ ^ p) X, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  constructor
  · have hint : Integrable (fun X : Vel 3 => ((1 : ℝ) + ‖X‖ ^ 2) ^ (-(-p) / 2)) :=
      integrable_rpow_neg_one_add_norm_sq (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
    refine (hint.const_mul (2 ^ (-p / 2))).mono' ?_ (Filter.Eventually.of_forall fun X => ?_)
    · refine (Measurable.indicator ?_ (measurableSet_le measurable_const
        measurable_norm)).aestronglyMeasurable
      exact measurable_norm.pow_const _
    · by_cases hX : X ∈ {X : Vel 3 | R ≤ ‖X‖}
      · rw [Set.indicator_of_mem hX]
        have hX' : R ≤ ‖X‖ := hX
        have hn : 0 < ‖X‖ := by linarith
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hn.le _), neg_neg]
        have h1 : (1 : ℝ) + ‖X‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 := by nlinarith
        have h2 : (2 * ‖X‖ ^ 2) ^ (p / 2) ≤ ((1 : ℝ) + ‖X‖ ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
        have h3 : (‖X‖ ^ 2) ^ (p / 2) = ‖X‖ ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; push_cast; ring
        have e : (2 : ℝ) ^ (-p / 2) * 2 ^ (p / 2) = 1 := by
          rw [← Real.rpow_add (by norm_num), show -p / 2 + p / 2 = (0 : ℝ) by ring,
            Real.rpow_zero]
        calc ‖X‖ ^ p = 2 ^ (-p / 2) * (2 ^ (p / 2) * ‖X‖ ^ p) := by
              rw [← mul_assoc, e, one_mul]
          _ = 2 ^ (-p / 2) * (2 * ‖X‖ ^ 2) ^ (p / 2) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), h3]
          _ ≤ _ := by gcongr
      · rw [Set.indicator_of_notMem hX, norm_zero]; positivity
  · have e : (Set.indicator {X : Vel 3 | R ≤ ‖X‖} fun X => ‖X‖ ^ p) = fun Y =>
        R ^ p * Set.indicator {X : Vel 3 | 1 ≤ ‖X‖} (fun X => ‖X‖ ^ p) (R⁻¹ • Y) := by
      funext Y
      have hn : ‖R⁻¹ • Y‖ = R⁻¹ * ‖Y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le)]
      by_cases hY : R ≤ ‖Y‖
      · have hY' : 1 ≤ ‖R⁻¹ • Y‖ := by rw [hn, le_inv_mul_iff₀ hR0, mul_one]; exact hY
        rw [Set.indicator_of_mem (show Y ∈ {X : Vel 3 | R ≤ ‖X‖} from hY),
          Set.indicator_of_mem (show R⁻¹ • Y ∈ {X : Vel 3 | 1 ≤ ‖X‖} from hY'), hn,
          Real.mul_rpow (inv_nonneg.2 hR0.le) (norm_nonneg _), Real.inv_rpow hR0.le]
        field_simp
      · have hY' : ¬ 1 ≤ ‖R⁻¹ • Y‖ := by rw [hn, le_inv_mul_iff₀ hR0, mul_one]; exact hY
        rw [Set.indicator_of_notMem (show Y ∉ {X : Vel 3 | R ≤ ‖X‖} from hY),
          Set.indicator_of_notMem (show R⁻¹ • Y ∉ {X : Vel 3 | 1 ≤ ‖X‖} from hY'), mul_zero]
    rw [e, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ hR0.le,
      finrank_euclideanSpace_fin, smul_eq_mul, show p + 3 = p + ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_add hR0, Real.rpow_natCast]
    ring

end LapAux

namespace SpAux

/-- `‖∇ᵐ(C̄_s³ E)‖ ≲ R_s^{3−3r} ⟨X⟩^{−r−m} 1_{|X| ≥ R_s}` for `E = E_U, E_P`. -/
theorem Cs3_error_deriv_le (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X,
    ‖iteratedFDeriv ℝ m (fun Y => B'.Cs s Y ^ 3 • B'.errorU s Y) X‖ ≤
      K * (B'.Rs s ^ (3 - 3 * B.r) * bracket X ^ (-B.r) *
        Set.indicator {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} 1 X) * (bracket X)⁻¹ ^ m ∧
    ‖iteratedFDeriv ℝ m (fun Y => B'.Cs s Y ^ 3 * B'.errorP s Y) X‖ ≤
      K * (B'.Rs s ^ (3 - 3 * B.r) * bracket X ^ (-B.r) *
        Set.indicator {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} 1 X) * (bracket X)⁻¹ ^ m := by
  choose A hA using ((symb_Cs B).pow (fun j X => (j.1.Cs_pos j.2 X).le) 3).2
  choose Ke hKe using B.errorC_errorU_deriv_le
  obtain ⟨c, C', hc, hcomp⟩ := B.Cs_comparable
  set SA := ∑ i ∈ Finset.range (m + 1), |A i| with hSA
  set SE := ∑ i ∈ Finset.range (m + 1), |Ke i| with hSE
  have hSA' : ∀ i ≤ m, |A i| ≤ SA := fun i hi => Finset.single_le_sum
    (f := fun i => |A i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  have hSE' : ∀ i ≤ m, |Ke i| ≤ SE := fun i hi => Finset.single_le_sum
    (f := fun i => |Ke i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  have hSA0 : 0 ≤ SA := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSE0 : 0 ≤ SE := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set C2 := 2 * max C' 0 with hC2
  refine ⟨2 ^ m * SA * (3 * SE) * C2 ^ 3, by positivity, fun B' hB' s hs X => ?_⟩
  have hJ := bracket_pos X
  set t := (bracket X)⁻¹ with ht
  have ht0 : 0 ≤ t := inv_nonneg.2 hJ.le
  set R := B'.Rs s with hR
  have hR1 : 1 ≤ R := one_le_Rs B' hs
  set ind := Set.indicator {Y : Vel 3 | R ≤ ‖Y‖} (1 : Vel 3 → ℝ) X with hind
  have hind0 : 0 ≤ ind := Set.indicator_nonneg (fun _ _ => zero_le_one) X
  have hC := B'.Cs_pos s X
  have hCs : ContDiff ℝ ∞ (fun Y => B'.Cs s Y ^ 3) := (contDiff_Cs B' s).pow 3
  -- the cube of the sound speed on the support
  have hC3 : B'.Cs s X ^ 3 * ind ≤ C2 ^ 3 * R ^ (3 - 3 * B.r) * ind := by
    by_cases hX : R ≤ ‖X‖
    · have hi : ind = 1 := by simp [hind, hX]
      rw [hi, mul_one, mul_one]
      have h := (hcomp B'.R0 B'.one_le_R0 s hs X).2
      rw [← sibling_eq B hB'] at h
      have hJR : bracket X ^ (-B.r + 1) ≤ R ^ (-B.r + 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (hX.trans (norm_le_bracket X))
          (by linarith [B.P.one_lt_r])
      have hRp : 0 < R ^ (-B.r + 1) := Real.rpow_pos_of_pos (by linarith) _
      have h2 : B'.Cs s X ≤ C2 * R ^ (-B.r + 1) := by
        refine h.trans ?_
        rw [hC2]
        have : C' ≤ max C' 0 := le_max_left _ _
        have h0 : 0 ≤ max C' 0 := le_max_right _ _
        nlinarith [Real.rpow_pos_of_pos hJ (-B.r + 1)]
      have e : R ^ (3 - 3 * B.r) = (R ^ (-B.r + 1)) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
      rw [e, ← mul_pow]
      exact pow_le_pow_left₀ hC.le h2 3
    · have hi : ind = 0 := by simp [hind, hX]
      rw [hi]; simp
  -- the errors
  have hE : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (B'.errorC s) X‖ +
      ‖iteratedFDeriv ℝ i (B'.errorU s) X‖ ≤ SE * bracket X ^ (-B.r) * ind * t ^ i := by
    intro i hi
    have h := hKe i B'.R0 B'.one_le_R0 s hs X
    rw [← sibling_eq B hB', bracket_rpow_sub_nat] at h
    refine h.trans ?_
    have h1 := (le_abs_self (Ke i)).trans (hSE' i hi)
    have h2 : 0 ≤ bracket X ^ (-B.r) * t ^ i := by positivity
    calc Ke i * (bracket X ^ (-B.r) * t ^ i) * ind ≤ SE * (bracket X ^ (-B.r) * t ^ i) * ind := by
          gcongr
      _ = _ := by ring
  have hCb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun Y => B'.Cs s Y ^ 3) X‖ ≤
      SA * B'.Cs s X ^ 3 * t ^ i := by
    intro i hi
    have h := hA i (B', s) ⟨hB', hs⟩ X
    simp only at h
    refine h.trans ?_
    have := (le_abs_self (A i)).trans (hSA' i hi)
    gcongr
  have hfin : ∀ Z : ℝ, 0 ≤ Z → Z ≤ 2 ^ m * (SA * B'.Cs s X ^ 3) * (3 * SE * bracket X ^ (-B.r) *
      ind) *
      t ^ m → Z ≤ 2 ^ m * SA * (3 * SE) * C2 ^ 3 * (R ^ (3 - 3 * B.r) * bracket X ^ (-B.r) * ind) *
        t ^ m := by
    intro Z _ hZ
    refine hZ.trans ?_
    have : 0 ≤ 2 ^ m * SA * (3 * SE) := by positivity
    have hJr : 0 ≤ bracket X ^ (-B.r) * t ^ m := by positivity
    calc 2 ^ m * (SA * B'.Cs s X ^ 3) * (3 * SE * bracket X ^ (-B.r) * ind) * t ^ m =
        2 ^ m * SA * (3 * SE) * (B'.Cs s X ^ 3 * ind) * bracket X ^ (-B.r) * t ^ m := by ring
      _ ≤
        2 ^ m * SA * (3 * SE) * (C2 ^ 3 * R ^ (3 - 3 * B.r) * ind) * bracket X ^ (-B.r) * t ^ m :=
            by
          gcongr
      _ = _ := by ring
  constructor
  · refine hfin _ (norm_nonneg _) ?_
    refine norm_iteratedFDeriv_smul_le_geom hCs (contDiff_errorU B' s) X m hCb fun i hi => ?_
    have := hE i hi
    have h0 : 0 ≤ SE * bracket X ^ (-B.r) * ind * t ^ i := by positivity
    nlinarith [norm_nonneg (iteratedFDeriv ℝ i (B'.errorC s) X)]
  · have hP : B'.errorP s = fun Y => (3 : ℝ) • B'.errorC s Y :=
      funext fun Y => by rw [(B'.errorRho_eq s Y).2, smul_eq_mul]
    have hPc : ContDiff ℝ ∞ (B'.errorP s) := by
      rw [hP]; exact (contDiff_errorC B' s).const_smul _
    refine hfin _ (norm_nonneg _) ?_
    refine norm_iteratedFDeriv_mul_le_geom hCs hPc X m hCb fun i hi => ?_
    rw [hP, show (fun Y => (3 : ℝ) • B'.errorC s Y) = (3 : ℝ) • B'.errorC s from rfl,
      iteratedFDeriv_const_smul_apply ((contDiff_errorC B' s).contDiffAt.of_le
        (by exact_mod_cast le_top)), norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have := hE i hi
    have h0 : 0 ≤ SE * bracket X ^ (-B.r) * ind * t ^ i := by positivity
    nlinarith [norm_nonneg (iteratedFDeriv ℝ i (B'.errorU s) X)]

end SpAux

/-! ### Lemma C.13: auxiliary material -/

namespace FMAux

/-- `(Σᵢ xᵢ)² ≤ n Σᵢ xᵢ²`. -/
theorem sq_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 :=
  sq_sum_le_card_mul_sum_sq

/-- The coefficient map `w ↦ cᵢ(w)` of `F_M` as a continuous linear form. -/
def fmL (i : Fin 5) : (Vel 3 × ℝ × ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => fmCoef w i
      map_add' := fun a b => by fin_cases i <;> simp [fmCoef] <;> ring
      map_smul' := fun c a => by fin_cases i <;> simp [fmCoef] <;> ring }

/-- `fmL i w` equals `fmCoef w i`. -/
theorem fmL_apply (i : Fin 5) (w : Vel 3 × ℝ × ℝ) : fmL i w = fmCoef w i := rfl

/-- `Σᵢ cᵢ(w)² = (5/3)(|w₁|² + w₂² + (3/2) w₃²)`. -/
theorem sum_fmCoef_sq (w : Vel 3 × ℝ × ℝ) :
    ∑ i, fmCoef w i ^ 2 = 5 / 3 * (‖w.1‖ ^ 2 + w.2.1 ^ 2 + 3 / 2 * w.2.2 ^ 2) := by
  have h6 : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hk : (√kappa) ^ 2 = 5 / 3 := by rw [Real.sq_sqrt (by norm_num [kappa])]; rfl
  have hn : ‖w.1‖ ^ 2 = w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_three]
  have e0 : fmCoef w 0 = w.2.1 + w.2.2 := rfl
  have e1 : fmCoef w 1 = √kappa * w.1 0 := rfl
  have e2 : fmCoef w 2 = √kappa * w.1 1 := rfl
  have e3 : fmCoef w 3 = √kappa * w.1 2 := rfl
  have e4 : fmCoef w 4 = (2 * w.2.1 - 3 * w.2.2) / √6 := rfl
  rw [Fin.sum_univ_five, e0, e1, e2, e3, e4, hn, div_pow, h6, mul_pow, mul_pow, mul_pow, hk]
  ring

/-- `Δᵏ` commutes with continuous linear maps. -/
theorem lapIter_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : Vel 3 → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    lapIter k (fun X => L (f X)) = fun X => L (lapIter k f X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [LapAux.lapIter_succ, LapAux.lapIter_succ, ih]
    funext X
    have h2 : ContDiffAt ℝ 2 (lapIter k f) X :=
      (LapAux.contDiff_lapIter hf k).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    exact h2.laplacian_CLM_comp_left (l := L)

end FMAux

namespace FMAux

/-- The weighted `X`-derivatives of order `≤ m`: `Σ_{j ≤ m} Σ_{|r| = j} (φ₁ʲ ∂^r u)²`. -/
def En (Wt : SpatialWeight) (m : ℕ) (u : Vel 3 → ℝ) (X : Vel 3) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ∑ r : Fin j → Fin 3,
    (Wt.φ X ^ j * PhaseCalc.dXL (List.ofFn r) u X) ^ 2

/-- `En Wt m u X` is nonnegative. -/
theorem En_nonneg (Wt : SpatialWeight) (m : ℕ) (u : Vel 3 → ℝ) (X : Vel 3) : 0 ≤ En Wt m u X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- If `t.length ≤ m`, then `(Wt.φ X ^ t.length * PhaseCalc.dXL t u X) ^ 2` is bounded above by
`En Wt m u X`. -/
theorem le_En (Wt : SpatialWeight) {m : ℕ} (u : Vel 3 → ℝ) (X : Vel 3) {t : List (Fin 3)}
    (ht : t.length ≤ m) : (Wt.φ X ^ t.length * PhaseCalc.dXL t u X) ^ 2 ≤ En Wt m u X := by
  have h1 : (Wt.φ X ^ t.length * PhaseCalc.dXL t u X) ^ 2 ≤ ∑ r : Fin t.length → Fin 3,
      (Wt.φ X ^ t.length * PhaseCalc.dXL (List.ofFn r) u X) ^ 2 := by
    have h := Finset.single_le_sum (f := fun r : Fin t.length → Fin 3 =>
      (Wt.φ X ^ t.length * PhaseCalc.dXL (List.ofFn r) u X) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ t.get)
    simpa only [List.ofFn_get] using h
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun j => ∑ r : Fin j → Fin 3,
    (Wt.φ X ^ j * PhaseCalc.dXL (List.ofFn r) u X) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega))

/-- If `u` is smooth, then `En Wt m u` is continuous. -/
theorem continuous_En (Wt : SpatialWeight) (m : ℕ) {u : Vel 3 → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous (En Wt m u) := by
  unfold En
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun r _ =>
    ((Wt.contDiff.continuous.pow j).mul (PhaseCalc.contDiff_dXL hu _).continuous).pow 2

/-- `∫ |Σᵢ cᵢ Φᵢ|² dV = Σᵢ cᵢ²` (orthonormality of the basis (2.20)). -/
theorem lintegral_sum_basis_sq (B' : Background) (c : Fin 5 → ℝ) (s : ℝ) (X : Vel 3) :
    ∫⁻ V, ENNReal.ofReal ((∑ i, c i * B'.basis i s X V) ^ 2) = ENNReal.ofReal (∑ i, c i ^ 2) := by
  have hint : Integrable (fun V => (∑ i, c i * B'.basis i s X V) ^ 2) := by
    have : (fun V => (∑ i, c i * B'.basis i s X V) ^ 2) = fun V =>
        ∑ i, ∑ j, (c i * c j) * (B'.basis i s X V * B'.basis j s X V) := by
      funext V; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (B'.integrable_basis_mul i j s X).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun V => sq_nonneg _)]
  congr 1
  have e : (fun V => (∑ i, c i * B'.basis i s X V) ^ 2) = fun V =>
      ∑ j, c j * ((∑ i, c i * B'.basis i s X V) * B'.basis j s X V) := by
    funext V; rw [sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [e, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    have h := B'.pairV_sum_basis c s X j
    unfold pairV at h
    rw [h, sq]
  · intro j _
    refine Integrable.const_mul ?_ _
    have : (fun V => (∑ i, c i * B'.basis i s X V) * B'.basis j s X V) = fun V =>
        ∑ i, c i * (B'.basis i s X V * B'.basis j s X V) := by
      funext V; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun i _ => (B'.integrable_basis_mul i j s X).const_mul (c i)

end FMAux

namespace FMAux

/-- The coefficients `wᵢ = cᵢ(W)` of `F_M(W) = Σᵢ wᵢ Φᵢ`. -/
def wc (W : MacroField) (i : Fin 5) : Vel 3 → ℝ := fun X => fmCoef (W X) i

/-- If `W` is smooth, then `wc W i` is smooth. -/
theorem contDiff_wc {W : MacroField} (hW : ContDiff ℝ ∞ W) (i : Fin 5) :
    ContDiff ℝ ∞ (wc W i) := (fmL i).contDiff.comp hW

/-- `B'.FM s W` is given pointwise by `fun X V => ∑ i, PhaseCalc.mulX (wc W i) (B'.basis i s) X
V`. -/
theorem FM_eq_mulX (B' : Background) (s : ℝ) (W : MacroField) :
    B'.FM s W = fun X V => ∑ i, PhaseCalc.mulX (wc W i) (B'.basis i s) X V :=
  funext fun X => funext fun V => B'.FM_eq_sum s W X V

/-- If `W` is smooth, then `B'.FM s W` is jointly smooth. -/
theorem sm_FM (B' : Background) (s : ℝ) {W : MacroField} (hW : ContDiff ℝ ∞ W) :
    PhaseCalc.Sm (B'.FM s W) := by
  rw [FM_eq_mulX]
  have : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 =>
      ∑ i, PhaseCalc.mulX (wc W i) (B'.basis i s) p.1 p.2) :=
    ContDiff.sum fun i _ => (sm_basis B' i s).mulX (contDiff_wc hW i)
  exact this

/-- `FM_Dab_L2_le` with `E_m`, `m ≥ |α|`, in place of `E_n` (`V`-derivatives fall on the
basis only). -/
theorem FM_Dab_L2_le' (B : Background) (Wt : SpatialWeight) (n m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X,
      ∀ p ∈ miPairs n, p.1.abs ≤ m →
        ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.FM s W) X V ^ 2) ≤
          ENNReal.ofReal (K * ∑ i, En Wt m (wc W i) X) := by
  obtain ⟨K2, hK20, hK2⟩ := basis_Dab_L2 B Wt n
  refine ⟨10 * (1 + 4 ^ n) * K2, by positivity, fun B' hB' s hs W hW X p hp hpm => ?_⟩
  obtain ⟨α, β⟩ := p
  have hp' := PhaseCalc.mem_miPairs.1 hp
  simp only at hp' hpm ⊢
  set L := PhaseCalc.partsNR (PhaseCalc.lX α) with hL
  set N := L.length with hN
  have hN2 : N + 1 = 2 ^ α.abs := by rw [hN, hL, PhaseCalc.length_partsNR, PhaseCalc.length_lX]
  have hNn : (N : ℝ) ≤ 2 ^ n := by
    have : 2 ^ α.abs ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (show N ≤ 2 ^ n by omega)
  have hwc := contDiff_wc hW
  -- coefficients and velocity factors
  obtain ⟨a, ha_def⟩ : ∃ a : Fin 5 → ℝ, a = fun i =>
      Wt.φ X ^ α.abs * PhaseCalc.dXL (PhaseCalc.lX α) (wc W i) X := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A : Fin 5 × Fin N → ℝ, A = fun q => Wt.φ X ^ (L[q.2.1]).1.length *
      PhaseCalc.dXL (L[q.2.1]).1 (wc W q.1) X := ⟨_, rfl⟩
  obtain ⟨g, hg_def⟩ : ∃ g : Fin 5 ⊕ (Fin 5 × Fin N) → Vel 3 → ℝ, g = Sum.elim
      (fun i V => B'.Dab Wt s 0 β (B'.basis i s) X V)
      (fun q V => B'.Dab Wt s (PhaseCalc.cnt (L[q.2.1]).2) β (B'.basis q.1 s) X V) := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : Fin 5 ⊕ (Fin 5 × Fin N) → ℝ, c = Sum.elim
      (fun i => 10 * a i ^ 2) (fun q => 10 * N * A q ^ 2) := ⟨_, rfl⟩
  have hexp : ∀ V, B'.Dab Wt s α β (B'.FM s W) X V =
      ∑ i, (a i * g (Sum.inl i) V + ∑ j : Fin N, A (i, j) * g (Sum.inr (i, j)) V) := by
    intro V
    rw [FM_eq_mulX, Dab_finsum B' Wt s _ (fun i => (sm_basis B' i s).mulX (hwc i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Dab_mulX_eq B' Wt s (hwc i) (sm_basis B' i s) α β X V, ha_def, hA_def, hg_def]
    rfl
  have hpt : ∀ V, B'.Dab Wt s α β (B'.FM s W) X V ^ 2 ≤ ∑ x, c x * g x V ^ 2 := by
    intro V
    have hR : ∑ x, c x * g x V ^ 2 = ∑ i, 10 * a i ^ 2 * g (Sum.inl i) V ^ 2 +
        ∑ i, ∑ j : Fin N, 10 * N * A (i, j) ^ 2 * g (Sum.inr (i, j)) V ^ 2 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, hc_def]; rfl
    rw [hexp, hR]
    refine (sq_sum_le _ _).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    have h1 : ∀ i : Fin 5,
        (a i * g (Sum.inl i) V + ∑ j : Fin N, A (i, j) * g (Sum.inr (i, j)) V) ^ 2
        ≤ 2 * (a i ^ 2 * g (Sum.inl i) V ^ 2) +
          2 * N * ∑ j : Fin N, A (i, j) ^ 2 * g (Sum.inr (i, j)) V ^ 2 := by
      intro i
      have h2 := sq_sum_le (Finset.univ : Finset (Fin N)) fun j => A (i, j) * g (Sum.inr (i, j)) V
      simp only [Finset.card_univ, Fintype.card_fin, mul_pow] at h2
      nlinarith [sq_nonneg (a i * g (Sum.inl i) V - ∑ j : Fin N, A (i, j) * g (Sum.inr (i, j)) V)]
    calc (5 : ℝ) * ∑ i, (a i * g (Sum.inl i) V + ∑ j : Fin N, A (i, j) * g (Sum.inr (i, j)) V) ^ 2
        ≤ 5 * ∑ i : Fin 5, (2 * (a i ^ 2 * g (Sum.inl i) V ^ 2) +
          2 * N * ∑ j : Fin N, A (i, j) ^ 2 * g (Sum.inr (i, j)) V ^ 2) := by
          gcongr with i; exact h1 i
      _ = _ := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ => by ring
  have hcont : ∀ x, Continuous (g x) := by
    intro x
    rcases x with i | q
    · rw [hg_def, Sum.elim_inl]
      have h : Continuous ((fun q : Vel 3 × Vel 3 => B'.Dab Wt s 0 β (B'.basis i s) q.1 q.2) ∘
          fun V : Vel 3 => (X, V)) :=
        (SpAux.continuous_Dab B' Wt s 0 β (sm_basis B' i s)).comp
          (continuous_const.prodMk continuous_id)
      exact h
    · rw [hg_def, Sum.elim_inr]
      have h : Continuous ((fun p : Vel 3 × Vel 3 => B'.Dab Wt s (PhaseCalc.cnt (L[q.2.1]).2) β
          (B'.basis q.1 s) p.1 p.2) ∘ fun V : Vel 3 => (X, V)) :=
        (SpAux.continuous_Dab B' Wt s _ β (sm_basis B' q.1 s)).comp
          (continuous_const.prodMk continuous_id)
      exact h
  have hc0 : ∀ x, 0 ≤ c x := by
    intro x; rcases x with i | q <;> rw [hc_def] <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      positivity
  refine (lint_sum_le _ c g hc0 hcont _ hpt).trans ?_
  -- the velocity integrals
  have hg2 : ∀ x, ∫⁻ V, ENNReal.ofReal (g x V ^ 2) ≤ ENNReal.ofReal K2 := by
    intro x; rcases x with i | q
    · rw [hg_def, Sum.elim_inl]
      have h0 : (0 : MI).abs = 0 := by simp [MI.abs]
      exact hK2 B' hB' s hs X i (0, β) (PhaseCalc.mem_miPairs.2 (by
        show (0 : MI).abs + β.abs ≤ n; rw [h0]; omega))
    · rw [hg_def, Sum.elim_inr]
      obtain ⟨-, h2, h3⟩ := PhaseCalc.partsNR_spec (PhaseCalc.lX α) _ (List.getElem_mem q.2.2)
      refine hK2 B' hB' s hs X q.1 (_, β) (PhaseCalc.mem_miPairs.2 ?_)
      have e : α.abs = (L[q.2.1]).1.length + (PhaseCalc.cnt (L[q.2.1]).2).abs := by
        rw [← PhaseCalc.miabs_cnt, ← PhaseCalc.miabs_add, h2, PhaseCalc.cnt_lX]
      show (PhaseCalc.cnt (L[q.2.1]).2).abs + β.abs ≤ n
      omega
  calc ∑ x, ENNReal.ofReal (c x) * ∫⁻ V, ENNReal.ofReal (g x V ^ 2)
      ≤ ∑ x, ENNReal.ofReal (c x) * ENNReal.ofReal K2 := by gcongr with x; exact hg2 x
    _ = ENNReal.ofReal (K2 * ∑ x, c x) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg hK20 (hc0 x)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← ENNReal.ofReal_mul (hc0 x), mul_comm]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        have hE : ∀ i, 0 ≤ En Wt m (wc W i) X := fun i => En_nonneg Wt m _ X
        have ha : ∀ i, a i ^ 2 ≤ En Wt m (wc W i) X := by
          intro i
          have h := le_En Wt (wc W i) X (t := PhaseCalc.lX α) (m := m)
            (by rw [PhaseCalc.length_lX]; omega)
          rw [PhaseCalc.length_lX] at h
          rw [ha_def]; exact h
        have hA : ∀ i j, A (i, j) ^ 2 ≤ En Wt m (wc W i) X := by
          intro i j
          obtain ⟨-, -, h3⟩ := PhaseCalc.partsNR_spec (PhaseCalc.lX α) _ (List.getElem_mem j.2)
          rw [PhaseCalc.length_lX] at h3
          rw [hA_def]
          show (Wt.φ X ^ (L[j.1]).1.length * PhaseCalc.dXL (L[j.1]).1 (wc W i) X) ^ 2 ≤ _
          exact le_En Wt (wc W i) X (by omega)
        have hsum : ∀ i, ∑ j : Fin N, A (i, j) ^ 2 ≤ N * En Wt m (wc W i) X := by
          intro i
          calc ∑ j : Fin N, A (i, j) ^ 2 ≤ ∑ _j : Fin N, En Wt m (wc W i) X :=
                Finset.sum_le_sum fun j _ => hA i j
            _ = N * En Wt m (wc W i) X := by simp
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        calc K2 * (∑ i, c (Sum.inl i) + ∑ i, ∑ j : Fin N, c (Sum.inr (i, j)))
            = K2 * (∑ i, 10 * a i ^ 2 + ∑ i, 10 * N * ∑ j : Fin N, A (i, j) ^ 2) := by
              rw [hc_def]; simp only [Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
          _ ≤ K2 * (∑ i, 10 * En Wt m (wc W i) X + ∑ i, 10 * N * (N * En Wt m (wc W i) X)) := by
              gcongr with i _ i _
              · exact ha i
              · exact hsum i
          _ ≤ K2 * (∑ i, 10 * (1 + 4 ^ n) * En Wt m (wc W i) X) := by
              rw [← Finset.sum_add_distrib]
              gcongr with i
              have hNN : (N : ℝ) * N ≤ 4 ^ n := by
                calc (N : ℝ) * N ≤ 2 ^ n * 2 ^ n := mul_le_mul hNn hNn hN0 (by positivity)
                  _ = 4 ^ n := by rw [← mul_pow]; norm_num
              nlinarith [hE i]
          _ = _ := by rw [← Finset.mul_sum]; ring

/-- **Upper bound, pointwise in `X`**: `‖D_{α,β} F_M(W)(X, ·)‖²_{L²_V} ≲ Σᵢ E_n(wᵢ)(X)`. -/
theorem FM_Dab_L2_le (B : Background) (Wt : SpatialWeight) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X,
      ∀ p ∈ miPairs n, ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.FM s W) X V ^ 2) ≤
        ENNReal.ofReal (K * ∑ i, En Wt n (wc W i) X) := by
  obtain ⟨K, hK0, hK⟩ := FM_Dab_L2_le' B Wt n n
  exact ⟨K, hK0, fun B' hB' s hs W hW X p hp =>
    hK B' hB' s hs W hW X p hp (by have := PhaseCalc.mem_miPairs.1 hp; omega)⟩

end FMAux

namespace FMAux

/-- **Lower bound, one step** (pointwise in `X`): the top `X`-derivative of the coefficients is
controlled by `‖D_{α,0} F_M(W)‖_{L²_V}` and lower-order derivatives of the coefficients. -/
theorem TL_core (B : Background) (Wt : SpatialWeight) (n : ℕ) : ∃ K2 : ℝ, 0 ≤ K2 ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X (α : MI),
      α.abs ≤ n →
      ENNReal.ofReal (∑ i, (Wt.φ X ^ α.abs * PhaseCalc.dXL (PhaseCalc.lX α) (wc W i) X) ^ 2) ≤
        2 * (∫⁻ V, ENNReal.ofReal (B'.Dab Wt s α 0 (B'.FM s W) X V ^ 2)) +
        ENNReal.ofReal (10 * (PhaseCalc.partsNR (PhaseCalc.lX α)).length * K2) *
          ∑ j : Fin (PhaseCalc.partsNR (PhaseCalc.lX α)).length, ENNReal.ofReal (∑ i,
            (Wt.φ X ^ ((PhaseCalc.partsNR (PhaseCalc.lX α))[j.1]).1.length *
              PhaseCalc.dXL ((PhaseCalc.partsNR (PhaseCalc.lX α))[j.1]).1 (wc W i) X) ^ 2) := by
  obtain ⟨K2, hK20, hK2⟩ := basis_Dab_L2 B Wt n
  refine ⟨K2, hK20, fun B' hB' s hs W hW X α hα => ?_⟩
  set L := PhaseCalc.partsNR (PhaseCalc.lX α) with hL
  set N := L.length with hN
  have hwc := contDiff_wc hW
  obtain ⟨a, ha_def⟩ : ∃ a : Fin 5 → ℝ, a = fun i =>
      Wt.φ X ^ α.abs * PhaseCalc.dXL (PhaseCalc.lX α) (wc W i) X := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A : Fin 5 × Fin N → ℝ, A = fun q => Wt.φ X ^ (L[q.2.1]).1.length *
      PhaseCalc.dXL (L[q.2.1]).1 (wc W q.1) X := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : Fin 5 × Fin N → Vel 3 → ℝ, b = fun q V =>
      B'.Dab Wt s (PhaseCalc.cnt (L[q.2.1]).2) 0 (B'.basis q.1 s) X V := ⟨_, rfl⟩
  have hD00 : ∀ i V, B'.Dab Wt s 0 0 (B'.basis i s) X V = B'.basis i s X V := by
    intro i V
    show Wt.φ X ^ (0 : MI).abs * B'.Cs s X ^ (0 : MI).abs * pdXV 0 0 (B'.basis i s) X V = _
    have h0 : (0 : MI).abs = 0 := by simp [MI.abs]
    rw [h0, pow_zero, pow_zero, one_mul, one_mul]; rfl
  have hexp : ∀ V, B'.Dab Wt s α 0 (B'.FM s W) X V =
      ∑ i, a i * B'.basis i s X V + ∑ q : Fin 5 × Fin N, A q * b q V := by
    intro V
    rw [FM_eq_mulX, Dab_finsum B' Wt s _ (fun i => (sm_basis B' i s).mulX (hwc i)),
      Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Dab_mulX_eq B' Wt s (hwc i) (sm_basis B' i s) α 0 X V, hD00, ha_def, hA_def, hb_def]
  -- the pointwise bound
  obtain ⟨g, hg_def⟩ : ∃ g : Option (Fin 5 × Fin N) → Vel 3 → ℝ, g = fun x => Option.elim x
      (fun V => B'.Dab Wt s α 0 (B'.FM s W) X V) b := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : Option (Fin 5 × Fin N) → ℝ, c = fun x => Option.elim x 2
      (fun q => 10 * N * A q ^ 2) := ⟨_, rfl⟩
  have hc0 : ∀ x, 0 ≤ c x := by
    intro x; rcases x with _ | q <;> rw [hc_def] <;> simp only [Option.elim] <;> positivity
  have hcont : ∀ x, Continuous (g x) := by
    intro x
    rcases x with _ | q
    · rw [hg_def]
      have h : Continuous ((fun p : Vel 3 × Vel 3 => B'.Dab Wt s α 0 (B'.FM s W) p.1 p.2) ∘
          fun V : Vel 3 => (X, V)) :=
        (SpAux.continuous_Dab B' Wt s α 0 (sm_FM B' s hW)).comp
          (continuous_const.prodMk continuous_id)
      exact h
    · rw [hg_def, hb_def]
      have h : Continuous ((fun p : Vel 3 × Vel 3 => B'.Dab Wt s (PhaseCalc.cnt (L[q.2.1]).2) 0
          (B'.basis q.1 s) p.1 p.2) ∘ fun V : Vel 3 => (X, V)) :=
        (SpAux.continuous_Dab B' Wt s _ 0 (sm_basis B' q.1 s)).comp
          (continuous_const.prodMk continuous_id)
      exact h
  have hpt : ∀ V, (∑ i, a i * B'.basis i s X V) ^ 2 ≤ ∑ x, c x * g x V ^ 2 := by
    intro V
    have e : ∑ i, a i * B'.basis i s X V = B'.Dab Wt s α 0 (B'.FM s W) X V -
        ∑ q : Fin 5 × Fin N, A q * b q V := by rw [hexp]; ring
    have hR : ∑ x, c x * g x V ^ 2 = 2 * B'.Dab Wt s α 0 (B'.FM s W) X V ^ 2 +
        ∑ q : Fin 5 × Fin N, 10 * N * A q ^ 2 * b q V ^ 2 := by
      rw [Fintype.sum_option, hc_def, hg_def]; rfl
    rw [e, hR]
    have h2 := sq_sum_le (Finset.univ : Finset (Fin 5 × Fin N)) fun q => A q * b q V
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_pow] at h2
    have h3 : ∑ q : Fin 5 × Fin N, 10 * (N : ℝ) * A q ^ 2 * b q V ^ 2 =
        2 * (((5 * N : ℕ) : ℝ) * ∑ q : Fin 5 × Fin N, A q ^ 2 * b q V ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by push_cast; ring
    rw [h3]
    nlinarith [sq_nonneg (B'.Dab Wt s α 0 (B'.FM s W) X V + ∑ q : Fin 5 × Fin N, A q * b q V)]
  have hlint := lint_sum_le Finset.univ c g hc0 hcont _ hpt
  rw [lintegral_sum_basis_sq B' a s X, Fintype.sum_option] at hlint
  rw [show (∑ i, (Wt.φ X ^ α.abs * PhaseCalc.dXL (PhaseCalc.lX α) (wc W i) X) ^ 2) =
    ∑ i, a i ^ 2 by rw [ha_def]]
  refine hlint.trans ?_
  have hb2 : ∀ q, ∫⁻ V, ENNReal.ofReal (b q V ^ 2) ≤ ENNReal.ofReal K2 := by
    intro q
    obtain ⟨-, h2, h3⟩ := PhaseCalc.partsNR_spec (PhaseCalc.lX α) _ (List.getElem_mem q.2.2)
    have e : α.abs = (L[q.2.1]).1.length + (PhaseCalc.cnt (L[q.2.1]).2).abs := by
      rw [← PhaseCalc.miabs_cnt, ← PhaseCalc.miabs_add, h2, PhaseCalc.cnt_lX]
    have h0 : (0 : MI).abs = 0 := by simp [MI.abs]
    rw [hb_def]
    exact hK2 B' hB' s hs X q.1 (_, 0) (PhaseCalc.mem_miPairs.2 (by
      show (PhaseCalc.cnt (L[q.2.1]).2).abs + (0 : MI).abs ≤ n; rw [h0]; omega))
  apply add_le_add
  · apply le_of_eq
    rw [hc_def, hg_def]; simp only [Option.elim]
    rw [ENNReal.ofReal_ofNat]
  · calc ∑ q, ENNReal.ofReal (c (some q)) * ∫⁻ V, ENNReal.ofReal (g (some q) V ^ 2)
        ≤ ∑ q : Fin 5 × Fin N, ENNReal.ofReal (10 * N * A q ^ 2) * ENNReal.ofReal K2 := by
          gcongr with q
          · rw [hc_def]; rfl
          · rw [hg_def]; exact hb2 q
      _ = _ := by
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hA_def]
          congr 1; ring

end FMAux

namespace FMAux

/-- If `m ≤ m'`, then `∑ p` belongs to `miPairs m, ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 F X V
^ 2) ≤ ∑ p ∈ miPairs m', ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 F X V ^ 2)`. -/
theorem Ssum_mono (B' : Background) (Wt : SpatialWeight) (s : ℝ) (F : PhaseFn) (X : Vel 3)
    {m m' : ℕ} (h : m ≤ m') :
    ∑ p ∈ miPairs m, ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 F X V ^ 2) ≤
      ∑ p ∈ miPairs m', ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 F X V ^ 2) :=
  Finset.sum_le_sum_of_subset fun _ hp =>
    PhaseCalc.mem_miPairs.2 ((PhaseCalc.mem_miPairs.1 hp).trans h)

/-- **Lower bound, pointwise in `X`** (triangular induction on the order): every weighted
`X`-derivative of the coefficients of order `≤ m` is controlled by `Σ_{|α|+|β| ≤ m}
‖D_{α,β} F_M(W)‖²_{L²_V}`. -/
theorem TL (B : Background) (Wt : SpatialWeight) (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X
      (t : List (Fin 3)), t.length ≤ m →
      ENNReal.ofReal (∑ i, (Wt.φ X ^ t.length * PhaseCalc.dXL t (wc W i) X) ^ 2) ≤
        ENNReal.ofReal K * ∑ p ∈ miPairs m,
          ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.FM s W) X V ^ 2) := by
  -- reduction to canonical lists
  have hcan : ∀ (B' : Background) (W : MacroField), ContDiff ℝ ∞ W → ∀ X (t : List (Fin 3)),
      ∑ i, (Wt.φ X ^ t.length * PhaseCalc.dXL t (wc W i) X) ^ 2 =
        ∑ i, (Wt.φ X ^ (PhaseCalc.cnt t).abs *
          PhaseCalc.dXL (PhaseCalc.lX (PhaseCalc.cnt t)) (wc W i) X) ^ 2 := by
    intro B' W hW X t
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PhaseCalc.miabs_cnt, PhaseCalc.dXL_perm (contDiff_wc hW i) (PhaseCalc.perm_lX_cnt t)]
  induction m with
  | zero =>
    obtain ⟨K2, hK20, hK2⟩ := TL_core B Wt 0
    refine ⟨2, by norm_num, fun B' hB' s hs W hW X t ht => ?_⟩
    obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h := hK2 B' hB' s hs W hW X (PhaseCalc.cnt []) (by rw [PhaseCalc.miabs_cnt]; simp)
    rw [← hcan B' W hW X []] at h
    have hN : (PhaseCalc.partsNR (PhaseCalc.lX (PhaseCalc.cnt []))).length = 0 := by
      have := PhaseCalc.length_partsNR (PhaseCalc.lX (PhaseCalc.cnt []))
      rw [PhaseCalc.length_lX, PhaseCalc.miabs_cnt] at this; simpa using this
    have hI : ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s (PhaseCalc.cnt []) 0 (B'.FM s W) X V ^ 2) ≤
        ∑ p ∈ miPairs 0, ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.FM s W) X V ^ 2) :=
      Finset.single_le_sum (f := fun p : MI × MI =>
        ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.FM s W) X V ^ 2))
        (a := (PhaseCalc.cnt [], 0)) (fun _ _ => bot_le) (PhaseCalc.mem_miPairs.2 (by
          show (PhaseCalc.cnt []).abs + (0 : MI).abs ≤ 0
          have h0 : (0 : MI).abs = 0 := by simp [MI.abs]
          rw [PhaseCalc.miabs_cnt, h0]; rfl))
    refine h.trans ?_
    rw [Finset.sum_eq_zero (fun j _ => absurd j.2 (by omega)), mul_zero, add_zero,
      ENNReal.ofReal_ofNat]
    gcongr
  | succ m ih =>
    obtain ⟨Km, hKm0, hKm⟩ := ih
    obtain ⟨K2, hK20, hK2⟩ := TL_core B Wt (m + 1)
    refine ⟨2 + 10 * 4 ^ (m + 1) * K2 * Km, by positivity,
      fun B' hB' s hs W hW X t ht => ?_⟩
    set F := B'.FM s W
    set S := ∑ p ∈ miPairs (m + 1), ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 F X V ^ 2) with hS
    set α := PhaseCalc.cnt t with hα
    have hαt : α.abs = t.length := PhaseCalc.miabs_cnt t
    have h := hK2 B' hB' s hs W hW X α (by omega)
    rw [← hcan B' W hW X t] at h
    set L := PhaseCalc.partsNR (PhaseCalc.lX α) with hL
    set N := L.length with hN
    have hN2 : N + 1 = 2 ^ α.abs := by
      rw [hN, hL, PhaseCalc.length_partsNR, PhaseCalc.length_lX]
    have hNr : (N : ℝ) ≤ 2 ^ (m + 1) := by
      have : 2 ^ α.abs ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (show N ≤ 2 ^ (m + 1) by omega)
    have hI : ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s α 0 F X V ^ 2) ≤ S :=
      Finset.single_le_sum (f := fun p : MI × MI =>
        ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 F X V ^ 2))
        (a := (α, 0)) (fun _ _ => bot_le) (PhaseCalc.mem_miPairs.2 (by
          show α.abs + (0 : MI).abs ≤ m + 1
          have h0 : (0 : MI).abs = 0 := by simp [MI.abs]
          omega))
    have hj : ∀ j : Fin N, ENNReal.ofReal (∑ i, (Wt.φ X ^ (L[j.1]).1.length *
        PhaseCalc.dXL (L[j.1]).1 (wc W i) X) ^ 2) ≤ ENNReal.ofReal Km * S := by
      intro j
      obtain ⟨-, -, h3⟩ := PhaseCalc.partsNR_spec (PhaseCalc.lX α) _ (List.getElem_mem j.2)
      rw [PhaseCalc.length_lX] at h3
      refine (hKm B' hB' s hs W hW X _ (by omega)).trans ?_
      gcongr
      exact Ssum_mono B' Wt s F X (Nat.le_succ m)
    refine h.trans ?_
    calc 2 * (∫⁻ V, ENNReal.ofReal (B'.Dab Wt s α 0 F X V ^ 2)) +
          ENNReal.ofReal (10 * N * K2) * ∑ j : Fin N, ENNReal.ofReal (∑ i,
            (Wt.φ X ^ (L[j.1]).1.length * PhaseCalc.dXL (L[j.1]).1 (wc W i) X) ^ 2)
        ≤ 2 * S + ENNReal.ofReal (10 * N * K2) * ∑ _j : Fin N, ENNReal.ofReal Km * S := by
          gcongr with j
          exact hj j
      _ = ENNReal.ofReal (2 + 10 * N * K2 * N * Km) * S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_natCast N,
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 10 * N * K2 * N),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 10 * N * K2)]
          ring
      _ ≤ _ := by
          gcongr ?_ * _
          refine ENNReal.ofReal_le_ofReal ?_
          have hNN : (N : ℝ) * N ≤ 4 ^ (m + 1) := by
            calc (N : ℝ) * N ≤ 2 ^ (m + 1) * 2 ^ (m + 1) :=
                  mul_le_mul hNr hNr (Nat.cast_nonneg _) (by positivity)
              _ = 4 ^ (m + 1) := by rw [← mul_pow]; norm_num
          have := mul_le_mul_of_nonneg_left hNN (by positivity : (0 : ℝ) ≤ 10 * K2 * Km)
          nlinarith [this]

end FMAux

namespace FMAux

/-- If `W` is smooth, then `topPair (2 * k) W W X` equals `3 / 5 * ∑ i, lapIter k (wc W i) X ^ 2`.
-/
theorem topPair_eq {W : MacroField} (hW : ContDiff ℝ ∞ W) (k : ℕ) (X : Vel 3) :
    topPair (2 * k) W W X = 3 / 5 * ∑ i, lapIter k (wc W i) X ^ 2 := by
  have h1 : lapIter k (fun Y => (W Y).1) = fun Y => (lapIter k W Y).1 :=
    lapIter_clm (ContinuousLinearMap.fst ℝ (Vel 3) (ℝ × ℝ)) hW k
  have h2 : lapIter k (fun Y => (W Y).2.1) = fun Y => (lapIter k W Y).2.1 :=
    lapIter_clm ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))) hW k
  have h3 : lapIter k (fun Y => (W Y).2.2) = fun Y => (lapIter k W Y).2.2 :=
    lapIter_clm ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Vel 3) (ℝ × ℝ))) hW k
  have hw : ∀ i, lapIter k (wc W i) X = fmCoef (lapIter k W X) i := fun i =>
    congrFun (lapIter_clm (fmL i) hW k) X
  simp only [topPair, if_pos (even_two_mul k), Nat.mul_div_cancel_left k two_pos, macroPair,
    h1, h2, h3, real_inner_self_eq_norm_sq, hw, sum_fmCoef_sq]
  ring

/-- `macroPair id id W W X` equals `3 / 5 * ∑ i, wc W i X ^ 2`. -/
theorem macroPair_eq (W : MacroField) (X : Vel 3) :
    macroPair id id W W X = 3 / 5 * ∑ i, wc W i X ^ 2 := by
  have : ∀ i, wc W i X = fmCoef (W X) i := fun i => rfl
  simp only [macroPair, id, real_inner_self_eq_norm_sq, this, sum_fmCoef_sq]
  ring

/-- If `W` is smooth, then the iterated Laplacian of `wc W i` at order `k` is smooth. -/
theorem contDiff_lapIter_wc {W : MacroField} (hW : ContDiff ℝ ∞ W) (k : ℕ) (i : Fin 5) :
    ContDiff ℝ ∞ (lapIter k (wc W i)) := LapAux.contDiff_lapIter (contDiff_wc hW i) k

/-- `|cᵢ(w)| ≤ L ‖w‖`. -/
theorem abs_fmCoef_le (i : Fin 5) (w : Vel 3 × ℝ × ℝ) :
    |fmCoef w i| ≤ (∑ j, ‖fmL j‖) * ‖w‖ := by
  rw [← fmL_apply, ← Real.norm_eq_abs]
  refine ((fmL i).le_opNorm w).trans ?_
  gcongr
  exact Finset.single_le_sum (f := fun j => ‖fmL j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)

/-- The integrand of `X^{2k}_η`, its nonnegativity, continuity and integrability. -/
theorem integrand_facts (Wt : SpatialWeight) (k : ℕ) (η ϖ : ℝ) (hϖ : 0 ≤ ϖ) {W : MacroField}
    (hW : IsMacroRegular η W) :
    (∀ X, 0 ≤ bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * topPair (2 * k) W W X +
      ϖ * macroPair id id W W X)) ∧
    Integrable (fun X => bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * topPair (2 * k) W W X +
      ϖ * macroPair id id W W X)) := by
  obtain ⟨cφ, Cφ, C1, hcφ, hC1, hφ⟩ := SpAux.phi_bounds Wt
  set Cp := max Cφ 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  set Lm := ∑ j, ‖fmL j‖ with hLm
  have hLm0 : 0 ≤ Lm := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcW := hW.1
  have hT : ∀ X, topPair (2 * k) W W X = 3 / 5 * ∑ i, lapIter k (wc W i) X ^ 2 :=
    topPair_eq hcW k
  have hM : ∀ X, macroPair id id W W X = 3 / 5 * ∑ i, wc W i X ^ 2 := macroPair_eq W
  have hnn : ∀ X : Vel 3, 0 ≤ bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * topPair (2 * k) W W X +
      ϖ * macroPair id id W W X) := by
    intro X
    rw [hT, hM]
    have hφ0 : 0 ≤ Wt.φ X := le_trans (mul_nonneg hcφ.le (bracket_pos X).le) (hφ X).1
    have := Real.rpow_nonneg (bracket_pos X).le η
    positivity
  refine ⟨hnn, ?_⟩
  have hcont : Continuous (fun X => bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) *
      topPair (2 * k) W W X + ϖ * macroPair id id W W X)) := by
    simp_rw [hT, hM]
    exact (contDiff_bracket_rpow η).continuous.mul (((Wt.contDiff.continuous.pow _).mul
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        ((contDiff_lapIter_wc hcW k i).continuous.pow 2)))).add (continuous_const.mul
      (continuous_const.mul (continuous_finsetSum (f := fun i X => wc W i X ^ 2) Finset.univ fun i _ =>
        ((contDiff_wc hcW i).continuous.pow 2)))))
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
  set c1 := Cp ^ (4 * k) * (3 * Lm ^ 2 * 9 ^ k) with hc1
  set c2 := ϖ * (3 * Lm ^ 2) with hc2
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  have hc20 : 0 ≤ c2 := by rw [hc2]; positivity
  have hpt : ∀ X : Vel 3, bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * topPair (2 * k) W W X +
      ϖ * macroPair id id W W X) ≤
      c1 * (bracket X ^ (η + 2 * ((2 * k : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ (2 * k) W X‖ ^ 2) +
      c2 * (bracket X ^ (η + 2 * ((0 : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ 0 W X‖ ^ 2) := by
    intro X
    have hJ := bracket_pos X
    have hJη := Real.rpow_nonneg hJ.le η
    have hφ0 : 0 ≤ Wt.φ X := le_trans (mul_nonneg hcφ.le hJ.le) (hφ X).1
    have hφX : Wt.φ X ^ (2 * (2 * k)) ≤ Cp ^ (4 * k) * bracket X ^ (4 * k) := by
      rw [← mul_pow, show 2 * (2 * k) = 4 * k by ring]
      exact pow_le_pow_left₀ hφ0 ((hφ X).2.1.trans (by gcongr; exact le_max_left _ _)) _
    have hTb : topPair (2 * k) W W X ≤ 3 * Lm ^ 2 * 9 ^ k * ‖iteratedFDeriv ℝ (2 * k) W X‖ ^ 2 := by
      rw [hT]
      have hv := LapAux.norm_lapIter_le hcW k X
      have hi : ∀ i, lapIter k (wc W i) X ^ 2 ≤
          Lm ^ 2 * (3 ^ k * ‖iteratedFDeriv ℝ (2 * k) W X‖) ^ 2 := by
        intro i
        have e : lapIter k (wc W i) X = fmCoef (lapIter k W X) i :=
          congrFun (lapIter_clm (fmL i) hcW k) X
        rw [e, ← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_fmCoef_le i _).trans
          (mul_le_mul_of_nonneg_left hv hLm0)) 2
      calc 3 / 5 * ∑ i, lapIter k (wc W i) X ^ 2 ≤ 3 / 5 * ∑ _i : Fin 5,
            Lm ^ 2 * (3 ^ k * ‖iteratedFDeriv ℝ (2 * k) W X‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) (by norm_num)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [mul_pow, ← pow_mul, show ((3 : ℝ) ^ (k * 2)) = 9 ^ k by
              rw [mul_comm, pow_mul]; norm_num]
            push_cast; ring
    have hMb : macroPair id id W W X ≤ 3 * Lm ^ 2 * ‖iteratedFDeriv ℝ 0 W X‖ ^ 2 := by
      rw [hM, norm_iteratedFDeriv_zero]
      have hi : ∀ i, wc W i X ^ 2 ≤ (Lm * ‖W X‖) ^ 2 := fun i => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_fmCoef_le i _) 2
      calc 3 / 5 * ∑ i, wc W i X ^ 2 ≤ 3 / 5 * ∑ _i : Fin 5, (Lm * ‖W X‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) (by norm_num)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have e1 : bracket X ^ (η + 2 * ((2 * k : ℕ) : ℝ)) = bracket X ^ η * bracket X ^ (4 * k) := by
      rw [Real.rpow_add hJ, ← Real.rpow_natCast]; congr 2; push_cast; ring
    have e2 : bracket X ^ (η + 2 * ((0 : ℕ) : ℝ)) = bracket X ^ η := by simp
    rw [e1, e2]
    have hT0 : 0 ≤ topPair (2 * k) W W X := by rw [hT]; positivity
    calc bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * topPair (2 * k) W W X +
          ϖ * macroPair id id W W X)
        ≤ bracket X ^ η * ((Cp ^ (4 * k) * bracket X ^ (4 * k)) *
          (3 * Lm ^ 2 * 9 ^ k * ‖iteratedFDeriv ℝ (2 * k) W X‖ ^ 2) +
          ϖ * (3 * Lm ^ 2 * ‖iteratedFDeriv ℝ 0 W X‖ ^ 2)) := by gcongr
      _ = _ := by rw [hc1, hc2]; ring
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (2 * k)) * topPair (2 * k) W W X +
        ϖ * macroPair id id W W X))
      ≤ ∫⁻ X, (ENNReal.ofReal c1 * ENNReal.ofReal (bracket X ^ (η + 2 * ((2 * k : ℕ) : ℝ)) *
          ‖iteratedFDeriv ℝ (2 * k) W X‖ ^ 2) + ENNReal.ofReal c2 *
          ENNReal.ofReal (bracket X ^ (η + 2 * ((0 : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ 0 W X‖ ^ 2)) := by
        refine lintegral_mono fun X => ?_
        have hJ := bracket_pos X
        rw [← ENNReal.ofReal_mul hc10, ← ENNReal.ofReal_mul hc20,
          ← ENNReal.ofReal_add (mul_nonneg hc10 (by positivity))
            (mul_nonneg hc20 (by positivity))]
        exact ENNReal.ofReal_le_ofReal (hpt X)
    _ < ⊤ := by
        rw [lintegral_add_left]
        · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hW.2 (2 * k)),
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hW.2 0)⟩
        · have hm : Measurable (fun X : Vel 3 => ENNReal.ofReal
              (bracket X ^ (η + 2 * ((2 * k : ℕ) : ℝ)) * ‖iteratedFDeriv ℝ (2 * k) W X‖ ^ 2)) :=
            ENNReal.measurable_ofReal.comp (((contDiff_bracket_rpow _).continuous.mul
              ((hcW.continuous_iteratedFDeriv (BDn.natCast_le_top _)).norm.pow 2)).measurable)
          exact hm.const_mul _

end FMAux

end Background

end KineticTheory.Implosion
