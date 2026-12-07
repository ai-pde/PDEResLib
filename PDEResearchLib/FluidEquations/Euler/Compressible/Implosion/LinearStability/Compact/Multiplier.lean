import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Compact.Rellich

/-!
# Proposition 4.6: multiplication by radial cutoffs and the commutator estimates

Part of `LinearStability/Compact.lean`. Multiplication by a radial cutoff is bounded on
`X^{2k}_{ℂ,η}` (`exists_mulX`),
the commutator `Δᵏ(θW) − θΔᵏW` (`exists_commutator_lapIter`, `exists_remLap_integral_le`) and
the Gårding-type estimate `exists_re_topInner_mul_ge`.
-/

open Real Set MeasureTheory
open PDEResLib (bracket bracket_pos continuous_bracket_rpow exists_le_bracket_rpow one_le_bracket)
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

variable (P : ImplodingProfile)

section Multiplier

open HyperbolicEquations (pd)

/-- The tuple `(e_{i 0}, …, e_{i (j-1)})` of coordinate vectors of `ℝ³`. -/
local notation "𝐞[" i "]" => fun l => EuclideanSpace.single ((i : Fin _ → Fin 3) l) (1 : ℝ)

/-- If `∀ i, Differentiable ℝ (F i)`, then the partial derivative of `(fun X => ∑ i ∈ s, F i X)`
in direction `a` is given pointwise by `fun X => ∑ i ∈ s, pd a (F i) X`. -/
theorem pd_fun_sum {ι : Type*} (s : Finset ι) {F : ι → R3 → St5}
    (hF : ∀ i, Differentiable ℝ (F i)) (a : Fin 3) :
    pd a (fun X => ∑ i ∈ s, F i X) = fun X => ∑ i ∈ s, pd a (F i) X := by
  funext X
  simp only [pd]
  rw [fderiv_fun_sum fun i _ => (hF i X)]
  simp

/-- `Δᵏ` is a fixed finite sum of partial derivatives `∂ᵢ V X = D²ᵏ V X (e_{i 0}, …)` of
order `2k`. -/
theorem exists_lapIter_eq_sum (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → Fin (2 * k) → Fin 3), ∀ V : R3 → St5,
      ContDiff ℝ (2 * k : ℕ) V → ∀ X, lapIter k V X = ∑ i, iteratedFDeriv ℝ (2 * k) V X 𝐞[d i] := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => Fin.elim0, fun V _ X => ?_⟩
    simp [lapIter]
  | succ k ih =>
    obtain ⟨ι, hι, d, hd⟩ := ih
    refine ⟨Fin 3 × ι, inferInstance, fun p => Fin.cons p.1 (Fin.cons p.1 (d p.2)),
      fun V hV X => ?_⟩
    have hV2 : ContDiff ℝ (2 * k + 1 + 1 : ℕ) V := hV
    have hs : ∀ i, ContDiff ℝ 2 (fun X => iteratedFDeriv ℝ (2 * k) V X 𝐞[d i]) := fun i =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (2 * k) => R3) St5 𝐞[d i]).contDiff.comp
        (hV2.iteratedFDeriv_right (by norm_cast; omega))
    have e : lapIter k V = fun X => ∑ i, iteratedFDeriv ℝ (2 * k) V X 𝐞[d i] :=
      funext (hd V (hV2.of_le (by norm_cast; omega)))
    rw [lapIter_succ', e, lap_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pd_fun_sum _ (fun i => (hs i).differentiable (by simp)),
      pd_fun_sum _ (fun i => (HyperbolicEquations.SymmetricSystem.contDiff_pd_of_contDiff_succ
        (r := 1) (hs i) a).differentiable (by simp))]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = iteratedFDeriv ℝ (2 * k + 1 + 1) V X 𝐞[Fin.cons a (Fin.cons a (d i))]
    rw [HyperbolicEquations.iteratedFDeriv_cons_apply
      ((hV2.differentiable_iteratedFDeriv (by norm_cast; omega)) X),
      iteratedFDeriv_cons_eq a (d i) (hV2.of_le (by norm_cast; omega))]

/-- A compactly supported $C^k$ function has a common uniform bound on the norms of its Fréchet
derivatives through order $k$. -/
theorem exists_bound_iteratedFDeriv {θ : R3 → ℝ} {k : ℕ} (hθ : ContDiff ℝ k θ)
    (hθc : HasCompactSupport θ) :
    ∃ C, 0 ≤ C ∧ ∀ j, j ≤ k → ∀ X, ‖iteratedFDeriv ℝ j θ X‖ ≤ C := by
  obtain ⟨M, hM⟩ := PDEResLib.exists_bound_iteratedFDeriv (ψ := θ) (k := k) (S := univ)
    fun i hi => by
      obtain ⟨C, hC⟩ := (hθ.continuous_iteratedFDeriv (by exact_mod_cast hi))
        |>.bounded_above_of_compact_support (hθc.iteratedFDeriv i)
      exact ⟨C, fun x _ => hC x⟩
  exact ⟨|M|, abs_nonneg M, fun j hj X => (hM j hj X (mem_univ X)).trans (le_abs_self M)⟩

/-- **Leibniz commutator for `Δᵏ`**: `|Δᵏ(θV) − θΔᵏV|² ≲ Σ_{r < 2k} |∇ʳV|²`. -/
theorem exists_commutator_lapIter (k : ℕ) {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) :
    ∃ K, 0 ≤ K ∧ ∀ V : R3 → St5, ContDiff ℝ ∞ V → ∀ X,
      ‖lapIter k (fun Y => θ Y • V Y) X - θ X • lapIter k V X‖ ^ 2 ≤
        K * ∑ r ∈ Finset.range (2 * k), gradSq r V X := by
  obtain ⟨ι, hι, d, hd⟩ := exists_lapIter_eq_sum k
  obtain ⟨Cθ, hCθ0, hCθ⟩ :=
    exists_bound_iteratedFDeriv (k := 2 * k) (contDiff_infty.1 hθ (2 * k)) hθc
  set L : ℝ →L[ℝ] (St5 →L[ℂ] St5) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℂ St5)
  set a : R3 → (St5 →L[ℂ] St5) := fun Y => θ Y • ContinuousLinearMap.id ℂ St5
  have haL : a = L ∘ θ := rfl
  have ha : HyperbolicEquations.CoeffBound a (2 * k) (‖L‖ * Cθ) := by
    refine ⟨haL ▸ L.contDiff.comp (contDiff_infty.1 hθ (2 * k)), fun j _ hj X => ?_⟩
    rw [haL, L.iteratedFDeriv_comp_left hθ.contDiffAt (by exact_mod_cast le_top)]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (hCθ j hj X) (norm_nonneg _))
  set B := 2 ^ (2 * k) * (‖L‖ * Cθ)
  have hB : 0 ≤ B := by positivity
  set N : ℝ := (Fintype.card ι : ℝ)
  refine ⟨(N * B) ^ 2 * (2 * k) * 3 ^ (2 * k), by positivity, fun V hV X => ?_⟩
  have hθV : ContDiff ℝ ∞ (fun Y => θ Y • V Y) := hθ.smul hV
  have haV : (fun Y => θ Y • V Y) = fun Y => a Y (V Y) := by
    funext Y; simp [a]
  rw [hd _ (contDiff_infty.1 hθV (2 * k)), hd _ (contDiff_infty.1 hV (2 * k)),
    Finset.smul_sum, ← Finset.sum_sub_distrib, haV]
  set S := ∑ r ∈ Finset.range (2 * k), ‖iteratedFDeriv ℝ r V X‖
  have h1 : ‖∑ i, (iteratedFDeriv ℝ (2 * k) (fun Y => a Y (V Y)) X 𝐞[d i] -
      θ X • iteratedFDeriv ℝ (2 * k) V X 𝐞[d i])‖ ≤ N * (B * S) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i, ‖iteratedFDeriv ℝ (2 * k) (fun Y => a Y (V Y)) X 𝐞[d i] -
        θ X • iteratedFDeriv ℝ (2 * k) V X 𝐞[d i]‖ ≤ B * S := fun i => by
      have := HyperbolicEquations.SymmetricSystem.norm_commut_le ha
        (contDiff_infty.1 hV (2 * k)) le_rfl (d i) X
      simpa [a, HyperbolicEquations.SymmetricSystem.commut] using this
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    simp [N]
  have hS : S ^ 2 ≤ (2 * k) * ∑ r ∈ Finset.range (2 * k), ‖iteratedFDeriv ℝ r V X‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range (2 * k))
      (f := fun r => ‖iteratedFDeriv ℝ r V X‖)
    simpa using this
  have hD : ∑ r ∈ Finset.range (2 * k), ‖iteratedFDeriv ℝ r V X‖ ^ 2 ≤
      3 ^ (2 * k) * ∑ r ∈ Finset.range (2 * k), gradSq r V X := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have h := HyperbolicEquations.SymmetricSystem.norm_sq_le_sum_norm_apply_single_sq
      (iteratedFDeriv ℝ r V X)
    have h3 : (3 : ℝ) ^ r ≤ 3 ^ (2 * k) :=
      pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hr).le
    refine h.trans ?_
    have : 0 ≤ gradSq r V X := gradSq_nonneg _ _ _
    simp only [gradSq] at this ⊢
    push_cast
    exact mul_le_mul_of_nonneg_right h3 this
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ‖∑ i, (iteratedFDeriv ℝ (2 * k) (fun Y => a Y (V Y)) X 𝐞[d i] -
        θ X • iteratedFDeriv ℝ (2 * k) V X 𝐞[d i])‖ ^ 2
      ≤ (N * (B * S)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (N * B) ^ 2 * S ^ 2 := by ring
    _ ≤ (N * B) ^ 2 * ((2 * k) * (3 ^ (2 * k) *
          ∑ r ∈ Finset.range (2 * k), gradSq r V X)) := by
        gcongr
        exact hS.trans (mul_le_mul_of_nonneg_left hD (by positivity))
    _ = _ := by ring

/-- `I₀ ≤ ‖W‖²_{X^0_η}`. -/
theorem Iw_zero_le (η : ℝ) {W : R3 → St5} (hW : IsTestField W) :
    Iw 1 η 0 W ≤ RCLike.re (l2Inner η W W) := by
  simp only [Iw, re_l2Inner_self]
  refine integral_mono (integrable_bracket_gradSq hW _ 0) (integrable_of_test
    ((continuous_bracket_rpow _).mul (LinearStability.continuous_wNormSq' hW.1.continuous)) hW.2
      fun X h0 => by simp [h0, wNormSq]) fun X => ?_
  simp only [gradSq_zero, CharP.cast_eq_zero, mul_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (norm_sq_le_wNormSq _)
    (Real.rpow_pos_of_pos (bracket_pos X) _).le

/-- `I_{2k} ≲ ∫ φ₁^{4k}⟨X⟩^η|ΔᵏW|² + ‖W‖²_{X^0_η}` (Lemma B.3 and `φ₁ ≳ ⟨X⟩`). -/
theorem exists_Iw_top_le {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) (k : ℕ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ W : R3 → St5, IsTestField W →
      Iw 1 η (2 * k) W ≤ A * RCLike.re (topInner w.field η (2 * k) W W) +
        C * RCLike.re (l2Inner η W W) := by
  obtain ⟨C3, hC3⟩ := interp_B3 one_pos le_rfl η k one_pos
  obtain ⟨c, K, hc, hcK⟩ := w.comparable
  set c4 : ℝ := c ^ (4 * k)
  have hc4 : 0 < c4 := pow_pos hc _
  refine ⟨2 * c4⁻¹, |C3|, by positivity, abs_nonneg _, fun W hW => ?_⟩
  have hB3 := hC3 W hW
  set T := RCLike.re (topInner w.field η (2 * k) W W)
  have hI0 := Iw_zero_le η hW
  have hI00 : 0 ≤ Iw 1 η 0 W := Iw_nonneg _ _ _ _
  have hTop : ∫ X, bracket X ^ (2 * ((2 * k : ℕ) : ℝ) * 1 + η) * ‖lapIter k W X‖ ^ 2 ≤
      c4⁻¹ * T := by
    rw [show T = _ from re_topInner_even w.field η k W, ← integral_const_mul]
    have hl := contDiff_lapIter k hW.1
    have hlc := hasCompactSupport_lapIter k hW.2
    refine integral_mono (integrable_of_test ((continuous_bracket_rpow _).mul
      (hl.continuous.norm.pow 2)) hlc fun X h0 => by simp [h0])
      ((integrable_of_test (((w.contDiff_field'.continuous.pow _).mul
        (continuous_bracket_rpow _)).mul (LinearStability.continuous_wNormSq' hl.continuous)) hlc
          fun X h0 => by simp [h0, wNormSq]).const_mul _) fun X => ?_
    have hj := bracket_pos X
    have e : bracket X ^ (2 * ((2 * k : ℕ) : ℝ) * 1 + η) = bracket X ^ (4 * k) * bracket X ^ η := by
      rw [Real.rpow_add hj, ← Real.rpow_natCast]; congr 2; push_cast; ring
    have h1 : c4 * bracket X ^ (4 * k) ≤ w.field X ^ (2 * (2 * k)) := by
      rw [show 2 * (2 * k) = 4 * k by ring, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hcK X).1 _
    have hp : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos hj _).le
    rw [e, le_inv_mul_iff₀ hc4]
    calc c4 * (bracket X ^ (4 * k) * bracket X ^ η * ‖lapIter k W X‖ ^ 2)
        = (c4 * bracket X ^ (4 * k)) * (bracket X ^ η * ‖lapIter k W X‖ ^ 2) := by ring
      _ ≤ w.field X ^ (2 * (2 * k)) * (bracket X ^ η * wNormSq (lapIter k W X)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left (norm_sq_le_wNormSq _) hp)
            (by positivity) (pow_nonneg (w.field_pos X).le _)
      _ = _ := by ring
  have a1 : C3 * Iw 1 η 0 W ≤ |C3| * RCLike.re (l2Inner η W W) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hI00).trans
      (mul_le_mul_of_nonneg_left hI0 (abs_nonneg _))
  linarith

/-- **Lower-order terms**: for `r < 2k` and `ν > 0`, `I_r ≤ ν T + C L` uniformly in `r`, with
`T = ∫ φ₁^{4k}⟨X⟩^η|ΔᵏW|²`, `L = ‖W‖²_{X^0_η}` (independent of `ϖ`). -/
theorem exists_Iw_lower_le {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) (k : ℕ) {ν : ℝ}
    (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : R3 → St5, IsTestField W → ∀ r, r < 2 * k →
      Iw 1 η r W ≤ ν * RCLike.re (topInner w.field η (2 * k) W W) +
        C * RCLike.re (l2Inner η W W) := by
  obtain ⟨A, C3, hA, hC3, hB3⟩ := exists_Iw_top_le P w η k
  have key : ∀ r : Fin (2 * k), ∃ C : ℝ, ∀ W : R3 → St5, IsTestField W →
      Iw 1 η r W ≤ ν * RCLike.re (topInner w.field η (2 * k) W W) +
        C * RCLike.re (l2Inner η W W) := by
    intro r
    rcases Nat.eq_zero_or_pos (r : ℕ) with h0 | hpos
    · refine ⟨1, fun W hW => ?_⟩
      rw [h0]
      have := Iw_zero_le η hW
      have := re_topInner_self_nonneg w.field η (2 * k) W
      nlinarith
    · obtain ⟨C2, hC2⟩ := interp_B2 one_pos le_rfl η (n := r) (m := 2 * k) r.2
        (ν := ν / (A + 1)) (by positivity)
      refine ⟨ν / (A + 1) * C3 + |C2|, fun W hW => ?_⟩
      have h2 := hC2 W hW
      have h3 := hB3 W hW
      have hI0 := Iw_zero_le η hW
      have hI00 : 0 ≤ Iw 1 η 0 W := Iw_nonneg _ _ _ _
      have hT0 := re_topInner_self_nonneg w.field η (2 * k) W
      have hL0 : 0 ≤ RCLike.re (l2Inner η W W) := hI00.trans hI0
      have a1 : C2 * Iw 1 η 0 W ≤ |C2| * RCLike.re (l2Inner η W W) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) hI00).trans
          (mul_le_mul_of_nonneg_left hI0 (abs_nonneg _))
      have a2 : ν / (A + 1) * Iw 1 η (2 * k) W ≤ ν / (A + 1) *
          (A * RCLike.re (topInner w.field η (2 * k) W W) + C3 * RCLike.re (l2Inner η W W)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have a3 : ν / (A + 1) * A ≤ ν := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
      have a4 : ν / (A + 1) * A * RCLike.re (topInner w.field η (2 * k) W W) ≤
          ν * RCLike.re (topInner w.field η (2 * k) W W) := mul_le_mul_of_nonneg_right a3 hT0
      nlinarith
  choose C hC using key
  refine ⟨∑ r, |C r|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun W hW r hr => ?_⟩
  have h := hC ⟨r, hr⟩ W hW
  have hL0 : 0 ≤ RCLike.re (l2Inner η W W) := (Iw_nonneg _ _ _ _).trans (Iw_zero_le η hW)
  have : C ⟨r, hr⟩ ≤ ∑ r, |C r| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun r => |C r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
  have := mul_le_mul_of_nonneg_right this hL0
  simp only at h
  linarith

/-- If `F` is smooth and `X` lies outside the topological support of `F`, then `lapIter k F X`
vanishes. -/
theorem lapIter_eq_zero_of_notMem (k : ℕ) {F : R3 → St5} (hF : ContDiff ℝ ∞ F) {X : R3}
    (hX : X ∉ tsupport F) : lapIter k F X = 0 := by
  obtain ⟨ι, hι, d, hd⟩ := exists_lapIter_eq_sum k
  rw [hd F (contDiff_infty.1 hF (2 * k)) X]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : iteratedFDeriv ℝ (2 * k) F X = 0 :=
    Function.notMem_support.1 fun h => hX (support_iteratedFDeriv_subset _ h)
  simp [h]

/-- The commutator `Δᵏ(θV) − θΔᵏV`. -/
def remLap (k : ℕ) (θ : R3 → ℝ) (V : R3 → St5) (X : R3) : St5 :=
  lapIter k (fun Y => θ Y • V Y) X - θ X • lapIter k V X

/-- If `θ` is smooth and `V` is smooth, then `remLap k θ V` is continuous. -/
theorem continuous_remLap (k : ℕ) {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) {V : R3 → St5}
    (hV : ContDiff ℝ ∞ V) : Continuous (remLap k θ V) :=
  (contDiff_lapIter k (hθ.smul hV)).continuous.sub
    (hθ.continuous.smul (contDiff_lapIter k hV).continuous)

/-- Assume `θ` is smooth, `V` is smooth, and `X` lies outside the topological support of `θ`. Then
`remLap k θ V X` vanishes. -/
theorem remLap_eq_zero {k : ℕ} {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) {V : R3 → St5}
    (hV : ContDiff ℝ ∞ V) {X : R3} (hX : X ∉ tsupport θ) : remLap k θ V X = 0 := by
  have h1 : X ∉ tsupport (fun Y => θ Y • V Y) := fun h => hX (tsupport_smul_subset_left _ _ h)
  have h2 : lapIter k (fun Y => θ Y • V Y) X = 0 := lapIter_eq_zero_of_notMem k (hθ.smul hV) h1
  simp only [remLap, h2, image_eq_zero_of_notMem_tsupport hX, zero_smul, sub_zero]

/-- **The commutator is of lower order**: `∫ φ₁^{4k}⟨X⟩^η |Δᵏ(θW) − θΔᵏW|² ≤ εT + C_ε L`, with
`C_ε` independent of `ϖ`. -/
theorem exists_remLap_integral_le {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) (k : ℕ)
    {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : R3 → St5, IsTestField W →
      ∫ X, w.field X ^ (2 * (2 * k)) * bracket X ^ η * ‖remLap k θ W X‖ ^ 2 ≤
        ε * RCLike.re (topInner w.field η (2 * k) W W) + C * RCLike.re (l2Inner η W W) := by
  obtain ⟨K, hK0, hK⟩ := exists_commutator_lapIter k hθ hθc
  obtain ⟨r0, hr0⟩ := hθc.isCompact.isBounded.subset_closedBall (0 : R3)
  have ha : Continuous fun X => w.field X ^ (2 * (2 * k)) * bracket X ^ η :=
    (w.contDiff_field'.continuous.pow _).mul (continuous_bracket_rpow _)
  obtain ⟨A1, hA1⟩ := (isCompact_closedBall (0 : R3) r0).exists_bound_of_continuousOn
    ha.continuousOn
  set A0 := |A1|
  obtain ⟨c0, hc0, hc0b⟩ := exists_le_bracket_rpow (E := R3) η r0
  set M := A0 * K * c0⁻¹
  have hM : 0 ≤ M := by positivity
  set ν := ε / (M * (2 * k) + 1)
  have hν : 0 < ν := by positivity
  obtain ⟨C, hC0, hC⟩ := exists_Iw_lower_le P w η k hν
  refine ⟨M * (2 * k) * C, by positivity, fun W hW => ?_⟩
  have hpt : ∀ X, w.field X ^ (2 * (2 * k)) * bracket X ^ η * ‖remLap k θ W X‖ ^ 2 ≤
      M * ∑ r ∈ Finset.range (2 * k), bracket X ^ (2 * (r : ℝ) * 1 + η) * gradSq r W X := by
    intro X
    have hsum : 0 ≤ ∑ r ∈ Finset.range (2 * k), bracket X ^ (2 * (r : ℝ) * 1 + η) * gradSq r W X :=
      Finset.sum_nonneg fun r _ => mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le
        (gradSq_nonneg _ _ _)
    by_cases hX : X ∈ tsupport θ
    · have hXb := hr0 hX
      have haX : w.field X ^ (2 * (2 * k)) * bracket X ^ η ≤ A0 :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hA1 X hXb).trans (le_abs_self _))
      have ha0 : 0 ≤ w.field X ^ (2 * (2 * k)) * bracket X ^ η :=
        mul_nonneg (pow_nonneg (w.field_pos X).le _) (Real.rpow_pos_of_pos (bracket_pos X) _).le
      have hR := hK W hW.1 X
      have hg : ∑ r ∈ Finset.range (2 * k), gradSq r W X ≤
          c0⁻¹ * ∑ r ∈ Finset.range (2 * k), bracket X ^ (2 * (r : ℝ) * 1 + η) * gradSq r W X := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => ?_
        have h1 : c0 ≤ bracket X ^ (2 * (r : ℝ) * 1 + η) :=
          (hc0b X (mem_closedBall_zero_iff.1 hXb)).trans
            (Real.rpow_le_rpow_of_exponent_le (one_le_bracket X)
            (by have : (0 : ℝ) ≤ r := r.cast_nonneg; linarith))
        have h2 := mul_le_mul_of_nonneg_right h1 (gradSq_nonneg r W X)
        rw [← mul_assoc]
        calc gradSq r W X = c0⁻¹ * (c0 * gradSq r W X) := by field_simp
          _ ≤ c0⁻¹ * (bracket X ^ (2 * (r : ℝ) * 1 + η) * gradSq r W X) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
      have hgs : 0 ≤ ∑ r ∈ Finset.range (2 * k), gradSq r W X :=
        Finset.sum_nonneg fun _ _ => gradSq_nonneg _ _ _
      calc w.field X ^ (2 * (2 * k)) * bracket X ^ η * ‖remLap k θ W X‖ ^ 2
          ≤ A0 * (K * ∑ r ∈ Finset.range (2 * k), gradSq r W X) :=
            mul_le_mul haX hR (sq_nonneg _) (abs_nonneg _)
        _ ≤ A0 * (K * (c0⁻¹ * ∑ r ∈ Finset.range (2 * k),
              bracket X ^ (2 * (r : ℝ) * 1 + η) * gradSq r W X)) := by gcongr
        _ = _ := by ring
    · rw [remLap_eq_zero hθ hW.1 hX]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  have hcs : HasCompactSupport (remLap k θ W) :=
    HasCompactSupport.intro hθc.isCompact fun X hX => remLap_eq_zero hθ hW.1 hX
  have i1 : Integrable fun X => w.field X ^ (2 * (2 * k)) * bracket X ^ η * ‖remLap k θ W X‖ ^ 2 :=
    integrable_of_test (ha.mul ((continuous_remLap k hθ hW.1).norm.pow 2)) hcs
      fun X h0 => by simp [h0]
  have i2 : ∀ r : ℕ, Integrable fun X => bracket X ^ (2 * (r : ℝ) * 1 + η) * gradSq r W X :=
    fun r => integrable_bracket_gradSq hW _ r
  have hT0 := re_topInner_self_nonneg w.field η (2 * k) W
  have hL0 : 0 ≤ RCLike.re (l2Inner η W W) := (Iw_nonneg _ _ _ _).trans (Iw_zero_le η hW)
  calc ∫ X, w.field X ^ (2 * (2 * k)) * bracket X ^ η * ‖remLap k θ W X‖ ^ 2
      ≤ ∫ X, M * ∑ r ∈ Finset.range (2 * k), bracket X ^ (2 * (r : ℝ) * 1 + η) * gradSq r W X :=
        integral_mono i1 ((integrable_finsetSum _ fun r _ => i2 r).const_mul _) hpt
    _ = M * ∑ r ∈ Finset.range (2 * k), Iw 1 η r W := by
        rw [integral_const_mul, integral_finsetSum _ fun r _ => i2 r]; rfl
    _ ≤ M * ∑ r ∈ Finset.range (2 * k), (ν * RCLike.re (topInner w.field η (2 * k) W W) +
          C * RCLike.re (l2Inner η W W)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr =>
          hC W hW r (Finset.mem_range.1 hr)) hM
    _ = M * (2 * k) * ν * RCLike.re (topInner w.field η (2 * k) W W) +
          M * (2 * k) * C * RCLike.re (l2Inner η W W) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := by
        have : M * (2 * k) * ν ≤ ε := by
          simp only [ν]
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith
        nlinarith

/-- `topInner φ1 η (2 * k) V W` is the integral `∫ X, ((φ1 X ^ (2 * (2 * k)) * bracket X ^ η : ℝ)
: ℂ) * wInner (lapIter k V X) (lapIter k W X)`. -/
theorem topInner_two_mul_eq (φ1 : R3 → ℝ) (η : ℝ) (k : ℕ) (V W : R3 → St5) :
    topInner φ1 η (2 * k) V W = ∫ X, ((φ1 X ^ (2 * (2 * k)) * bracket X ^ η : ℝ) : ℂ) *
      wInner (lapIter k V X) (lapIter k W X) := by
  unfold topInner
  rw [if_pos (even_two_mul k), Nat.mul_div_cancel_left k two_pos]

/-- `lapIter k (fun Y => θ Y • V Y) X` equals `θ X • lapIter k V X + remLap k θ V X`. -/
theorem lapIter_smul_eq (k : ℕ) (θ : R3 → ℝ) (V : R3 → St5) (X : R3) :
    lapIter k (fun Y => θ Y • V Y) X = θ X • lapIter k V X + remLap k θ V X := by
  simp [remLap]

/-- `wNormSq (t • v)` equals `t ^ 2 * wNormSq v`. -/
theorem wNormSq_real_smul (t : ℝ) (v : St5) : wNormSq (t • v) = t ^ 2 * wNormSq v := by
  simp only [wNormSq, Finset.mul_sum, PiLp.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- `wNormSq (u + v)` is bounded above by `2 * wNormSq u + 2 * wNormSq v`. -/
theorem wNormSq_add_le (u v : St5) : wNormSq (u + v) ≤ 2 * wNormSq u + 2 * wNormSq v := by
  simp only [wNormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have hw := wt_pos c
  have h := norm_add_le (u c) (v c)
  have h2 : ‖(u + v) c‖ ^ 2 ≤ 2 * ‖u c‖ ^ 2 + 2 * ‖v c‖ ^ 2 := by
    rw [PiLp.add_apply]
    nlinarith [norm_nonneg (u c + v c), norm_nonneg (u c), norm_nonneg (v c),
      sq_nonneg (‖u c‖ - ‖v c‖)]
  nlinarith

/-- If `θ` is smooth and `θ` has compact support, then there exists `Θ : ℝ` such that `Θ` is
nonnegative and for every `X`, the absolute value of `θ X` is bounded above by `Θ`. -/
theorem exists_abs_le_of_compact {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) : ∃ Θ : ℝ, 0 ≤ Θ ∧ ∀ X, |θ X| ≤ Θ := by
  obtain ⟨C, hC⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  exact ⟨|C|, abs_nonneg _, fun X => (Real.norm_eq_abs _ ▸ hC X).trans (le_abs_self _)⟩

/-- **Top-order bound for the multiplier**: `T(θW) ≤ A T(W) + C L(W)`. -/
theorem exists_topInner_mul_le {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) (k : ℕ)
    {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ W : R3 → St5, IsTestField W →
      RCLike.re (topInner w.field η (2 * k) (fun Y => θ Y • W Y) (fun Y => θ Y • W Y)) ≤
        A * RCLike.re (topInner w.field η (2 * k) W W) + C * RCLike.re (l2Inner η W W) := by
  obtain ⟨C, hC0, hC⟩ := exists_remLap_integral_le P w η k hθ hθc one_pos
  obtain ⟨Θ, hΘ0, hΘ⟩ := exists_abs_le_of_compact hθ hθc
  refine ⟨2 * Θ ^ 2 + 3, 3 * C, by positivity, by positivity, fun W hW => ?_⟩
  set a : R3 → ℝ := fun X => w.field X ^ (2 * (2 * k)) * bracket X ^ η
  have ha : Continuous a := (w.contDiff_field'.continuous.pow _).mul (continuous_bracket_rpow _)
  have ha0 : ∀ X, 0 ≤ a X := fun X =>
    mul_nonneg (pow_nonneg (w.field_pos X).le _) (Real.rpow_pos_of_pos (bracket_pos X) _).le
  have hθW : IsTestField (fun Y => θ Y • W Y) :=
    ⟨hθ.smul hW.1, hW.2.mono fun X hX h0 => hX (by simp only [h0, smul_zero])⟩
  rw [re_topInner_even, re_topInner_even]
  have hR := hC W hW
  rw [re_topInner_even] at hR
  have hl := contDiff_lapIter k hW.1
  have hlc := hasCompactSupport_lapIter k hW.2
  have i1 : Integrable fun X => a X * wNormSq (lapIter k (fun Y => θ Y • W Y) X) :=
    integrable_of_test (ha.mul (LinearStability.continuous_wNormSq' (contDiff_lapIter k
        hθW.1).continuous))
      (hasCompactSupport_lapIter k hθW.2) fun X h0 => by simp [h0, wNormSq]
  have i2 : Integrable fun X => a X * wNormSq (lapIter k W X) :=
    integrable_of_test (ha.mul (LinearStability.continuous_wNormSq' hl.continuous)) hlc
      fun X h0 => by simp [h0, wNormSq]
  have hcs : HasCompactSupport (remLap k θ W) :=
    HasCompactSupport.intro hθc.isCompact fun X hX => remLap_eq_zero hθ hW.1 hX
  have i3 : Integrable fun X => a X * ‖remLap k θ W X‖ ^ 2 :=
    integrable_of_test (ha.mul ((continuous_remLap k hθ hW.1).norm.pow 2)) hcs
      fun X h0 => by simp [h0]
  have hpt : ∀ X, a X * wNormSq (lapIter k (fun Y => θ Y • W Y) X) ≤
      (2 * Θ ^ 2) * (a X * wNormSq (lapIter k W X)) + 3 * (a X * ‖remLap k θ W X‖ ^ 2) := by
    intro X
    rw [lapIter_smul_eq]
    have h1 := wNormSq_add_le (θ X • lapIter k W X) (remLap k θ W X)
    rw [wNormSq_real_smul] at h1
    have h2 := wNormSq_le (remLap k θ W X)
    have h3 : θ X ^ 2 ≤ Θ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΘ X) 2
    have h4 := wNormSq_nonneg (lapIter k W X)
    have h5 := ha0 X
    have : wNormSq (θ X • lapIter k W X + remLap k θ W X) ≤
        2 * Θ ^ 2 * wNormSq (lapIter k W X) + 3 * ‖remLap k θ W X‖ ^ 2 := by nlinarith
    calc a X * wNormSq (θ X • lapIter k W X + remLap k θ W X)
        ≤ a X * (2 * Θ ^ 2 * wNormSq (lapIter k W X) + 3 * ‖remLap k θ W X‖ ^ 2) :=
          mul_le_mul_of_nonneg_left this h5
      _ = _ := by ring
  have := integral_mono i1 (((i2.const_mul _).add (i3.const_mul _))) hpt
  simp only [Pi.add_apply] at this
  rw [integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul,
    integral_const_mul] at this
  have hT0 : 0 ≤ ∫ X, a X * wNormSq (lapIter k W X) :=
    integral_nonneg fun X => mul_nonneg (ha0 X) (wNormSq_nonneg _)
  simp only [a] at this hT0
  nlinarith

/-- **Gårding-type lower bound**: for `θ ≥ 0`, `Re T(θW, W) ≥ −εT(W) − C_ε L(W)`. -/
theorem exists_re_topInner_mul_ge {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) (k : ℕ)
    {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθ0 : ∀ X, 0 ≤ θ X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : R3 → St5, IsTestField W →
      -(ε * RCLike.re (topInner w.field η (2 * k) W W)) - C * RCLike.re (l2Inner η W W) ≤
        RCLike.re (topInner w.field η (2 * k) (fun Y => θ Y • W Y) W) := by
  set s : ℝ := ε⁻¹
  have hs : 0 < s := inv_pos.2 hε
  obtain ⟨C, hC0, hC⟩ := exists_remLap_integral_le P w η k hθ hθc (ε := ε ^ 2 / 2) (by positivity)
  refine ⟨(3 / 4) * s * C, by positivity, fun W hW => ?_⟩
  set a : R3 → ℝ := fun X => w.field X ^ (2 * (2 * k)) * bracket X ^ η
  have ha : Continuous a := (w.contDiff_field'.continuous.pow _).mul (continuous_bracket_rpow _)
  have ha0 : ∀ X, 0 ≤ a X := fun X =>
    mul_nonneg (pow_nonneg (w.field_pos X).le _) (Real.rpow_pos_of_pos (bracket_pos X) _).le
  have hθW : IsTestField (fun Y => θ Y • W Y) :=
    ⟨hθ.smul hW.1, hW.2.mono fun X hX h0 => hX (by simp only [h0, smul_zero])⟩
  have hR := hC W hW
  have hl := contDiff_lapIter k hW.1
  have hlc := hasCompactSupport_lapIter k hW.2
  rw [re_topInner_even] at hR ⊢
  rw [topInner_two_mul_eq w.field η k (fun Y => θ Y • W Y) W]
  have iF : Integrable fun X => ((a X : ℝ) : ℂ) *
      wInner (lapIter k (fun Y => θ Y • W Y) X) (lapIter k W X) :=
    integrable_wInner ha (contDiff_lapIter k hθW.1).continuous hl.continuous hlc
  rw [← integral_re iF]
  have hcs : HasCompactSupport (remLap k θ W) :=
    HasCompactSupport.intro hθc.isCompact fun X hX => remLap_eq_zero hθ hW.1 hX
  have i2 : Integrable fun X => a X * wNormSq (lapIter k W X) :=
    integrable_of_test (ha.mul (LinearStability.continuous_wNormSq' hl.continuous)) hlc
      fun X h0 => by simp [h0, wNormSq]
  have i3 : Integrable fun X => a X * ‖remLap k θ W X‖ ^ 2 :=
    integrable_of_test (ha.mul ((continuous_remLap k hθ hW.1).norm.pow 2)) hcs
      fun X h0 => by simp [h0]
  have hpt : ∀ X, -(3 / 4 * s * (a X * ‖remLap k θ W X‖ ^ 2) +
      1 / 2 * s⁻¹ * (a X * wNormSq (lapIter k W X))) ≤
      RCLike.re (((a X : ℝ) : ℂ) * wInner (lapIter k (fun Y => θ Y • W Y) X) (lapIter k W X)) := by
    intro X
    have e : RCLike.re (((a X : ℝ) : ℂ) *
        wInner (lapIter k (fun Y => θ Y • W Y) X) (lapIter k W X)) =
        a X * (θ X * wNormSq (lapIter k W X)) +
          a X * (wInner (remLap k θ W X) (lapIter k W X)).re := by
      rw [lapIter_smul_eq, wInner_add_left, RCLike.real_smul_eq_coe_smul (K := ℂ) (θ X),
        wInner_smul_left, wInner_self]
      simp [Complex.mul_re, mul_add]
    rw [e]
    have h1 : 0 ≤ a X * (θ X * wNormSq (lapIter k W X)) :=
      mul_nonneg (ha0 X) (mul_nonneg (hθ0 X) (wNormSq_nonneg _))
    have h2 := norm_wInner_le_amgm (remLap k θ W X) (lapIter k W X) hs
    have h3 := wNormSq_le (remLap k θ W X)
    have h4 : -‖wInner (remLap k θ W X) (lapIter k W X)‖ ≤
        (wInner (remLap k θ W X) (lapIter k W X)).re := by
      have := Complex.abs_re_le_norm (wInner (remLap k θ W X) (lapIter k W X))
      linarith [neg_abs_le (wInner (remLap k θ W X) (lapIter k W X)).re]
    have h5 := ha0 X
    have h6 : a X * (-(s * wNormSq (remLap k θ W X) + s⁻¹ * wNormSq (lapIter k W X)) / 2) ≤
        a X * (wInner (remLap k θ W X) (lapIter k W X)).re :=
      mul_le_mul_of_nonneg_left (by linarith) h5
    have h7 : a X * (s * wNormSq (remLap k θ W X)) ≤ a X * (s * (3 / 2 * ‖remLap k θ W X‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hs.le) h5
    nlinarith
  have := integral_mono (((i3.const_mul _).add (i2.const_mul _)).neg) (iF.re) hpt
  simp only [Pi.add_apply, Pi.neg_apply] at this
  rw [integral_neg, integral_add (i3.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul] at this
  have hT0 : 0 ≤ ∫ X, a X * wNormSq (lapIter k W X) :=
    integral_nonneg fun X => mul_nonneg (ha0 X) (wNormSq_nonneg _)
  simp only [a] at this hT0
  set T := ∫ X, w.field X ^ (2 * (2 * k)) * bracket X ^ η * wNormSq (lapIter k W X)
  set Q := ∫ X, w.field X ^ (2 * (2 * k)) * bracket X ^ η * ‖remLap k θ W X‖ ^ 2
  have e1 : 3 / 4 * s * Q ≤ 3 / 4 * s * (ε ^ 2 / 2 * T) + 3 / 4 * s * C *
      RCLike.re (l2Inner η W W) := by
    have := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ 3 / 4 * s)
    linarith
  have e2 : 3 / 4 * s * (ε ^ 2 / 2 * T) = 3 / 8 * ε * T := by
    simp only [s]; field_simp; ring
  have e3 : 1 / 2 * s⁻¹ * T = 1 / 2 * ε * T := by simp only [s, inv_inv]
  nlinarith

/-- A smooth, compactly supported, radial multiplier preserves radial test fields. -/
theorem smul_mem_radialTest {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) {σ : ℝ → ℝ}
    (hσ : ∀ X, θ X = σ ‖X‖) {W : R3 → St5} (hW : W ∈ radialTest) :
    (fun X => θ X • W X) ∈ radialTest := by
  obtain ⟨h1, h2, h3⟩ := hW
  refine ⟨hθ.smul h1, h2.mono fun X hX h0 => hX (by simp only [h0, smul_zero]), ?_⟩
  have e : (fun X => θ X • W X) = fun X => ((θ X : ℝ) : ℂ) • W X :=
    funext fun X => RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  rw [e]
  exact isRadialField_smul (fun ξ => ((σ ξ : ℝ) : ℂ)) (fun X => by rw [hσ X]) h3

/-- Multiplication by a radial multiplier, on radial test fields. -/
def mulRad {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) {σ : ℝ → ℝ} (hσ : ∀ X, θ X = σ ‖X‖) :
    radialTest →ₗ[ℂ] radialTest where
  toFun W := ⟨fun X => θ X • (W : R3 → St5) X, smul_mem_radialTest hθ hσ W.2⟩
  map_add' V W := Subtype.ext (funext fun X => by simp [smul_add])
  map_smul' c W := Subtype.ext (funext fun X => by
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply]
    rw [smul_comm])

/-- Assume `θ` is continuous, `V` is continuous, `W` is continuous, and `W` has compact support.
Then the real part of `l2Inner η (fun X => θ X • V X) W` is the integral `∫ X, θ X * (bracket X ^
η * RCLike.re (wInner (V X) (W X)))`. -/
theorem re_l2Inner_smul (η : ℝ) (θ : R3 → ℝ) (V W : R3 → St5) (hc : Continuous θ)
    (hV : Continuous V) (hW : Continuous W) (hWc : HasCompactSupport W) :
    RCLike.re (l2Inner η (fun X => θ X • V X) W) =
      ∫ X, θ X * (bracket X ^ η * RCLike.re (wInner (V X) (W X))) := by
  unfold l2Inner
  have hi : Integrable fun X => ((bracket X ^ η : ℝ) : ℂ) * wInner (θ X • V X) (W X) :=
    integrable_wInner (F := fun X => θ X • V X) (continuous_bracket_rpow η) (hc.smul hV) hW hWc
  rw [← integral_re hi]
  congr 1
  funext X
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), wInner_smul_left]
  simp
  ring

/-- **The multiplier on `X^{2k}_{ℂ,η}`**: multiplication by a smooth, compactly supported, radial
`θ` extends to a bounded operator. -/
theorem exists_mulX {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) {k : ℕ} (hk : 1 ≤ k) {ϖ : ℝ}
    (hϖ : 0 < ϖ) {θ : R3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) {σ : ℝ → ℝ}
    (hσ : ∀ X, θ X = σ ‖X‖) :
    ∃ M : XC (w.par η ϖ hϖ) (2 * k) →L[ℂ] XC (w.par η ϖ hϖ) (2 * k),
      ∀ W : radialTest, M (ofRad W) = ofRad (mulRad hθ hσ W) := by
  set p := w.par η ϖ hϖ
  obtain ⟨A, C, hA, hC, hAC⟩ := exists_topInner_mul_le P w η k hθ hθc
  obtain ⟨Θ, hΘ0, hΘ⟩ := exists_abs_le_of_compact hθ hθc
  set CM := A + C * ϖ⁻¹ + Θ ^ 2
  have hCM : 0 ≤ CM := by positivity
  have hb : ∀ W : radialTest, xNormSq w.field η ϖ (2 * k) (mulRad hθ hσ W) ≤
      CM * xNormSq w.field η ϖ (2 * k) W := by
    intro W
    have hWt : IsTestField (W : R3 → St5) := ⟨W.2.1, W.2.2.1⟩
    rw [xNormSq, xNormSq, re_xInner_two_mul _ _ _ hk, re_xInner_two_mul _ _ _ hk]
    have h1 := hAC W hWt
    have hT0 := re_topInner_self_nonneg w.field η (2 * k) W
    have hL0 : 0 ≤ RCLike.re (l2Inner η W W) := by
      rw [re_l2Inner_self]; exact l2_density_nonneg η W
    have h2 : RCLike.re (l2Inner η ((mulRad hθ hσ W : radialTest) : R3 → St5)
        (mulRad hθ hσ W)) ≤ Θ ^ 2 * RCLike.re (l2Inner η W W) := by
      rw [re_l2Inner_self, re_l2Inner_self, ← integral_const_mul]
      have hc := W.2.1.continuous
      refine integral_mono (integrable_of_test ((continuous_bracket_rpow _).mul
        (LinearStability.continuous_wNormSq' (hθ.continuous.smul hc))) W.2.2.1 fun X h0 => by
          simp [mulRad, h0, wNormSq]) ((integrable_of_test ((continuous_bracket_rpow _).mul
        (LinearStability.continuous_wNormSq'
            hc)) W.2.2.1 fun X h0 => by simp [h0, wNormSq]).const_mul _)
        fun X => ?_
      change bracket X ^ η * wNormSq (θ X • (W : R3 → St5) X) ≤ _
      rw [wNormSq_real_smul]
      have h3 : θ X ^ 2 ≤ Θ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΘ X) 2
      have := mul_le_mul_of_nonneg_right h3 (mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) η).le
        (wNormSq_nonneg ((W : R3 → St5) X)))
      linarith
    change RCLike.re (topInner w.field η (2 * k) (fun Y => θ Y • (W : R3 → St5) Y)
      (fun Y => θ Y • (W : R3 → St5) Y)) + ϖ * _ ≤ _
    have e : C * RCLike.re (l2Inner η W W) = C * ϖ⁻¹ * (ϖ * RCLike.re (l2Inner η W W)) := by
      field_simp
    have h4 := mul_le_mul_of_nonneg_left h2 hϖ.le
    have h5 : 0 ≤ C * ϖ⁻¹ * RCLike.re (topInner w.field η (2 * k) W W) := by positivity
    have h6 : 0 ≤ Θ ^ 2 * RCLike.re (topInner w.field η (2 * k) W W) := by positivity
    have h7 : 0 ≤ A * (ϖ * RCLike.re (l2Inner η W W)) := by positivity
    simp only [CM]
    nlinarith
  let f : PreX p (2 * k) →ₗ[ℂ] XC p (2 * k) := (ofRadL p (2 * k)).comp (mulRad hθ hσ)
  refine ⟨(f.mkContinuous (√CM) fun W => ?_).extend UniformSpace.Completion.toComplL,
    fun W => ?_⟩
  · have h1 := hb (show radialTest from W)
    have h2 : ‖W‖ ^ 2 = xNormSq w.field η ϖ (2 * k) (show radialTest from W) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      rfl
    have h3 : ‖f W‖ ^ 2 = xNormSq w.field η ϖ (2 * k) (mulRad hθ hσ (show radialTest from W)) :=
      norm_ofRad_sq _
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [h3, mul_pow, Real.sq_sqrt hCM, h2]
    exact h1
  · exact ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe _) _

/-- The radial profile of the cutoff `ψ_R` (`= 1` on `[0, R]`, `= 0` on `[2R, ∞)`). -/
def cutR (R ξ : ℝ) : ℝ := Real.smoothTransition ((4 * R ^ 2 - ξ ^ 2) / (3 * R ^ 2))

/-- `fun X : R3 => cutR R ‖X‖` is smooth. -/
theorem contDiff_cutR (R : ℝ) : ContDiff ℝ ∞ fun X : R3 => cutR R ‖X‖ :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

/-- Assume `0 < R`, `0 ≤ ξ`, and `ξ ≤ R`. Then `cutR R ξ` equals one. -/
theorem cutR_eq_one {R : ℝ} (hR : 0 < R) {ξ : ℝ} (hξ : 0 ≤ ξ) (h : ξ ≤ R) : cutR R ξ = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- If `0 < R` and `2 * R ≤ ξ`, then `cutR R ξ` vanishes. -/
theorem cutR_eq_zero {R : ℝ} (hR : 0 < R) {ξ : ℝ} (h : 2 * R ≤ ξ) : cutR R ξ = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  nlinarith

/-- If `0 < R`, then the topological support of `(fun X : R3 => cutR R ‖X‖)` is contained in
`Metric.closedBall 0 (2 * R)`. -/
theorem tsupport_cutR_subset {R : ℝ} (hR : 0 < R) :
    tsupport (fun X : R3 => cutR R ‖X‖) ⊆ Metric.closedBall 0 (2 * R) := by
  refine closure_minimal (fun X hX => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hX (cutR_eq_zero hR (le_of_lt (not_le.1 h)))

end Multiplier

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
