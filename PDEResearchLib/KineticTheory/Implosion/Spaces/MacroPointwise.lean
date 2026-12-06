import PDEResearchLib.KineticTheory.Implosion.Spaces.FMComparable
import PDEResearchLib.KineticTheory.Implosion.PhaseEmbedding
import PDEResearchLib.Toolkit.Calculus.Gluing.ForwardInterpolation

/-!
# Weighted `L²` and local pointwise bounds of macro fields by `X^{2K}_η`

For macro-regular `W` (`IsMacroRegular η W`, any `η ∈ ℝ`) and `ϖ > 0`:

* `lintegral_wc_En_le_mp`: `∫ ⟨X⟩^η Eₙ(cᵢ(W)) ≲ ‖W‖²_{X^{2K}_η}` for the coordinates `cᵢ(W)`
  (`FMAux.wc`), from the weighted elliptic estimate `FMAux.weighted_elliptic`;
* `lintegral_bracket_iteratedFDeriv_le_mp`: `∫ ⟨X⟩^{η+2n} ‖∇ⁿW‖² ≲ ‖W‖²_{X^{2K}_η}` for `n ≤ 2K`
  (and `…_wc_…` for the coordinates);
* `norm_iteratedFDeriv_le_XnNorm_mp`: **local pointwise bound**, for `m + 3 ≤ 2K` and `R`,
  `sup_{‖X‖ ≤ R} ‖∇ᵐW(X)‖ ≤ C(R, m) ‖W‖_{X^{2K}_η}` (the elementary unit-cube bound of
  `Toolkit/FunctionSpaces/Sobolev/Embeddings/SobolevInequality/UnitCubeBound.lean` in the
  coordinates of `ℝ³`; the weight `⟨X⟩^η` is bounded below on bounded sets, so any `η`, e.g. `η_`
  or `η̄ < 0`, is allowed).

Auxiliary: `norm_iteratedFDeriv_sq_le_wc_mp` (`‖∇ⁿW‖² ≤ (3/5) Σᵢ ‖∇ⁿcᵢ(W)‖²`),
`abs_le_cube_mp` (the scalar cube bound), `norm_iteratedFDeriv_iteratedFDeriv_apply_le_mp`.

Used for the fixed point of BCGJVY Theorem 9.2 (`KineticTheory/Implosion/Bootstrap`): pointwise
decay of the increments of the iteration from the contraction in `X^{2k}_{η_}`, and uniform local
bounds of all derivatives from the solvability bounds in `Xⁿ_{η̄}`.
-/

open MeasureTheory Real Set Finset Filter
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos bracket_rpow_add_two_mul contDiff_bracket_rpow
  exists_le_bracket_rpow one_le_bracket)
open Toolkit.Calculus

/-! ### Coordinates and weighted integrals -/

/-- `‖w‖² ≤ (3/5) Σᵢ cᵢ(w)²`. -/
theorem norm_sq_le_fmCoef_mp (w : Vel 3 × ℝ × ℝ) :
    ‖w‖ ^ 2 ≤ 3 / 5 * ∑ i, Background.fmCoef w i ^ 2 := by
  rw [Background.FMAux.sum_fmCoef_sq]
  have hS : 0 ≤ ‖w.1‖ ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 := by positivity
  have h1 : ‖w‖ ≤ √(‖w.1‖ ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) := by
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le (Real.le_sqrt_of_sq_le ?_) (max_le (Real.le_sqrt_of_sq_le ?_)
      (Real.le_sqrt_of_sq_le ?_))
    · nlinarith [sq_nonneg w.2.1, sq_nonneg w.2.2]
    · rw [sq_abs]; nlinarith [sq_nonneg ‖w.1‖, sq_nonneg w.2.2]
    · rw [sq_abs]; nlinarith [sq_nonneg ‖w.1‖, sq_nonneg w.2.1]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [Real.sq_sqrt hS] at h2
  nlinarith [sq_nonneg w.2.2]

/-- `‖∇ⁿW(X)‖² ≤ (3/5) Σᵢ ‖∇ⁿcᵢ(W)(X)‖²`. -/
theorem norm_iteratedFDeriv_sq_le_wc_mp {W : MacroField} (hW : ContDiff ℝ ∞ W) (n : ℕ)
    (X : Vel 3) : ‖iteratedFDeriv ℝ n W X‖ ^ 2 ≤
      3 / 5 * ∑ i, ‖iteratedFDeriv ℝ n (Background.FMAux.wc W i) X‖ ^ 2 := by
  set S := 3 / 5 * ∑ i, ‖iteratedFDeriv ℝ n (Background.FMAux.wc W i) X‖ ^ 2
  have hS : 0 ≤ S := by positivity
  have he : ∀ i, iteratedFDeriv ℝ n (Background.FMAux.wc W i) X =
      (Background.FMAux.fmL i).compContinuousMultilinearMap (iteratedFDeriv ℝ n W X) := fun i =>
    (Background.FMAux.fmL i).iteratedFDeriv_comp_left hW.contDiffAt (by exact_mod_cast le_top)
  have hb : ‖iteratedFDeriv ℝ n W X‖ ≤ √S := by
    refine ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
    set P := ∏ k, ‖v k‖
    have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hc : ∀ i, |Background.fmCoef (iteratedFDeriv ℝ n W X v) i| ≤
        ‖iteratedFDeriv ℝ n (Background.FMAux.wc W i) X‖ * P := fun i => by
      rw [← Background.FMAux.fmL_apply, ← Real.norm_eq_abs, he i]
      exact ((Background.FMAux.fmL i).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n W X)).le_opNorm v
    have h1 := norm_sq_le_fmCoef_mp (iteratedFDeriv ℝ n W X v)
    have hsq : ∀ i, Background.fmCoef (iteratedFDeriv ℝ n W X v) i ^ 2 ≤
        (‖iteratedFDeriv ℝ n (Background.FMAux.wc W i) X‖ * P) ^ 2 := fun i =>
      sq_le_sq' (abs_le.1 (hc i)).1 (abs_le.1 (hc i)).2
    have h2 : 3 / 5 * ∑ i, Background.fmCoef (iteratedFDeriv ℝ n W X v) i ^ 2 ≤ S * P ^ 2 := by
      calc 3 / 5 * ∑ i, Background.fmCoef (iteratedFDeriv ℝ n W X v) i ^ 2
          ≤ 3 / 5 * ∑ i : Fin 5, (‖iteratedFDeriv ℝ n (Background.FMAux.wc W i) X‖ * P) ^ 2 := by
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsq i) (by norm_num)
        _ = S * P ^ 2 := by simp only [S, mul_pow, ← Finset.sum_mul]; ring
    have h3 : ‖iteratedFDeriv ℝ n W X v‖ ^ 2 ≤ (√S * P) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
  have := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rwa [Real.sq_sqrt hS] at this

/-- **The coordinates are controlled by `X^{2K}_η`**:
`∫ ⟨X⟩^η E_{2K}(cᵢ(W)) ≲ ‖W‖²_{X^{2K}_η}` (weighted elliptic estimate). -/
theorem lintegral_wc_En_le_mp (Wt : SpatialWeight) (K : ℕ) (η ϖ : ℝ) (hϖ : 0 < ϖ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W, IsMacroRegular η W → ∀ i,
      ∫⁻ X, ENNReal.ofReal (bracket X ^ η * Background.FMAux.En Wt (2 * K)
        (Background.FMAux.wc W i) X) ≤ ENNReal.ofReal (C * XnNorm Wt (2 * K) η ϖ W ^ 2) := by
  obtain ⟨KE, hKE0, hKE⟩ := Background.FMAux.weighted_elliptic Wt K η
  obtain ⟨c2, hc2def⟩ : ∃ c2 : ℝ, c2 = 5 / 3 * max 1 ϖ⁻¹ := ⟨_, rfl⟩
  have hc2 : 0 ≤ c2 := by rw [hc2def]; positivity
  refine ⟨KE * c2, mul_nonneg hKE0 hc2, fun W hW i => ?_⟩
  set w := Background.FMAux.wc W i
  have hwc : ContDiff ℝ ∞ w := Background.FMAux.contDiff_wc hW.1 i
  obtain ⟨hIn, hIi⟩ := Background.FMAux.integrand_facts Wt K η ϖ hϖ.le hW
  set I : Vel 3 → ℝ := fun X => bracket X ^ η * (Wt.φ X ^ (2 * (2 * K)) *
    topPair (2 * K) W W X + ϖ * macroPair id id W W X)
  have hp : ∀ X : Vel 3, bracket X ^ η * (Wt.φ X ^ (2 * (2 * K)) * lapIter K w X ^ 2 + w X ^ 2) ≤
      c2 * I X := by
    intro X
    simp only [I, Background.FMAux.topPair_eq hW.1 K X, Background.FMAux.macroPair_eq W X]
    have hJ := Real.rpow_nonneg (bracket_pos X).le η
    have hφ : 0 ≤ Wt.φ X ^ (2 * (2 * K)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have hL : lapIter K w X ^ 2 ≤ ∑ j, lapIter K (Background.FMAux.wc W j) X ^ 2 :=
      Finset.single_le_sum (f := fun j => lapIter K (Background.FMAux.wc W j) X ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hw : w X ^ 2 ≤ ∑ j, Background.FMAux.wc W j X ^ 2 :=
      Finset.single_le_sum (f := fun j => Background.FMAux.wc W j X ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    set A := ∑ j, Background.FMAux.wc W j X ^ 2
    set T := ∑ j, lapIter K (Background.FMAux.wc W j) X ^ 2
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm1 : (1 : ℝ) ≤ max 1 ϖ⁻¹ := le_max_left _ _
    have hm2 : ϖ⁻¹ ≤ max 1 ϖ⁻¹ := le_max_right _ _
    have hA' : A ≤ max 1 ϖ⁻¹ * (ϖ * A) := by
      have : ϖ⁻¹ * (ϖ * A) = A := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hm2 (mul_nonneg hϖ.le hA)]
    have hT' : Wt.φ X ^ (2 * (2 * K)) * T ≤ max 1 ϖ⁻¹ * (Wt.φ X ^ (2 * (2 * K)) * T) := by
      nlinarith [mul_nonneg hφ (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        sq_nonneg (lapIter K (Background.FMAux.wc W j) X))]
    have key : Wt.φ X ^ (2 * (2 * K)) * lapIter K w X ^ 2 + w X ^ 2 ≤
        c2 * (Wt.φ X ^ (2 * (2 * K)) * (3 / 5 * T) + ϖ * (3 / 5 * A)) := by
      have := mul_le_mul_of_nonneg_left hL hφ
      rw [hc2def]; nlinarith
    calc bracket X ^ η * (Wt.φ X ^ (2 * (2 * K)) * lapIter K w X ^ 2 + w X ^ 2)
        ≤ bracket X ^ η * (c2 * (Wt.φ X ^ (2 * (2 * K)) * (3 / 5 * T) + ϖ * (3 / 5 * A))) :=
          mul_le_mul_of_nonneg_left key hJ
      _ = _ := by ring
  have hX : XnNorm Wt (2 * K) η ϖ W ^ 2 = ∫ X, I X := by
    show √(XnInner Wt (2 * K) η ϖ W W) ^ 2 = _
    rw [Real.sq_sqrt]
    · rfl
    · exact integral_nonneg hIn
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η * Background.FMAux.En Wt (2 * K) w X)
      ≤ ENNReal.ofReal KE * ∫⁻ X, ENNReal.ofReal
          (bracket X ^ η * (Wt.φ X ^ (2 * (2 * K)) * lapIter K w X ^ 2 + w X ^ 2)) := hKE w hwc
    _ ≤ ENNReal.ofReal KE * ∫⁻ X, ENNReal.ofReal (c2 * I X) :=
        mul_le_mul' le_rfl (lintegral_mono fun X => ENNReal.ofReal_le_ofReal (hp X))
    _ = ENNReal.ofReal KE * (ENNReal.ofReal c2 * ENNReal.ofReal (∫ X, I X)) := by
        simp_rw [ENNReal.ofReal_mul hc2]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ofReal_integral_eq_lintegral_ofReal hIi (Eventually.of_forall hIn)]
    _ = _ := by
        rw [hX, ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_mul hKE0]
        congr 1; ring

/-- **Weighted `L²` bounds of all derivatives of the coordinates** by `X^{2K}_η`:
`∫ ⟨X⟩^{η+2n} ‖∇ⁿcᵢ(W)‖² ≲ ‖W‖²_{X^{2K}_η}`, `n ≤ 2K`. -/
theorem lintegral_bracket_iteratedFDeriv_wc_le_mp (Wt : SpatialWeight) (K : ℕ) (η ϖ : ℝ)
    (hϖ : 0 < ϖ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ W, IsMacroRegular η W → ∀ i, ∀ n ≤ 2 * K,
      ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
        ‖iteratedFDeriv ℝ n (Background.FMAux.wc W i) X‖ ^ 2) ≤
        ENNReal.ofReal (C * XnNorm Wt (2 * K) η ϖ W ^ 2) := by
  obtain ⟨CE, hCE0, hCE⟩ := lintegral_wc_En_le_mp Wt K η ϖ hϖ
  obtain ⟨cφ, Cφ, C1, hcφ, -, hφ⟩ := Background.SpAux.phi_bounds Wt
  set a : ℕ → ℝ := fun n => 3 ^ n * (cφ⁻¹) ^ (2 * n)
  set A : ℝ := ∑ n ∈ Finset.range (2 * K + 1), a n
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  have hA : ∀ n ≤ 2 * K, a n ≤ A := fun n hn =>
    Finset.single_le_sum (f := a) (fun j _ => ha0 j) (Finset.mem_range.2 (by omega))
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => ha0 j
  refine ⟨A * CE, mul_nonneg hA0 hCE0, fun W hW i n hn => ?_⟩
  set w := Background.FMAux.wc W i
  have hwc : ContDiff ℝ ∞ w := Background.FMAux.contDiff_wc hW.1 i
  have hp : ∀ X : Vel 3, bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n w X‖ ^ 2 ≤
      A * (bracket X ^ η * Background.FMAux.En Wt (2 * K) w X) := by
    intro X
    have hJ := bracket_pos X
    have hJη := Real.rpow_nonneg hJ.le η
    have h1 := Background.FMAux.norm_iteratedFDeriv_sq_le hwc n X
    have hcj : cφ * bracket X ≤ Wt.φ X := (hφ X).1
    have hjb : bracket X ^ (2 * n) ≤ (cφ⁻¹) ^ (2 * n) * Wt.φ X ^ (2 * n) := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ hJ.le ?_ _
      rw [inv_mul_eq_div, le_div_iff₀ hcφ]; linarith
    have hsum : Wt.φ X ^ (2 * n) * ∑ r : Fin n → Fin 3, PhaseSpace.dXL (List.ofFn r) w X ^ 2 ≤
        Background.FMAux.En Wt (2 * K) w X := by
      have e : Wt.φ X ^ (2 * n) * ∑ r : Fin n → Fin 3, PhaseSpace.dXL (List.ofFn r) w X ^ 2 =
          ∑ r : Fin n → Fin 3, (Wt.φ X ^ n * PhaseSpace.dXL (List.ofFn r) w X) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_pow, ← pow_mul, mul_comm n 2]
      rw [e]
      exact Finset.single_le_sum (f := fun j => ∑ r : Fin j → Fin 3,
        (Wt.φ X ^ j * PhaseSpace.dXL (List.ofFn r) w X) ^ 2)
        (fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
    have hS0 : 0 ≤ ∑ r : Fin n → Fin 3, PhaseSpace.dXL (List.ofFn r) w X ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE0 := Background.FMAux.En_nonneg Wt (2 * K) w X
    rw [bracket_rpow_add_two_mul]
    calc bracket X ^ η * bracket X ^ (2 * n) * ‖iteratedFDeriv ℝ n w X‖ ^ 2
        ≤ bracket X ^ η * ((cφ⁻¹) ^ (2 * n) * Wt.φ X ^ (2 * n)) *
          (3 ^ n * ∑ r : Fin n → Fin 3, PhaseSpace.dXL (List.ofFn r) w X ^ 2) := by
          have hφ2 : 0 ≤ Wt.φ X ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
          exact mul_le_mul (mul_le_mul_of_nonneg_left hjb hJη) h1 (sq_nonneg _)
            (mul_nonneg hJη (mul_nonneg (by positivity) hφ2))
      _ = bracket X ^ η * a n * (Wt.φ X ^ (2 * n) *
          ∑ r : Fin n → Fin 3, PhaseSpace.dXL (List.ofFn r) w X ^ 2) := by
          simp only [a]; ring
      _ ≤ bracket X ^ η * A * Background.FMAux.En Wt (2 * K) w X := by
          have hφ2 : 0 ≤ Wt.φ X ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hA n hn) hJη) hsum
            (mul_nonneg hφ2 hS0) (mul_nonneg hJη hA0)
      _ = _ := by ring
  have hmeas : Measurable fun X => ENNReal.ofReal (bracket X ^ η *
      Background.FMAux.En Wt (2 * K) w X) :=
    (((contDiff_bracket_rpow η).continuous.mul
      (Background.FMAux.continuous_En Wt _ hwc)).measurable).ennreal_ofReal
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n w X‖ ^ 2)
      ≤ ∫⁻ X, ENNReal.ofReal A * ENNReal.ofReal (bracket X ^ η *
          Background.FMAux.En Wt (2 * K) w X) := by
        refine lintegral_mono fun X => ?_
        rw [← ENNReal.ofReal_mul hA0]
        exact ENNReal.ofReal_le_ofReal (hp X)
    _ = ENNReal.ofReal A * ∫⁻ X, ENNReal.ofReal (bracket X ^ η *
          Background.FMAux.En Wt (2 * K) w X) := lintegral_const_mul _ hmeas
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (CE * XnNorm Wt (2 * K) η ϖ W ^ 2) := by
        gcongr; exact hCE W hW i
    _ = _ := by rw [← ENNReal.ofReal_mul hA0, mul_assoc]

/-- **Weighted `L²` bounds of all derivatives** by `X^{2K}_η`:
`∫ ⟨X⟩^{η+2n} ‖∇ⁿW‖² ≲ ‖W‖²_{X^{2K}_η}`, `n ≤ 2K`. -/
theorem lintegral_bracket_iteratedFDeriv_le_mp (Wt : SpatialWeight) (K : ℕ) (η ϖ : ℝ)
    (hϖ : 0 < ϖ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ W, IsMacroRegular η W → ∀ n ≤ 2 * K,
      ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n W X‖ ^ 2) ≤
        ENNReal.ofReal (C * XnNorm Wt (2 * K) η ϖ W ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := lintegral_bracket_iteratedFDeriv_wc_le_mp Wt K η ϖ hϖ
  refine ⟨5 * C, by positivity, fun W hW n hn => ?_⟩
  have hm : ∀ i, Measurable fun X => ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
      ‖iteratedFDeriv ℝ n (Background.FMAux.wc W i) X‖ ^ 2) := fun i =>
    (((contDiff_bracket_rpow _).continuous.mul
      (((Background.FMAux.contDiff_wc hW.1 i).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).norm.pow 2)).measurable).ennreal_ofReal
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n W X‖ ^ 2)
      ≤ ∫⁻ X, ∑ i, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
          ‖iteratedFDeriv ℝ n (Background.FMAux.wc W i) X‖ ^ 2) := by
        refine lintegral_mono fun X => ?_
        have hJ := Real.rpow_nonneg (bracket_pos X).le (η + 2 * (n : ℝ))
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hJ (sq_nonneg _),
          ← Finset.mul_sum]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hJ)
        have h := norm_iteratedFDeriv_sq_le_wc_mp hW.1 n X
        have : 0 ≤ ∑ i, ‖iteratedFDeriv ℝ n (Background.FMAux.wc W i) X‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
    _ = ∑ i, ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
          ‖iteratedFDeriv ℝ n (Background.FMAux.wc W i) X‖ ^ 2) :=
        lintegral_finsetSum _ fun i _ => hm i
    _ ≤ ∑ _i : Fin 5, ENNReal.ofReal (C * XnNorm Wt (2 * K) η ϖ W ^ 2) :=
        Finset.sum_le_sum fun i _ => hC W hW i n hn
    _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show ((5 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 5 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg (XnNorm Wt (2 * K) η ϖ W)]

/-! ### The local pointwise bound -/

/-- `‖∇ʲ(Dᵏ w(·)(e))(Y)‖ ≤ ‖∇^{j+k} w(Y)‖` for unit directions `e`. -/
theorem norm_iteratedFDeriv_iteratedFDeriv_apply_le_mp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {w : Vel 3 → F} (hw : ContDiff ℝ ∞ w) {k : ℕ} (e : Fin k → Vel 3)
    (he : ∀ i, ‖e i‖ ≤ 1) (j : ℕ) (Y : Vel 3) :
    ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ k w y e) Y‖ ≤
      ‖iteratedFDeriv ℝ (j + k) w Y‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [PDEResLib.iteratedFDeriv_iteratedFDeriv_apply (hw.contDiffAt.of_le (mod_cast le_top))]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hP : ∏ i, ‖Fin.append v e i‖ ≤ ∏ i, ‖v i‖ := by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => he i)
  exact mul_le_mul_of_nonneg_left hP (norm_nonneg _)

/-- **The scalar unit-cube bound**: if `⟨Y⟩^η ≥ c > 0` for `‖Y‖ ≤ R + 2` and
`∫ ⟨Y⟩^η ‖∇ʲu‖² ≤ A` for `j ≤ 3`, then `|u(X₀)| ≤ 8 √(A/c)` for `‖X₀‖ ≤ R`. -/
theorem abs_le_cube_mp {u : Vel 3 → ℝ} (hu : ContDiff ℝ ∞ u) {η R c A : ℝ} (hc : 0 < c)
    (hA : 0 ≤ A) (hcY : ∀ Y : Vel 3, ‖Y‖ ≤ R + 2 → c ≤ bracket Y ^ η)
    (hI : ∀ j ≤ 3, ∫⁻ Y, ENNReal.ofReal (bracket Y ^ η * ‖iteratedFDeriv ℝ j u Y‖ ^ 2) ≤
      ENNReal.ofReal A) {X₀ : Vel 3} (hX₀ : ‖X₀‖ ≤ R) : |u X₀| ≤ 8 * √(c⁻¹ * A) := by
  set L : (Fin 3 → ℝ) →L[ℝ] Vel 3 :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) ≃L[ℝ] Vel 3).toContinuousLinearMap
  have hL : ∀ y, L y = WithLp.toLp 2 y := fun y => by simp [L]
  set v : (Fin 3 → ℝ) → ℝ := fun y => u (L y)
  have hv : ContDiff ℝ ∞ v := hu.comp L.contDiff
  set z : Fin 3 → ℝ := WithLp.ofLp X₀
  have hz : L z = X₀ := by rw [hL]
  have key := PDEResLib.enorm_le_sum_setLIntegral_Icc_iteratedFDeriv hv z
  have hvol : (volume.restrict (Icc z (z + 1))) univ ≤ 1 := by
    rw [Measure.restrict_apply_univ, PDEResLib.volume_Icc_add_one]
  have hT : ∀ T : Finset (Fin 3), ∫⁻ y in Icc z (z + 1), ‖iteratedFDeriv ℝ T.card v y
      (fun k => Pi.single (T.equivFin.symm k : Fin 3) (1 : ℝ))‖ₑ ≤
      ENNReal.ofReal (√(c⁻¹ * A)) := by
    intro T
    refine (PDEResLib.lintegral_le_sqrt_lintegral_sq hvol
      (PDEResLib.contDiff_iteratedFDeriv_apply hv _ _).continuous.enorm.measurable.aemeasurable
      ).trans ?_
    set F : Vel 3 → ℝ≥0∞ := fun Y => ENNReal.ofReal (c⁻¹ *
      (bracket Y ^ η * ‖iteratedFDeriv ℝ T.card u Y‖ ^ 2))
    have hFm : Measurable F :=
      (continuous_const.mul ((contDiff_bracket_rpow η).continuous.mul
        ((hu.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2))).measurable
        |>.ennreal_ofReal
    have h1 : ∫⁻ y in Icc z (z + 1), ‖iteratedFDeriv ℝ T.card v y
        (fun k => Pi.single (T.equivFin.symm k : Fin 3) (1 : ℝ))‖ₑ ^ 2 ≤ ∫⁻ y, F (L y) := by
      refine (setLIntegral_mono' measurableSet_Icc fun y hy => ?_).trans
        (setLIntegral_le_lintegral _ _)
      have hY : ‖L y‖ ≤ R + 2 := by
        have h2 : ‖L y - X₀‖ ≤ 2 := by
          refine PhaseEmbedding.norm_sub_le_two fun i => ?_
          have h1 : z i ≤ y i := hy.1 i
          have h2 : y i ≤ z i + 1 := hy.2 i
          rw [hL]
          rw [abs_le]; constructor <;> simp [z] at h1 h2 ⊢ <;> linarith
        have := norm_sub_norm_le (L y) X₀
        linarith
      have hb : ‖iteratedFDeriv ℝ T.card v y
          (fun k => Pi.single (T.equivFin.symm k : Fin 3) (1 : ℝ))‖ ≤
          ‖iteratedFDeriv ℝ T.card u (L y)‖ := by
        rw [show v = u ∘ L from rfl, L.iteratedFDeriv_comp_right hu y (by exact_mod_cast le_top),
          ContinuousMultilinearMap.compContinuousLinearMap_apply]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
        rw [Finset.prod_eq_one fun k _ => by rw [hL]; simp, mul_one]
      have hcy := hcY _ hY
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hn := pow_le_pow_left₀ (norm_nonneg _) hb 2
      have hq : 1 ≤ c⁻¹ * bracket (L y) ^ η := by rw [le_inv_mul_iff₀ hc, mul_one]; exact hcy
      calc _ ≤ 1 * ‖iteratedFDeriv ℝ T.card u (L y)‖ ^ 2 := by linarith
        _ ≤ c⁻¹ * bracket (L y) ^ η * ‖iteratedFDeriv ℝ T.card u (L y)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hq (sq_nonneg _)
        _ = _ := by ring
    have h2 : ∫⁻ y, F (L y) = ∫⁻ Y, F Y := by
      have e : (fun y => F (L y)) = F ∘ WithLp.toLp 2 := funext fun y => by
        simp only [Function.comp_apply, hL]
      rw [e]
      exact (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hFm
    have h3 : ∫⁻ Y, F Y ≤ ENNReal.ofReal (c⁻¹ * A) := by
      simp_rw [F, ENNReal.ofReal_mul (inv_pos.2 hc).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact hI T.card (by simpa using Finset.card_le_univ T)
    calc (∫⁻ y in Icc z (z + 1), ‖iteratedFDeriv ℝ T.card v y
          (fun k => Pi.single (T.equivFin.symm k : Fin 3) (1 : ℝ))‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (c⁻¹ * A)) ^ (1 / 2 : ℝ) := by
          gcongr; exact (h1.trans h2.le).trans h3
      _ = ENNReal.ofReal (√(c⁻¹ * A)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
  have hsum : ‖v z‖ₑ ≤ ENNReal.ofReal (8 * √(c⁻¹ * A)) := by
    refine key.trans ?_
    calc ∑ T : Finset (Fin 3), ∫⁻ y in Icc z (z + 1), ‖iteratedFDeriv ℝ T.card v y
          (fun k => Pi.single (T.equivFin.symm k : Fin 3) (1 : ℝ))‖ₑ
        ≤ ∑ _T : Finset (Fin 3), ENNReal.ofReal (√(c⁻¹ * A)) := Finset.sum_le_sum fun T _ => hT T
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul]
          rw [show ((2 ^ 3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
  have hvz : v z = u X₀ := by simp only [v, hz]
  rw [hvz, ← ofReal_norm, Real.norm_eq_abs,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  exact hsum

/-- **Local pointwise bound of macro fields**: for `m + 3 ≤ 2K`, `ϖ > 0` and `R`,
`‖∇ᵐW(X)‖ ≤ C ‖W‖_{X^{2K}_η}` on `‖X‖ ≤ R`, for all macro-regular `W`. -/
theorem norm_iteratedFDeriv_le_XnNorm_mp (Wt : SpatialWeight) {K m : ℕ} (hm : m + 3 ≤ 2 * K)
    (η ϖ : ℝ) (hϖ : 0 < ϖ) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ W, IsMacroRegular η W →
      ∀ X : Vel 3, ‖X‖ ≤ R → ‖iteratedFDeriv ℝ m W X‖ ≤ C * XnNorm Wt (2 * K) η ϖ W := by
  obtain ⟨CI, hCI0, hCI⟩ := lintegral_bracket_iteratedFDeriv_wc_le_mp Wt K η ϖ hϖ
  obtain ⟨c, hc, hcY⟩ := exists_le_bracket_rpow (E := Vel 3) η (R + 2)
  refine ⟨5 * 3 ^ m * (8 * √(c⁻¹ * CI)), by positivity, fun W hW X hX => ?_⟩
  set N := XnNorm Wt (2 * K) η ϖ W
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  -- each coordinate, each basis word
  have hword : ∀ (i : Fin 5) (r : Fin m → Fin 3),
      |iteratedFDeriv ℝ m (Background.FMAux.wc W i) X
        (fun t => EuclideanSpace.single (r t) (1 : ℝ))| ≤ 8 * √(c⁻¹ * CI) * N := by
    intro i r
    set w := Background.FMAux.wc W i
    have hwc : ContDiff ℝ ∞ w := Background.FMAux.contDiff_wc hW.1 i
    set e : Fin m → Vel 3 := fun t => EuclideanSpace.single (r t) (1 : ℝ)
    have he : ∀ t, ‖e t‖ ≤ 1 := fun t => by simp [e]
    have hu : ContDiff ℝ ∞ (fun Y => iteratedFDeriv ℝ m w Y e) :=
      PDEResLib.contDiff_iteratedFDeriv_apply hwc m e
    have hb := abs_le_cube_mp hu hc (mul_nonneg hCI0 (sq_nonneg N)) hcY (X₀ := X) ?_ hX
    · calc |iteratedFDeriv ℝ m w X e| ≤ 8 * √(c⁻¹ * (CI * N ^ 2)) := hb
        _ = 8 * √(c⁻¹ * CI) * N := by
            rw [show c⁻¹ * (CI * N ^ 2) = c⁻¹ * CI * N ^ 2 by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq hN0]
            ring
    · intro j hj
      have hjm : j + m ≤ 2 * K := by omega
      refine le_trans (lintegral_mono fun Y => ?_) (hCI W hW i (j + m) hjm)
      refine ENNReal.ofReal_le_ofReal ?_
      have hJ := bracket_pos Y
      have h1 : bracket Y ^ η ≤ bracket Y ^ (η + 2 * ((j + m : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_bracket Y)
          (by linarith [show (0 : ℝ) ≤ ((j + m : ℕ) : ℝ) from Nat.cast_nonneg _])
      have h2 := norm_iteratedFDeriv_iteratedFDeriv_apply_le_mp hwc e he j Y
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      exact mul_le_mul h1 h3 (sq_nonneg _) (Real.rpow_nonneg hJ.le _)
  -- assemble
  have hcoord : ∀ i : Fin 5, ‖iteratedFDeriv ℝ m (Background.FMAux.wc W i) X‖ ≤
      3 ^ m * (8 * √(c⁻¹ * CI) * N) := by
    intro i
    refine (ContinuousMultilinearMap.norm_le_sum_norm_apply_single _).trans ?_
    calc ∑ r : Fin m → Fin 3, ‖iteratedFDeriv ℝ m (Background.FMAux.wc W i) X
          (fun t => EuclideanSpace.single (r t) (1 : ℝ))‖
        ≤ ∑ _r : Fin m → Fin 3, 8 * √(c⁻¹ * CI) * N :=
          Finset.sum_le_sum fun r _ => (Real.norm_eq_abs _).trans_le (hword i r)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have h1 := norm_iteratedFDeriv_sq_le_wc_mp hW.1 m X
  set B := 3 ^ m * (8 * √(c⁻¹ * CI) * N)
  have hB0 : 0 ≤ B := by positivity
  have h2 : ∑ i, ‖iteratedFDeriv ℝ m (Background.FMAux.wc W i) X‖ ^ 2 ≤ 5 * B ^ 2 := by
    calc ∑ i, ‖iteratedFDeriv ℝ m (Background.FMAux.wc W i) X‖ ^ 2
        ≤ ∑ _i : Fin 5, B ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = 5 * B ^ 2 := by simp
  have h3 : ‖iteratedFDeriv ℝ m W X‖ ^ 2 ≤ (5 * B) ^ 2 := by nlinarith
  have h4 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
  calc ‖iteratedFDeriv ℝ m W X‖ ≤ 5 * B := h4
    _ = _ := by simp only [B]; ring

end KineticTheory.Implosion
