import PDEResearchLib.KineticTheory.Implosion.Spaces.FMComparableAux

/-!
# The weighted elliptic estimate

`Background.WEAux`: the cutoff/weight method (cutoff `ζ(φ₁/R)`, weights
`χ^{2j} ⟨X⟩^η φ₁^{2j}`, integration by parts; no a priori finiteness) for
`‖φ₁^m ∇^m u‖_{L²(⟨X⟩^η)} ≲ Σ ‖φ₁^{2j} Δ^j u‖ + …` at general order (`WEAux.we_general`, also
used at odd order in `CrossTerms`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal Laplacian

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos bracket_rpow_eq contDiff_bracket_rpow norm_le_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

open FluidEquations.CompressibleEuler.Implosion (soundField velField)

/-! ### The weighted elliptic estimate (cutoff `ζ(φ₁/R)` and integration by parts) -/

namespace WEAux

open PhaseCalc

/-! #### The cutoff `ζ(φ₁/R)` and the weights `χ^{2j} ⟨X⟩^η φ₁^{2j}` -/

/-- `ζ = 1` on `(−∞, 1]`, `ζ = 0` on `[2, ∞)`. -/
def zeta (t : ℝ) : ℝ := Real.smoothTransition (2 - t)

/-- `zeta` is smooth. -/
theorem contDiff_zeta : ContDiff ℝ ∞ zeta :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- `zeta t` is nonnegative. -/
theorem zeta_nonneg (t : ℝ) : 0 ≤ zeta t := Real.smoothTransition.nonneg _
/-- `zeta t` is bounded above by `1`. -/
theorem zeta_le_one (t : ℝ) : zeta t ≤ 1 := Real.smoothTransition.le_one _
/-- If `t ≤ 1`, then `zeta t` equals one. -/
theorem zeta_of_le_one {t : ℝ} (h : t ≤ 1) : zeta t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
/-- `zeta` is antitone. -/
theorem zeta_antitone : Antitone zeta := fun a b h =>
  Real.smoothTransition.monotone (by linarith)

/-- If `2 < t`, then the derivative of `zeta` at `t` vanishes. -/
theorem deriv_zeta_eq_zero {t : ℝ} (ht : 2 < t) : deriv zeta t = 0 := by
  have h : zeta =ᶠ[nhds t] fun _ => 0 := by
    filter_upwards [lt_mem_nhds ht] with x hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [h.deriv_eq]; simp

/-- There exists `M : ℝ` such that `M` is nonnegative and for every `t`, the absolute value of
`deriv zeta t` is bounded above by `M`. -/
theorem deriv_zeta_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv zeta t| ≤ M := by
  have hc : Continuous (deriv zeta) := contDiff_zeta.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 3
  · exact (Real.norm_eq_abs _ ▸ hM t ht).trans (le_max_left _ _)
  · rcases not_and_or.1 ht with h | h
    · have h1 : zeta =ᶠ[nhds t] fun _ => 1 := by
        filter_upwards [gt_mem_nhds (show t < 0 by linarith)] with x hx
        exact zeta_of_le_one (by linarith)
      rw [h1.deriv_eq]; simp
    · rw [deriv_zeta_eq_zero (by linarith)]; simp

variable (Wt : SpatialWeight)

/-- The cutoff `χ_R = ζ(φ₁/R)`. -/
def cut (R : ℝ) (X : Vel 3) : ℝ := zeta (Wt.φ X / R)

/-- `cut Wt R` is smooth. -/
theorem contDiff_cut (R : ℝ) : ContDiff ℝ ∞ (cut Wt R) :=
  contDiff_zeta.comp (Wt.contDiff.div_const R)

/-- `cut Wt R X` is nonnegative. -/
theorem cut_nonneg (R : ℝ) (X : Vel 3) : 0 ≤ cut Wt R X := zeta_nonneg _
/-- `cut Wt R X` is bounded above by `1`. -/
theorem cut_le_one (R : ℝ) (X : Vel 3) : cut Wt R X ≤ 1 := zeta_le_one _

/-- `dX v (cut Wt R) X` equals `deriv zeta (Wt.φ X / R) * (fderiv ℝ Wt.φ X v / R)`. -/
theorem dX_cut (R : ℝ) (X v : Vel 3) :
    dX v (cut Wt R) X = deriv zeta (Wt.φ X / R) * (fderiv ℝ Wt.φ X v / R) := by
  have hφ : HasFDerivAt Wt.φ (fderiv ℝ Wt.φ X) X :=
    (Wt.contDiff.differentiable (by simp) X).hasFDerivAt
  have hz : HasDerivAt zeta (deriv zeta (Wt.φ X / R)) (Wt.φ X / R) :=
    (contDiff_zeta.differentiable (by simp) _).hasDerivAt
  have hφ' : HasFDerivAt (fun X => Wt.φ X / R) (R⁻¹ • fderiv ℝ Wt.φ X) X := by
    simpa [div_eq_mul_inv] using hφ.mul_const R⁻¹
  have h := hz.comp_hasFDerivAt X hφ'
  show fderiv ℝ (cut Wt R) X v = _
  rw [show cut Wt R = zeta ∘ fun X => Wt.φ X / R from rfl, h.fderiv]
  simp [div_eq_mul_inv]; left; ring

/-- `|∂_v χ_R| ≲ φ₁⁻¹` for `‖v‖ ≤ 1`, uniformly in `R > 0`. -/
theorem abs_dX_cut_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ X v : Vel 3, ‖v‖ ≤ 1 →
    |dX v (cut Wt R) X| ≤ C / Wt.φ X := by
  obtain ⟨M, hM0, hM⟩ := deriv_zeta_bound
  obtain ⟨c, C, C1, hc, hC1, hφ⟩ := SpAux.phi_bounds Wt
  refine ⟨2 * M * C1, by positivity, fun R hR X v hv => ?_⟩
  have hφX : 0 < Wt.φ X := lt_of_lt_of_le (mul_pos hc (bracket_pos X)) (hφ X).1
  rw [dX_cut]
  by_cases h2 : 2 < Wt.φ X / R
  · rw [deriv_zeta_eq_zero h2]; simp; positivity
  · replace h2 := not_lt.1 h2
    have hφR : Wt.φ X ≤ 2 * R := by rwa [div_le_iff₀ hR] at h2
    have hd : |fderiv ℝ Wt.φ X v| ≤ C1 :=
      ((fderiv ℝ Wt.φ X).le_opNorm v).trans ((mul_le_mul (hφ X).2.2 hv (norm_nonneg _)
        hC1).trans (by simp))
    rw [abs_mul, abs_div, abs_of_pos hR, le_div_iff₀ hφX]
    calc |deriv zeta (Wt.φ X / R)| * (|fderiv ℝ Wt.φ X v| / R) * Wt.φ X
        ≤ M * (C1 / R) * (2 * R) := by gcongr; exact hM _
      _ = 2 * M * C1 := by field_simp

end WEAux

namespace WEAux

open PhaseCalc

/-- The unit vector in the indicated coordinate direction. -/
local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

/-- `Σ_{|r| = j} |∂^r u|²` (coordinate derivatives). -/
def G (j : ℕ) (u : Vel 3 → ℝ) (X : Vel 3) : ℝ := ∑ r : Fin j → Fin 3, dXL (List.ofFn r) u X ^ 2

/-- `G j u X` is nonnegative. -/
theorem G_nonneg (j : ℕ) (u : Vel 3 → ℝ) (X : Vel 3) : 0 ≤ G j u X :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A sum over coordinate tuples of length `j + 1` splits into a sum over the first coordinate and
the remaining `j` coordinates. -/
theorem sum_tuple_succ {M : Type*} [AddCommMonoid M] (j : ℕ) (F : List (Fin 3) → M) :
    ∑ r : Fin (j + 1) → Fin 3, F (List.ofFn r) =
      ∑ i : Fin 3, ∑ r : Fin j → Fin 3, F (i :: List.ofFn r) := by
  rw [← (Fin.consEquiv fun _ : Fin (j + 1) => Fin 3).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

/-- Expand the derivative energy of order `j + 1` as a sum of squared coordinate derivatives of
the order-`j` derivatives. -/
theorem G_succ (j : ℕ) (u : Vel 3 → ℝ) (X : Vel 3) :
    G (j + 1) u X = ∑ r : Fin j → Fin 3, ∑ i : Fin 3, dX (ê i) (dXL (List.ofFn r) u) X ^ 2 := by
  have h := sum_tuple_succ j (fun l => dXL l u X ^ 2)
  unfold G; rw [h, Finset.sum_comm]; rfl

/-- The diagonal second derivatives are part of `G (j + 2)`. -/
theorem sum_diag_le (j : ℕ) {u : Vel 3 → ℝ} (X : Vel 3) :
    ∑ r : Fin j → Fin 3, ∑ i : Fin 3, dX (ê i) (dX (ê i) (dXL (List.ofFn r) u)) X ^ 2 ≤
      G (j + 2) u X := by
  have h := sum_tuple_succ (j + 1) (fun l => dXL l u X ^ 2)
  unfold G
  rw [h]
  calc ∑ r : Fin j → Fin 3, ∑ i : Fin 3, dX (ê i) (dX (ê i) (dXL (List.ofFn r) u)) X ^ 2
      = ∑ i : Fin 3, ∑ r : Fin j → Fin 3, dXL (i :: i :: List.ofFn r) u X ^ 2 := by
        rw [Finset.sum_comm]; rfl
    _ ≤ ∑ i : Fin 3, ∑ r : Fin (j + 1) → Fin 3, dXL (i :: List.ofFn r) u X ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h2 := sum_tuple_succ j (fun l => dXL (i :: l) u X ^ 2)
        rw [h2]
        exact Finset.single_le_sum (f := fun i' => ∑ r : Fin j → Fin 3,
          dXL (i :: i' :: List.ofFn r) u X ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end WEAux

namespace WEAux

open PhaseCalc

/-- The unit vector in the indicated coordinate direction. -/
local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

/-- If `f` is smooth, then `Δ f` is given pointwise by `fun X => ∑ c : Fin 3, dX (ê c) (dX (ê c)
f) X`. -/
theorem lap_eq_sum_dX {f : Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    Δ f = fun X => ∑ c : Fin 3, dX (ê c) (dX (ê c) f) X := by
  rw [LapAux.laplacian_eq_sum]
  funext X
  refine Finset.sum_congr rfl fun c _ => ?_
  have hD : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  show _ = fderiv ℝ (fun Y => fderiv ℝ f Y (ê c)) X (ê c)
  rw [fderiv_clm_apply (hD X) (differentiableAt_const _)]
  simp

/-- If `f` is smooth and `g` is smooth, then `dX v (fun X => f X + g X)` is given pointwise by
`fun X => dX v f X + dX v g X`. -/
theorem dX_add {f g : Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : Vel 3) :
    dX v (fun X => f X + g X) = fun X => dX v f X + dX v g X := by
  funext X
  show fderiv ℝ (fun X => f X + g X) X v = _
  rw [fderiv_fun_add (hf.differentiable (by simp) X) (hg.differentiable (by simp) X)]
  rfl

/-- If `f` is smooth and `g` is smooth, then `dXL l (fun X => f X + g X)` is given pointwise by
`fun X => dXL l f X + dXL l g X`. -/
theorem dXL_add {f g : Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (l : List (Fin 3)) : dXL l (fun X => f X + g X) = fun X => dXL l f X + dXL l g X := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show dX (ê a) (dXL l fun X => f X + g X) = _
    rw [ih, dX_add (contDiff_dXL hf l) (contDiff_dXL hg l)]
    rfl

/-- If `∀ i, ContDiff ℝ ∞ (f i)`, then `dXL l (fun X => ∑ i ∈ S, f i X)` is given pointwise by
`fun X => ∑ i ∈ S, dXL l (f i) X`. -/
theorem dXL_finsum {ι : Type*} (S : Finset ι) {f : ι → Vel 3 → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (l : List (Fin 3)) :
    dXL l (fun X => ∑ i ∈ S, f i X) = fun X => ∑ i ∈ S, dXL l (f i) X := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∀ l : List (Fin 3), dXL l (fun _ : Vel 3 => (0 : ℝ)) = fun _ => 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => show dX (ê a) (dXL l _) = _; rw [ih]; funext X; simp [dX]
    simpa using h0 l
  | insert b S hb ihS =>
    simp_rw [Finset.sum_insert hb]
    rw [dXL_add (hf b) (ContDiff.sum fun i _ => hf i), ihS]

/-- `∂^l Δf = Σ_c ∂_c∂_c ∂^l f`. -/
theorem dXL_lap {f : Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f) (l : List (Fin 3)) (X : Vel 3) :
    dXL l (Δ f) X = ∑ c : Fin 3, dX (ê c) (dX (ê c) (dXL l f)) X := by
  rw [lap_eq_sum_dX hf, dXL_finsum _ (fun c => contDiff_dX (contDiff_dX hf _) _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : dXL l (dX (ê c) (dX (ê c) f)) = dXL (l ++ [c, c]) f := by
    simp only [dXL, List.foldr_append]; rfl
  rw [e]
  exact dXL_perm hf List.perm_append_comm X

/-- If `f` is smooth, then `G L (Δ f) X` is bounded above by `3 * G (L + 2) f X`. -/
theorem G_lap_le {f : Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f) (L : ℕ) (X : Vel 3) :
    G L (Δ f) X ≤ 3 * G (L + 2) f X := by
  unfold G
  simp_rw [dXL_lap hf]
  calc ∑ r : Fin L → Fin 3, (∑ c : Fin 3, dX (ê c) (dX (ê c) (dXL (List.ofFn r) f)) X) ^ 2
      ≤ ∑ r : Fin L → Fin 3, 3 * ∑ c : Fin 3, dX (ê c) (dX (ê c) (dXL (List.ofFn r) f)) X ^ 2 :=
        Finset.sum_le_sum fun r _ => by
          have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
            (f := fun c => dX (ê c) (dX (ê c) (dXL (List.ofFn r) f)) X)
          simpa using this
    _ = 3 * ∑ r : Fin L → Fin 3, ∑ c : Fin 3, dX (ê c) (dX (ê c) (dXL (List.ofFn r) f)) X ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by gcongr; exact sum_diag_le L X

/-- If `u` is smooth, then `G L (lapIter m u) X` is bounded above by `3 ^ m * G (L + 2 * m) u X`.
-/
theorem G_lapIter_le {u : Vel 3 → ℝ} (hu : ContDiff ℝ ∞ u) (m L : ℕ) (X : Vel 3) :
    G L (lapIter m u) X ≤ 3 ^ m * G (L + 2 * m) u X := by
  induction m generalizing L with
  | zero => simp [lapIter]
  | succ m ih =>
    rw [LapAux.lapIter_succ]
    refine (G_lap_le (LapAux.contDiff_lapIter hu m) L X).trans ?_
    have := ih (L + 2)
    rw [show L + 2 + 2 * m = L + 2 * (m + 1) by ring] at this
    calc 3 * G (L + 2) (lapIter m u) X ≤ 3 * (3 ^ m * G (L + 2 * (m + 1)) u X) := by gcongr
      _ = _ := by ring

end WEAux

namespace WEAux

open PhaseCalc

/-- The unit vector in the indicated coordinate direction. -/
local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

/-- If `f` is smooth and `g` is smooth, then `dX v (fun X => f X * g X) X` equals `dX v f X * g X
+ f X * dX v g X`. -/
theorem dX_mul {f g : Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v X : Vel 3) :
    dX v (fun X => f X * g X) X = dX v f X * g X + f X * dX v g X := by
  show fderiv ℝ (fun X => f X * g X) X v = _
  rw [fderiv_fun_mul (hf.differentiable (by simp) X) (hg.differentiable (by simp) X)]
  simp [dX]; ring

/-- If `f` is smooth, then `dX v (fun X => f X ^ n) X` equals `n * f X ^ (n - 1) * dX v f X`. -/
theorem dX_pow {f : Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (v X : Vel 3) :
    dX v (fun X => f X ^ n) X = n * f X ^ (n - 1) * dX v f X := by
  show fderiv ℝ (fun X => f X ^ n) X v = _
  rw [fderiv_fun_pow n (hf.differentiable (by simp) X)]
  simp [dX]

/-- If `‖v‖ ≤ 1`, then the absolute value of `dX v (fun X => bracket X ^ η) X` is bounded above by
`|η| * bracket X ^ (η - 1)`. -/
theorem abs_dX_bracket_rpow_le (η : ℝ) (X : Vel 3) {v : Vel 3} (hv : ‖v‖ ≤ 1) :
    |dX v (fun X => bracket X ^ η) X| ≤ |η| * bracket X ^ (η - 1) := by
  have hpos : 0 < 1 + ‖X‖ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun X : Vel 3 => 1 + ‖X‖ ^ 2)
      (2 • (innerSL ℝ X).comp (ContinuousLinearMap.id ℝ (Vel 3))) X :=
    ((hasFDerivAt_id X).norm_sq).const_add 1
  have h2 := h1.rpow_const (p := η / 2) (Or.inl hpos.ne')
  have e : (fun X : Vel 3 => bracket X ^ η) = fun X => (1 + ‖X‖ ^ 2) ^ (η / 2) :=
    funext fun X => bracket_rpow_eq X η
  show |fderiv ℝ (fun X => bracket X ^ η) X v| ≤ _
  rw [e, h2.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul]
  have hin : |⟪X, v⟫| ≤ ‖X‖ := (abs_real_inner_le_norm X v).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hX : ‖X‖ ≤ (1 + ‖X‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact norm_le_bracket X
  have hr : (1 + ‖X‖ ^ 2) ^ (η / 2 - 1) * (1 + ‖X‖ ^ 2) ^ (1 / 2 : ℝ) = bracket X ^ (η - 1) := by
    rw [← Real.rpow_add hpos, bracket_rpow_eq]; congr 1; ring
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  calc |η / 2| * (1 + ‖X‖ ^ 2) ^ (η / 2 - 1) * (|((2 : ℕ) : ℝ)| * |⟪X, v⟫|)
      ≤ |η / 2| * (1 + ‖X‖ ^ 2) ^ (η / 2 - 1) * (2 * (1 + ‖X‖ ^ 2) ^ (1 / 2 : ℝ)) := by
        gcongr
        · simp
        · exact hin.trans hX
    _ = |η| * bracket X ^ (η - 1) := by
        rw [← hr, abs_div]; norm_num; ring

variable (Wt : SpatialWeight)

/-- The weights `ψⱼ = χ_R^{2j} ⟨X⟩^η φ₁^{2j}`. -/
def wgt (η R : ℝ) (j : ℕ) (X : Vel 3) : ℝ :=
  cut Wt R X ^ (2 * j) * bracket X ^ η * Wt.φ X ^ (2 * j)

/-- `wgt Wt η R j` is smooth. -/
theorem contDiff_wgt (η R : ℝ) (j : ℕ) : ContDiff ℝ ∞ (wgt Wt η R j) :=
  (((contDiff_cut Wt R).pow _).mul (contDiff_bracket_rpow η)).mul (Wt.contDiff.pow _)

/-- `Wt.φ X` is positive. -/
theorem phi_pos (X : Vel 3) : 0 < Wt.φ X := by
  obtain ⟨c, C, hc, h⟩ := Wt.comparable
  exact lt_of_lt_of_le (mul_pos hc (bracket_pos X)) (h X).1

/-- `wgt Wt η R j X` is nonnegative. -/
theorem wgt_nonneg (η R : ℝ) (j : ℕ) (X : Vel 3) : 0 ≤ wgt Wt η R j X := by
  have := cut_nonneg Wt R X; have := phi_pos Wt X; have := bracket_pos X
  unfold wgt; positivity

/-- `wgt Wt η R 0 X` equals `bracket X ^ η`. -/
theorem wgt_zero (η R : ℝ) (X : Vel 3) : wgt Wt η R 0 X = bracket X ^ η := by simp [wgt]

/-- `wgt Wt η R (j + 1) X ^ 2` equals `wgt Wt η R j X * wgt Wt η R (j + 2) X`. -/
theorem wgt_sq (η R : ℝ) (j : ℕ) (X : Vel 3) :
    wgt Wt η R (j + 1) X ^ 2 = wgt Wt η R j X * wgt Wt η R (j + 2) X := by
  unfold wgt; ring

/-- The geometric mean of consecutive weights. -/
def gm (η R : ℝ) (j : ℕ) (X : Vel 3) : ℝ :=
  cut Wt R X ^ (2 * j + 1) * bracket X ^ η * Wt.φ X ^ (2 * j + 1)

/-- `gm Wt η R j X` is nonnegative. -/
theorem gm_nonneg (η R : ℝ) (j : ℕ) (X : Vel 3) : 0 ≤ gm Wt η R j X := by
  have := cut_nonneg Wt R X; have := phi_pos Wt X; have := bracket_pos X
  unfold gm; positivity

/-- `gm Wt η R j X ^ 2` equals `wgt Wt η R j X * wgt Wt η R (j + 1) X`. -/
theorem gm_sq (η R : ℝ) (j : ℕ) (X : Vel 3) :
    gm Wt η R j X ^ 2 = wgt Wt η R j X * wgt Wt η R (j + 1) X := by
  unfold gm wgt; ring

/-- If `0 < R`, then `cut Wt R` has compact support. -/
theorem hasCompactSupport_cut {R : ℝ} (hR : 0 < R) : HasCompactSupport (cut Wt R) := by
  obtain ⟨c, C, hc, h⟩ := Wt.comparable
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vel 3) (2 * R / c)) fun X hX => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hX
  have h1 : 2 * R < c * ‖X‖ := by rwa [div_lt_iff₀' hc] at hX
  have h2 : c * ‖X‖ ≤ Wt.φ X :=
    (mul_le_mul_of_nonneg_left (norm_le_bracket X) hc.le).trans (h X).1
  exact Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, le_div_iff₀ hR]; linarith)

/-- If `0 < R`, then `wgt Wt η R (j + 1)` has compact support. -/
theorem hasCompactSupport_wgt (η : ℝ) {R : ℝ} (hR : 0 < R) (j : ℕ) :
    HasCompactSupport (wgt Wt η R (j + 1)) := by
  have h : HasCompactSupport (fun X => cut Wt R X ^ (2 * (j + 1))) := by
    have e : (fun X => cut Wt R X ^ (2 * (j + 1))) =
        fun X => cut Wt R X * cut Wt R X ^ (2 * j + 1) := funext fun X => by ring
    rw [e]; exact (hasCompactSupport_cut Wt hR).mul_right
  exact (h.mul_right).mul_right

/-- `|∂_c ψ_{j+1}| ≲ √(ψⱼ ψ_{j+1})`, uniformly in `R`. -/
theorem abs_dX_wgt_le (η : ℝ) (j : ℕ) : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ R : ℝ, 0 < R → ∀ X (c : Fin 3),
    |dX (ê c) (wgt Wt η R (j + 1)) X| ≤ Cw * gm Wt η R j X := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := abs_dX_cut_le Wt
  obtain ⟨c0, C0, C1, hc0, hC1, hφ⟩ := SpAux.phi_bounds Wt
  have hC00 : 0 ≤ C0 := by
    have h := (hφ 0).2.1
    have := phi_pos Wt 0
    have := bracket_pos (0 : Vel 3)
    by_contra hneg; push Not at hneg; nlinarith
  refine ⟨2 * (j + 1) * Cχ + |η| * C0 + 2 * (j + 1) * C1, by positivity,
    fun R hR X c => ?_⟩
  have hv : ‖(ê c)‖ ≤ 1 := by simp
  have hcut := contDiff_cut Wt R
  have hJη := contDiff_bracket_rpow (E := Vel 3) η
  have hφc := Wt.contDiff
  have hχ0 : 0 ≤ cut Wt R X := cut_nonneg Wt R X
  have hχ1 : cut Wt R X ≤ 1 := cut_le_one Wt R X
  have hP : 0 < Wt.φ X := phi_pos Wt X
  have hJ : 0 < bracket X := bracket_pos X
  have hJη0 : 0 < bracket X ^ η := Real.rpow_pos_of_pos hJ η
  set A := cut Wt R X ^ (2 * j + 1) * bracket X ^ η * Wt.φ X ^ (2 * j + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  have e : dX (ê c) (wgt Wt η R (j + 1)) X =
      (2 * (j + 1) * A * Wt.φ X) * dX (ê c) (cut Wt R) X +
      (cut Wt R X ^ (2 * (j + 1)) * Wt.φ X ^ (2 * (j + 1))) *
        dX (ê c) (fun X => bracket X ^ η) X +
      (2 * (j + 1) * cut Wt R X * A) * dX (ê c) Wt.φ X := by
    have h1 := dX_mul ((hcut.pow (2 * (j + 1))).mul hJη) (hφc.pow (2 * (j + 1))) (ê c) X
    have h2 := dX_mul (hcut.pow (2 * (j + 1))) hJη (ê c) X
    have h3 := dX_pow hcut (2 * (j + 1)) (ê c) X
    have h4 := dX_pow hφc (2 * (j + 1)) (ê c) X
    unfold wgt
    rw [h1, h2, h3, h4, hA, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    push_cast; ring
  have e1 : |dX (ê c) (cut Wt R) X| ≤ Cχ / Wt.φ X := hCχ R hR X _ hv
  have e2 : |dX (ê c) (fun X => bracket X ^ η) X| ≤ |η| * bracket X ^ (η - 1) :=
    abs_dX_bracket_rpow_le η X hv
  have e3 : |dX (ê c) Wt.φ X| ≤ C1 :=
    ((fderiv ℝ Wt.φ X).le_opNorm _).trans ((mul_le_mul (hφ X).2.2 hv (norm_nonneg _) hC1).trans
      (by simp))
  have hJm : bracket X ^ (η - 1) ≤ bracket X ^ η * C0 / Wt.φ X := by
    rw [Real.rpow_sub_one hJ.ne', div_le_div_iff₀ hJ hP]
    have : Wt.φ X ≤ C0 * bracket X := (hφ X).2.1
    nlinarith
  have t1 : |(2 * (j + 1) * A * Wt.φ X) * dX (ê c) (cut Wt R) X| ≤
      2 * (j + 1) * Cχ * A := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc 2 * (j + 1) * A * Wt.φ X * |dX (ê c) (cut Wt R) X|
        ≤ 2 * (j + 1) * A * Wt.φ X * (Cχ / Wt.φ X) := by gcongr
      _ = _ := by field_simp
  have t2 : |(cut Wt R X ^ (2 * (j + 1)) * Wt.φ X ^ (2 * (j + 1))) *
      dX (ê c) (fun X => bracket X ^ η) X| ≤ |η| * C0 * A := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hχp : cut Wt R X ^ (2 * (j + 1)) ≤ cut Wt R X ^ (2 * j + 1) :=
      pow_le_pow_of_le_one hχ0 hχ1 (by omega)
    calc cut Wt R X ^ (2 * (j + 1)) * Wt.φ X ^ (2 * (j + 1)) *
          |dX (ê c) (fun X => bracket X ^ η) X|
        ≤ cut Wt R X ^ (2 * j + 1) * Wt.φ X ^ (2 * (j + 1)) *
          (|η| * (bracket X ^ η * C0 / Wt.φ X)) := by
          gcongr
          exact e2.trans (mul_le_mul_of_nonneg_left hJm (abs_nonneg _))
      _ = _ := by
          rw [hA, show 2 * (j + 1) = (2 * j + 1) + 1 by ring, pow_succ]
          field_simp
          ring
  have t3 : |(2 * (j + 1) * cut Wt R X * A) * dX (ê c) Wt.φ X| ≤ 2 * (j + 1) * C1 * A := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc 2 * (j + 1) * cut Wt R X * A * |dX (ê c) Wt.φ X| ≤ 2 * (j + 1) * 1 * A * C1 := by
          gcongr
      _ = _ := by ring
  rw [e]
  unfold gm
  rw [← hA]
  calc _ ≤ _ := abs_add_three _ _ _
    _ ≤ _ := add_le_add_three t1 t2 t3
    _ = _ := by ring

end WEAux

namespace WEAux

open PhaseCalc

/-- The unit vector in the indicated coordinate direction. -/
local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

/-- Integration by parts on `ℝ³` with a compactly supported factor. -/
theorem ibp {f g : Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) (v : Vel 3) :
    ∫ X, f X * dX v g X = -∫ X, dX v f X * g X := by
  have hfc : Continuous f := hf.continuous
  have hgc : Continuous g := hg.continuous
  have hdf : Continuous (dX v f) := (contDiff_dX hf v).continuous
  have hdg : Continuous (dX v g) := (contDiff_dX hg v).continuous
  have hcd : HasCompactSupport (dX v f) := by
    have h := hc.fderiv (𝕜 := ℝ)
    exact h.comp_left (g := fun L : Vel 3 →L[ℝ] ℝ => L v) (by simp)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    ((hdf.mul hgc).integrable_of_hasCompactSupport hcd.mul_right)
    ((hfc.mul hdg).integrable_of_hasCompactSupport hc.mul_right)
    ((hfc.mul hgc).integrable_of_hasCompactSupport hc.mul_right)
    (fun X _ => hf.differentiable (by simp) X) (fun X _ => hg.differentiable (by simp) X)

/-- Weighted AM–GM: `A|x||y| ≤ (δPx² + δ⁻¹Qy²)/2` when `A² = PQ`. -/
theorem amgm {A P Q x y δ : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hsq : A ^ 2 = P * Q)
    (hδ : 0 < δ) : A * |x| * |y| ≤ (δ * P * x ^ 2 + δ⁻¹ * Q * y ^ 2) / 2 := by
  have hR : 0 ≤ δ * P * x ^ 2 + δ⁻¹ * Q * y ^ 2 := by positivity
  have hdd : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
  have key : (2 * (A * |x| * |y|)) ^ 2 ≤ (δ * P * x ^ 2 + δ⁻¹ * Q * y ^ 2) ^ 2 := by
    have e : (2 * (A * |x| * |y|)) ^ 2 = 4 * (P * Q) * x ^ 2 * y ^ 2 := by
      rw [← hsq, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
    rw [e]
    have := sq_nonneg (δ * P * x ^ 2 - δ⁻¹ * Q * y ^ 2)
    have e2 : (δ * P * x ^ 2 + δ⁻¹ * Q * y ^ 2) ^ 2 =
        (δ * P * x ^ 2 - δ⁻¹ * Q * y ^ 2) ^ 2 + 4 * (δ * δ⁻¹) * (P * Q) * x ^ 2 * y ^ 2 := by ring
    rw [e2, hdd]; linarith
  have h2 := (pow_le_pow_iff_left₀ (by positivity) hR two_ne_zero).1 key
  linarith

/-- Absorption in `ℝ≥0∞`. -/
theorem absorb {x y : ℝ≥0∞} (hx : x < ⊤) (h : x ≤ ENNReal.ofReal (1 / 2) * x + y) :
    x ≤ 2 * y := by
  by_cases hy : y = ⊤
  · simp [hy]
  have hx' := hx.ne
  have h' : x.toReal ≤ 1 / 2 * x.toReal + y.toReal := by
    have := ENNReal.toReal_mono (by finiteness) h
    rwa [ENNReal.toReal_add (by finiteness) hy, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)] at this
  have : x.toReal ≤ 2 * y.toReal := by linarith
  rw [← ENNReal.ofReal_toReal hx', ← ENNReal.ofReal_toReal hy, show (2 : ℝ≥0∞) =
    ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal this

end WEAux

namespace WEAux

open PhaseCalc

/-- The unit vector in the indicated coordinate direction. -/
local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

variable (Wt : SpatialWeight)

/-- `aⱼ = ∫ ψⱼ |∇ʲu|²`. -/
def aI (η R : ℝ) (j : ℕ) (u : Vel 3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (wgt Wt η R j X * G j u X)

/-- If `u` is smooth, then `G j u` is continuous. -/
theorem continuous_G {u : Vel 3 → ℝ} (hu : ContDiff ℝ ∞ u) (j : ℕ) : Continuous (G j u) :=
  continuous_finsetSum _ fun _ _ => ((contDiff_dXL hu _).continuous.pow 2)

/-- If `0 < R` and `u` is smooth, then `aI Wt η R (j + 1) u` is finite. -/
theorem aI_lt_top (η : ℝ) {R : ℝ} (hR : 0 < R) (j : ℕ) {u : Vel 3 → ℝ}
    (hu : ContDiff ℝ ∞ u) : aI Wt η R (j + 1) u < ⊤ := by
  have hc : Continuous (fun X => wgt Wt η R (j + 1) X * G (j + 1) u X) :=
    (contDiff_wgt Wt η R _).continuous.mul (continuous_G hu _)
  have hi := hc.integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_wgt Wt η hR j).mul_right
  rw [aI, ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun X =>
    mul_nonneg (wgt_nonneg Wt η R _ X) (G_nonneg _ _ X))]
  exact ENNReal.ofReal_lt_top

/-- The integration by parts behind (I): `∫ ψ_{j+1}|∇^{j+1}u|² = −∫ F`. -/
theorem id_I (η : ℝ) {R : ℝ} (hR : 0 < R) (j : ℕ) {u : Vel 3 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∫ X, wgt Wt η R (j + 1) X * G (j + 1) u X =
      -∫ X, ∑ r : Fin j → Fin 3, ∑ i : Fin 3,
        (dX (ê i) (wgt Wt η R (j + 1)) X * dX (ê i) (dXL (List.ofFn r) u) X +
          wgt Wt η R (j + 1) X * dX (ê i) (dX (ê i) (dXL (List.ofFn r) u)) X) *
            dXL (List.ofFn r) u X := by
  set ψ := wgt Wt η R (j + 1)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_wgt Wt η R _
  have hψc : HasCompactSupport ψ := hasCompactSupport_wgt Wt η hR j
  have hv : ∀ r : Fin j → Fin 3, ContDiff ℝ ∞ (dXL (List.ofFn r) u) :=
    fun r => contDiff_dXL hu _
  have hf : ∀ (r : Fin j → Fin 3) (i : Fin 3),
      ContDiff ℝ ∞ (fun X => ψ X * dX (ê i) (dXL (List.ofFn r) u) X) :=
    fun r i => hψ.mul (contDiff_dX (hv r) _)
  have hfc : ∀ (r : Fin j → Fin 3) (i : Fin 3),
      HasCompactSupport (fun X => ψ X * dX (ê i) (dXL (List.ofFn r) u) X) :=
    fun r i => hψc.mul_right
  have hint1 : ∀ (r : Fin j → Fin 3) (i : Fin 3), Integrable (fun X =>
      ψ X * dX (ê i) (dXL (List.ofFn r) u) X * dX (ê i) (dXL (List.ofFn r) u) X) :=
    fun r i => ((hf r i).continuous.mul
      (contDiff_dX (hv r) _).continuous).integrable_of_hasCompactSupport (hfc r i).mul_right
  have hint2 : ∀ (r : Fin j → Fin 3) (i : Fin 3), Integrable (fun X =>
      (dX (ê i) ψ X * dX (ê i) (dXL (List.ofFn r) u) X +
        ψ X * dX (ê i) (dX (ê i) (dXL (List.ofFn r) u)) X) * dXL (List.ofFn r) u X) := by
    intro r i
    have hc : Continuous (fun X => (dX (ê i) ψ X * dX (ê i) (dXL (List.ofFn r) u) X +
        ψ X * dX (ê i) (dX (ê i) (dXL (List.ofFn r) u)) X) * dXL (List.ofFn r) u X) :=
      ((((contDiff_dX hψ _).continuous.mul (contDiff_dX (hv r) _).continuous).add
        (hψ.continuous.mul (contDiff_dX (contDiff_dX (hv r) _) _).continuous)).mul
          (hv r).continuous)
    refine hc.integrable_of_hasCompactSupport ?_
    have h1 : HasCompactSupport (dX (ê i) ψ) := by
      have h := hψc.fderiv (𝕜 := ℝ)
      exact h.comp_left (g := fun L : Vel 3 →L[ℝ] ℝ => L (ê i)) (by simp)
    exact (h1.mul_right.add hψc.mul_right).mul_right
  have hpt : ∀ X, ψ X * G (j + 1) u X = ∑ r : Fin j → Fin 3, ∑ i : Fin 3,
      ψ X * dX (ê i) (dXL (List.ofFn r) u) X * dX (ê i) (dXL (List.ofFn r) u) X := by
    intro X
    rw [G_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_finsetSum _
    fun r _ => integrable_finsetSum _ fun i _ => hint1 r i, integral_finsetSum _
    fun r _ => integrable_finsetSum _ fun i _ => hint2 r i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun i _ => hint1 r i, integral_finsetSum _ fun i _ => hint2 r i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := ibp (hf r i) (hv r) (hfc r i) (ê i)
  rw [h]
  congr 2
  funext X
  rw [dX_mul hψ (contDiff_dX (hv r) _)]

end WEAux

namespace WEAux

open PhaseCalc

/-- The unit vector in the indicated coordinate direction. -/
local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

variable (Wt : SpatialWeight)

/-- A pointwise bound by three nonnegative terms gives the corresponding sum of three weighted
integral bounds. -/
theorem lint3 {c1 c2 c3 : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) {f1 f2 f3 : Vel 3 → ℝ}
    (hf1 : Continuous f1) (hf2 : Continuous f2) (n1 : ∀ X, 0 ≤ f1 X) (n2 : ∀ X, 0 ≤ f2 X)
    (n3 : ∀ X, 0 ≤ f3 X) :
    ∫⁻ X, ENNReal.ofReal (c1 * f1 X + c2 * f2 X + c3 * f3 X) =
      ENNReal.ofReal c1 * (∫⁻ X, ENNReal.ofReal (f1 X)) +
        ENNReal.ofReal c2 * (∫⁻ X, ENNReal.ofReal (f2 X)) +
          ENNReal.ofReal c3 * ∫⁻ X, ENNReal.ofReal (f3 X) := by
  have m1 : Measurable fun X => ENNReal.ofReal (c1 * f1 X) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul hf1).measurable
  have m2 : Measurable fun X => ENNReal.ofReal (c2 * f2 X) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul hf2).measurable
  have e : ∀ X, ENNReal.ofReal (c1 * f1 X + c2 * f2 X + c3 * f3 X) =
      ENNReal.ofReal (c1 * f1 X) + ENNReal.ofReal (c2 * f2 X) + ENNReal.ofReal (c3 * f3 X) :=
    fun X => by
      have := n1 X; have := n2 X; have := n3 X
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
  simp_rw [e]
  rw [show (∫⁻ X, ENNReal.ofReal (c1 * f1 X) + ENNReal.ofReal (c2 * f2 X) +
      ENNReal.ofReal (c3 * f3 X)) = (∫⁻ X, ENNReal.ofReal (c1 * f1 X) +
        ENNReal.ofReal (c2 * f2 X)) + ∫⁻ X, ENNReal.ofReal (c3 * f3 X) from
      lintegral_add_left (m1.add m2) _,
    show (∫⁻ X, ENNReal.ofReal (c1 * f1 X) + ENNReal.ofReal (c2 * f2 X)) =
      (∫⁻ X, ENNReal.ofReal (c1 * f1 X)) + ∫⁻ X, ENNReal.ofReal (c2 * f2 X) from
      lintegral_add_left m1 _]
  simp_rw [ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h3]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **Step (I)**: `a_{j+1} ≤ δ a_{j+2} + (K₀ + 3/δ) aⱼ` (one integration by parts). -/
theorem step_I (η : ℝ) (j : ℕ) : ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ R : ℝ, 0 < R → ∀ u : Vel 3 → ℝ,
    ContDiff ℝ ∞ u → ∀ δ : ℝ, 0 < δ →
      aI Wt η R (j + 1) u ≤ ENNReal.ofReal δ * aI Wt η R (j + 2) u +
        ENNReal.ofReal (K0 + 3 / δ) * aI Wt η R j u := by
  obtain ⟨Cw, hCw0, hCw⟩ := abs_dX_wgt_le Wt η j
  refine ⟨3 * (Cw * (Cw + 1)), by positivity, fun R hR u hu δ hδ => ?_⟩
  set δ₂ : ℝ := 1 / (Cw + 1)
  have hδ₂ : 0 < δ₂ := by positivity
  set ψ0 := wgt Wt η R j
  set ψ := wgt Wt η R (j + 1)
  set ψ2 := wgt Wt η R (j + 2)
  set v : (Fin j → Fin 3) → Vel 3 → ℝ := fun r => dXL (List.ofFn r) u
  set F : Vel 3 → ℝ := fun X => ∑ r : Fin j → Fin 3, ∑ i : Fin 3,
    (dX (ê i) ψ X * dX (ê i) (v r) X + ψ X * dX (ê i) (dX (ê i) (v r)) X) * v r X
  have hid : ∫ X, ψ X * G (j + 1) u X = -∫ X, F X := id_I Wt η hR j hu
  have hcG : ∀ n, Continuous (G n u) := continuous_G hu
  -- pointwise bound
  have hpt : ∀ X, |F X| ≤ (Cw * δ₂ / 2) * (ψ X * G (j + 1) u X) +
      (δ / 2) * (ψ2 X * G (j + 2) u X) + (3 / 2 * (Cw / δ₂ + 1 / δ)) * (ψ0 X * G j u X) := by
    intro X
    have h0 := wgt_nonneg Wt η R j X
    have h1 := wgt_nonneg Wt η R (j + 1) X
    have h2 := wgt_nonneg Wt η R (j + 2) X
    have hg := gm_nonneg Wt η R j X
    have term : ∀ (r : Fin j → Fin 3) (i : Fin 3),
        |(dX (ê i) ψ X * dX (ê i) (v r) X + ψ X * dX (ê i) (dX (ê i) (v r)) X) * v r X| ≤
          Cw * ((δ₂ * ψ X * dX (ê i) (v r) X ^ 2 + δ₂⁻¹ * ψ0 X * v r X ^ 2) / 2) +
            (δ * ψ2 X * dX (ê i) (dX (ê i) (v r)) X ^ 2 + δ⁻¹ * ψ0 X * v r X ^ 2) / 2 := by
      intro r i
      have a1 := amgm (x := dX (ê i) (v r) X) (y := v r X) hg h1 h0
        (by rw [gm_sq]; ring) hδ₂
      have a2 := amgm (x := dX (ê i) (dX (ê i) (v r)) X) (y := v r X) h1 h2 h0
        (by rw [show ψ X ^ 2 = _ from wgt_sq Wt η R j X]; ring) hδ
      have d1 := hCw R hR X i
      calc |(dX (ê i) ψ X * dX (ê i) (v r) X + ψ X * dX (ê i) (dX (ê i) (v r)) X) * v r X|
          ≤ |dX (ê i) ψ X| * |dX (ê i) (v r) X| * |v r X| +
              ψ X * |dX (ê i) (dX (ê i) (v r)) X| * |v r X| := by
            rw [add_mul]
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg h1]
        _ ≤ Cw * (gm Wt η R j X * |dX (ê i) (v r) X| * |v r X|) +
              ψ X * |dX (ê i) (dX (ê i) (v r)) X| * |v r X| := by
            have k : |dX (ê i) ψ X| * |dX (ê i) (v r) X| * |v r X| ≤
                Cw * (gm Wt η R j X * |dX (ê i) (v r) X| * |v r X|) := by
              calc |dX (ê i) ψ X| * |dX (ê i) (v r) X| * |v r X|
                  = |dX (ê i) ψ X| * (|dX (ê i) (v r) X| * |v r X|) := by ring
                _ ≤ (Cw * gm Wt η R j X) * (|dX (ê i) (v r) X| * |v r X|) :=
                    mul_le_mul_of_nonneg_right d1 (by positivity)
                _ = _ := by ring
            linarith
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left a1 hCw0
            linarith
    have hsum := Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset (Fin j → Fin 3)))
      (f := fun r => ∑ i : Fin 3, (dX (ê i) ψ X * dX (ê i) (v r) X +
        ψ X * dX (ê i) (dX (ê i) (v r)) X) * v r X)
    refine hsum.trans ?_
    have hG1 : ψ X * G (j + 1) u X = ∑ r : Fin j → Fin 3, ∑ i : Fin 3,
        ψ X * dX (ê i) (v r) X ^ 2 := by
      rw [G_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
    have hG2 : ∑ r : Fin j → Fin 3, ∑ i : Fin 3, ψ2 X * dX (ê i) (dX (ê i) (v r)) X ^ 2 ≤
        ψ2 X * G (j + 2) u X := by
      have e : ∑ r : Fin j → Fin 3, ∑ i : Fin 3, ψ2 X * dX (ê i) (dX (ê i) (v r)) X ^ 2 =
          ψ2 X * ∑ r : Fin j → Fin 3, ∑ i : Fin 3, dX (ê i) (dX (ê i) (v r)) X ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
      rw [e]
      exact mul_le_mul_of_nonneg_left (sum_diag_le j X) h2
    have hG0 : ∑ r : Fin j → Fin 3, ∑ _i : Fin 3, ψ0 X * v r X ^ 2 = 3 * (ψ0 X * G j u X) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, G]
      rw [Finset.mul_sum, Finset.mul_sum]
      push_cast; rfl
    calc ∑ r : Fin j → Fin 3, |∑ i : Fin 3, (dX (ê i) ψ X * dX (ê i) (v r) X +
          ψ X * dX (ê i) (dX (ê i) (v r)) X) * v r X|
        ≤ ∑ r : Fin j → Fin 3, ∑ i : Fin 3, |(dX (ê i) ψ X * dX (ê i) (v r) X +
          ψ X * dX (ê i) (dX (ê i) (v r)) X) * v r X| :=
          Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin j → Fin 3, ∑ i : Fin 3,
          (Cw * ((δ₂ * ψ X * dX (ê i) (v r) X ^ 2 + δ₂⁻¹ * ψ0 X * v r X ^ 2) / 2) +
            (δ * ψ2 X * dX (ê i) (dX (ê i) (v r)) X ^ 2 + δ⁻¹ * ψ0 X * v r X ^ 2) / 2) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun i _ => term r i
      _ = (Cw * δ₂ / 2) * (∑ r : Fin j → Fin 3, ∑ i : Fin 3, ψ X * dX (ê i) (v r) X ^ 2) +
          (δ / 2) * (∑ r : Fin j → Fin 3, ∑ i : Fin 3, ψ2 X * dX (ê i) (dX (ê i) (v r)) X ^ 2) +
          (Cw * δ₂⁻¹ / 2 + δ⁻¹ / 2) * (∑ r : Fin j → Fin 3, ∑ _i : Fin 3, ψ0 X * v r X ^ 2) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := by
          rw [← hG1, hG0]
          have hd : 0 ≤ δ / 2 := by positivity
          have := mul_le_mul_of_nonneg_left hG2 hd
          have e : (Cw * δ₂⁻¹ / 2 + δ⁻¹ / 2) * (3 * (ψ0 X * G j u X)) =
              3 / 2 * (Cw / δ₂ + 1 / δ) * (ψ0 X * G j u X) := by
            rw [div_eq_mul_inv Cw, one_div]; ring
          linarith
  -- integration
  have hint : Integrable (fun X => ψ X * G (j + 1) u X) :=
    ((contDiff_wgt Wt η R _).continuous.mul (hcG _)).integrable_of_hasCompactSupport
      (μ := volume) (hasCompactSupport_wgt Wt η hR j).mul_right
  have hA : aI Wt η R (j + 1) u = ENNReal.ofReal (∫ X, ψ X * G (j + 1) u X) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun X =>
      mul_nonneg (wgt_nonneg Wt η R _ X) (G_nonneg _ _ X))).symm
  have hF : ENNReal.ofReal (∫ X, ψ X * G (j + 1) u X) ≤ ∫⁻ X, ENNReal.ofReal |F X| := by
    rw [hid]
    calc ENNReal.ofReal (-∫ X, F X) ≤ ENNReal.ofReal |∫ X, F X| :=
          ENNReal.ofReal_le_ofReal (neg_le_abs _)
      _ = ‖∫ X, F X‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ X, ‖F X‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = _ := lintegral_congr fun X => Real.enorm_eq_ofReal_abs _
  have hB := (lintegral_mono fun X => ENNReal.ofReal_le_ofReal (hpt X)).trans (le_of_eq
    (lint3 (by positivity) (by positivity) (by positivity)
      ((contDiff_wgt Wt η R _).continuous.mul (hcG _))
      ((contDiff_wgt Wt η R _).continuous.mul (hcG _))
      (fun X => mul_nonneg (wgt_nonneg Wt η R _ X) (G_nonneg _ _ X))
      (fun X => mul_nonneg (wgt_nonneg Wt η R _ X) (G_nonneg _ _ X))
      (fun X => mul_nonneg (wgt_nonneg Wt η R _ X) (G_nonneg _ _ X))))
  have hmain : aI Wt η R (j + 1) u ≤ ENNReal.ofReal (1 / 2) * aI Wt η R (j + 1) u +
      (ENNReal.ofReal (δ / 2) * aI Wt η R (j + 2) u +
        ENNReal.ofReal (3 / 2 * (Cw / δ₂ + 1 / δ)) * aI Wt η R j u) := by
    have h1 : ENNReal.ofReal (Cw * δ₂ / 2) ≤ ENNReal.ofReal (1 / 2) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have : Cw * δ₂ ≤ 1 := by
        simp only [δ₂]; rw [mul_one_div, div_le_one (by positivity)]; linarith
      linarith
    calc aI Wt η R (j + 1) u ≤ _ := hA.le.trans (hF.trans hB)
      _ ≤ ENNReal.ofReal (1 / 2) * aI Wt η R (j + 1) u +
          ENNReal.ofReal (δ / 2) * aI Wt η R (j + 2) u +
          ENNReal.ofReal (3 / 2 * (Cw / δ₂ + 1 / δ)) * aI Wt η R j u := by
        simp only [aI]; gcongr
      _ = _ := by ring
  refine (absorb (aI_lt_top Wt η hR j hu) hmain).trans (le_of_eq ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  congr 3
  · ring
  · simp only [δ₂]; field_simp

end WEAux

namespace WEAux

open PhaseCalc

/-- The unit vector in the indicated coordinate direction. -/
local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

variable (Wt : SpatialWeight)

/-- Expand the derivative energy of order `L + 2` as a sum of squares by singling out two
coordinate derivatives. -/
theorem G_succ_succ (L : ℕ) (f : Vel 3 → ℝ) (X : Vel 3) :
    G (L + 2) f X = ∑ r : Fin L → Fin 3, ∑ i' : Fin 3, ∑ i : Fin 3,
      dX (ê i) (dX (ê i') (dXL (List.ofFn r) f)) X ^ 2 := by
  rw [G_succ]
  have h := sum_tuple_succ L (fun l => ∑ i : Fin 3, dX (ê i) (dXL l f) X ^ 2)
  rw [h, Finset.sum_comm]
  rfl

/-- If `∀ a b c, Integrable (F a b c)`, then `∫ X, ∑ a, ∑ b, ∑ c, F a b c X` expands as the sum `∑
a, ∑ b, ∑ c, ∫ X, F a b c X`. -/
theorem integral_sum3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (F : ι₁ → ι₂ → ι₃ → Vel 3 → ℝ) (h : ∀ a b c, Integrable (F a b c)) :
    ∫ X, ∑ a, ∑ b, ∑ c, F a b c X = ∑ a, ∑ b, ∑ c, ∫ X, F a b c X := by
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => h a b c]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => h a b c]
  exact Finset.sum_congr rfl fun b _ => integral_finsetSum _ fun c _ => h a b c

/-- If `ψ` has compact support, then `dX v ψ` has compact support. -/
theorem hcs_dX {ψ : Vel 3 → ℝ} (hψc : HasCompactSupport ψ) (v : Vel 3) :
    HasCompactSupport (dX v ψ) := by
  have h := hψc.fderiv (𝕜 := ℝ)
  exact h.comp_left (g := fun L : Vel 3 →L[ℝ] ℝ => L v) (by simp)

/-- The double integration by parts behind (III):
`∫ ψ|∇^{L+2} f|² = ∫ ψ|∇^L Δf|² + ∫ E`. -/
theorem id_III {ψ f : Vel 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hf : ContDiff ℝ ∞ f) (L : ℕ) :
    ∫ X, ψ X * G (L + 2) f X = (∫ X, ψ X * G L (Δ f) X) +
      ∫ X, ∑ r : Fin L → Fin 3, ∑ i' : Fin 3, ∑ i : Fin 3,
        (-(dX (ê i) ψ X * dX (ê i) (dX (ê i') (dXL (List.ofFn r) f)) X *
            dX (ê i') (dXL (List.ofFn r) f) X) +
          dX (ê i') ψ X * dX (ê i') (dXL (List.ofFn r) f) X *
            dX (ê i) (dX (ê i) (dXL (List.ofFn r) f)) X) := by
  set w : (Fin L → Fin 3) → Vel 3 → ℝ := fun r => dXL (List.ofFn r) f
  have hw : ∀ r, ContDiff ℝ ∞ (w r) := fun r => contDiff_dXL hf _
  have d1 : ∀ r (i : Fin 3), ContDiff ℝ ∞ (dX (ê i) (w r)) := fun r i => contDiff_dX (hw r) _
  have d2 : ∀ r (i i' : Fin 3), ContDiff ℝ ∞ (dX (ê i) (dX (ê i') (w r))) :=
    fun r i i' => contDiff_dX (d1 r i') _
  have dψ : ∀ i : Fin 3, ContDiff ℝ ∞ (dX (ê i) ψ) := fun i => contDiff_dX hψ _
  have cψ : ∀ i : Fin 3, HasCompactSupport (dX (ê i) ψ) := fun i => hcs_dX hψc _
  -- one term
  have key : ∀ r (i' i : Fin 3), ∫ X, ψ X * dX (ê i) (dX (ê i') (w r)) X ^ 2 =
      (∫ X, -(dX (ê i) ψ X * dX (ê i) (dX (ê i') (w r)) X * dX (ê i') (w r) X) +
        dX (ê i') ψ X * dX (ê i') (w r) X * dX (ê i) (dX (ê i) (w r)) X) +
      ∫ X, ψ X * dX (ê i') (dX (ê i') (w r)) X * dX (ê i) (dX (ê i) (w r)) X := by
    intro r i' i
    set p := dX (ê i') (w r)
    set q := dX (ê i) p
    set t := dX (ê i) (dX (ê i) (w r))
    set t' := dX (ê i') (dX (ê i') (w r))
    have hp : ContDiff ℝ ∞ p := d1 r i'
    have hq : ContDiff ℝ ∞ q := d2 r i i'
    have ht : ContDiff ℝ ∞ t := d2 r i i
    have hqq : ContDiff ℝ ∞ (dX (ê i) q) := contDiff_dX hq _
    have hperm : dX (ê i') t = dX (ê i) q :=
      funext fun X => dXL_perm (hw r) (show [i', i, i].Perm [i, i, i'] by
        exact (List.Perm.swap i i' [i]).trans (List.Perm.cons i (List.Perm.swap i i' []))) X
    have ic : ∀ {g : Vel 3 → ℝ}, Continuous g → HasCompactSupport g → Integrable g :=
      fun hg hc => hg.integrable_of_hasCompactSupport hc
    have i2 : Integrable (fun X => dX (ê i) ψ X * q X * p X) :=
      ic (((dψ i).continuous.mul hq.continuous).mul hp.continuous) (cψ i).mul_right.mul_right
    have i3 : Integrable (fun X => ψ X * dX (ê i) q X * p X) :=
      ic ((hψ.continuous.mul hqq.continuous).mul hp.continuous) hψc.mul_right.mul_right
    have i4 : Integrable (fun X => dX (ê i') ψ X * p X * t X) :=
      ic (((dψ i').continuous.mul hp.continuous).mul ht.continuous) (cψ i').mul_right.mul_right
    have i5 : Integrable (fun X => ψ X * t' X * t X) :=
      ic ((hψ.continuous.mul (d2 r i' i').continuous).mul ht.continuous) hψc.mul_right.mul_right
    have hA := ibp (hψ.mul hq) hp hψc.mul_right (ê i)
    have hB := ibp (hψ.mul hp) ht hψc.mul_right (ê i')
    have eA : ∀ X, dX (ê i) (fun X => ψ X * q X) X * p X =
        dX (ê i) ψ X * q X * p X + ψ X * dX (ê i) q X * p X := fun X => by
      rw [dX_mul hψ hq]; ring
    have eB : ∀ X, dX (ê i') (fun X => ψ X * p X) X * t X =
        dX (ê i') ψ X * p X * t X + ψ X * t' X * t X := fun X => by
      rw [dX_mul hψ hp]; ring
    simp_rw [eA] at hA
    simp_rw [eB, hperm] at hB
    rw [integral_add i2 i3] at hA
    rw [integral_add i4 i5] at hB
    have l1 : ∫ X, ψ X * q X ^ 2 = ∫ X, ψ X * q X * dX (ê i) p X :=
      integral_congr_ae (Filter.Eventually.of_forall fun X => by simp only [q]; ring)
    have l2 : ∫ X, ψ X * dX (ê i) q X * p X = ∫ X, ψ X * p X * dX (ê i) q X :=
      integral_congr_ae (Filter.Eventually.of_forall fun X => by ring)
    rw [integral_add i2.fun_neg i4, integral_neg]
    show ∫ X, ψ X * q X ^ 2 = _
    rw [l1, hA, l2] at *
    rw [l2] at hB
    linarith
  have ic : ∀ {g : Vel 3 → ℝ}, Continuous g → HasCompactSupport g → Integrable g :=
    fun hg hc => hg.integrable_of_hasCompactSupport hc
  have iT : ∀ r (i' i : Fin 3), Integrable (fun X => ψ X * dX (ê i) (dX (ê i') (w r)) X ^ 2) :=
    fun r i' i => ic (hψ.continuous.mul ((d2 r i i').continuous.pow 2)) hψc.mul_right
  have iE : ∀ r (i' i : Fin 3), Integrable (fun X =>
      -(dX (ê i) ψ X * dX (ê i) (dX (ê i') (w r)) X * dX (ê i') (w r) X) +
        dX (ê i') ψ X * dX (ê i') (w r) X * dX (ê i) (dX (ê i) (w r)) X) := fun r i' i =>
    ic ((((dψ i).continuous.mul (d2 r i i').continuous).mul (d1 r i').continuous).neg.add
      (((dψ i').continuous.mul (d1 r i').continuous).mul (d2 r i i).continuous))
      ((cψ i).mul_right.mul_right.neg.add (cψ i').mul_right.mul_right)
  have iM : ∀ r (i' i : Fin 3), Integrable (fun X =>
      ψ X * dX (ê i') (dX (ê i') (w r)) X * dX (ê i) (dX (ê i) (w r)) X) := fun r i' i =>
    ic ((hψ.continuous.mul (d2 r i' i').continuous).mul (d2 r i i).continuous)
      hψc.mul_right.mul_right
  have hpt1 : ∀ X, ψ X * G (L + 2) f X = ∑ r : Fin L → Fin 3, ∑ i' : Fin 3, ∑ i : Fin 3,
      ψ X * dX (ê i) (dX (ê i') (w r)) X ^ 2 := fun X => by
    rw [G_succ_succ]; simp only [Finset.mul_sum]; rfl
  have hpt2 : ∀ X, ψ X * G L (Δ f) X = ∑ r : Fin L → Fin 3, ∑ i' : Fin 3, ∑ i : Fin 3,
      ψ X * dX (ê i') (dX (ê i') (w r)) X * dX (ê i) (dX (ê i) (w r)) X := fun X => by
    unfold G
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [dXL_lap hf, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt1),
    integral_congr_ae (Filter.Eventually.of_forall hpt2)]
  rw [integral_sum3 _ iT, integral_sum3 _ iM, integral_sum3 _ iE, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key r i' i]; ring

end WEAux

namespace WEAux

open PhaseCalc

/-- The unit vector in the indicated coordinate direction. -/
local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

variable (Wt : SpatialWeight)

/-- Assume `0 ≤ c1`, `0 ≤ c2`, `f1` is continuous, `∀ X, 0 ≤ f1 X`, and `∀ X, 0 ≤ f2 X`. Then `∫⁻
X, ENNReal.ofReal (c1 * f1 X + c2 * f2 X)` equals `ENNReal.ofReal c1 * (∫⁻ X, ENNReal.ofReal (f1
X)) + ENNReal.ofReal c2 * ∫⁻ X, ENNReal.ofReal (f2 X)`. -/
theorem lint2 {c1 c2 : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) {f1 f2 : Vel 3 → ℝ}
    (hf1 : Continuous f1) (n1 : ∀ X, 0 ≤ f1 X) (n2 : ∀ X, 0 ≤ f2 X) :
    ∫⁻ X, ENNReal.ofReal (c1 * f1 X + c2 * f2 X) =
      ENNReal.ofReal c1 * (∫⁻ X, ENNReal.ofReal (f1 X)) +
        ENNReal.ofReal c2 * ∫⁻ X, ENNReal.ofReal (f2 X) := by
  have m1 : Measurable fun X => ENNReal.ofReal (c1 * f1 X) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul hf1).measurable
  have e : ∀ X, ENNReal.ofReal (c1 * f1 X + c2 * f2 X) =
      ENNReal.ofReal (c1 * f1 X) + ENNReal.ofReal (c2 * f2 X) := fun X => by
    have := n1 X; have := n2 X
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  simp_rw [e]
  rw [show (∫⁻ X, ENNReal.ofReal (c1 * f1 X) + ENNReal.ofReal (c2 * f2 X)) =
      (∫⁻ X, ENNReal.ofReal (c1 * f1 X)) + ∫⁻ X, ENNReal.ofReal (c2 * f2 X) from
      lintegral_add_left m1 _]
  simp_rw [ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- `bₘ = ∫ ψ_n |∇^ℓ Δᵐu|²`. -/
def bI (η R : ℝ) (n m ℓ : ℕ) (u : Vel 3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (wgt Wt η R n X * G ℓ (lapIter m u) X)

/-- **Step (III)**: trading `∇²` for `Δ` at top order costs `δ a_n + δ⁻¹ a_{n−1}`. -/
theorem step_III (η : ℝ) (N : ℕ) : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ R : ℝ, 0 < R → ∀ u : Vel 3 → ℝ,
    ContDiff ℝ ∞ u → ∀ δ : ℝ, 0 < δ → ∀ m L : ℕ, L + 2 + 2 * m = N + 1 →
      bI Wt η R (N + 1) m (L + 2) u ≤ bI Wt η R (N + 1) (m + 1) L u +
        ENNReal.ofReal (2 * Cw * 3 ^ m * δ) * aI Wt η R (N + 1) u +
        ENNReal.ofReal (3 * Cw * 3 ^ m / δ) * aI Wt η R N u := by
  obtain ⟨Cw, hCw0, hCw⟩ := abs_dX_wgt_le Wt η N
  refine ⟨Cw, hCw0, fun R hR u hu δ hδ m L hn => ?_⟩
  set ψ := wgt Wt η R (N + 1)
  set ψ' := wgt Wt η R N
  set f := lapIter m u
  have hf : ContDiff ℝ ∞ f := LapAux.contDiff_lapIter hu m
  have hψ : ContDiff ℝ ∞ ψ := contDiff_wgt Wt η R _
  have hψc : HasCompactSupport ψ := hasCompactSupport_wgt Wt η hR N
  set w : (Fin L → Fin 3) → Vel 3 → ℝ := fun r => dXL (List.ofFn r) f
  set E : Vel 3 → ℝ := fun X => ∑ r : Fin L → Fin 3, ∑ i' : Fin 3, ∑ i : Fin 3,
      (-(dX (ê i) ψ X * dX (ê i) (dX (ê i') (w r)) X * dX (ê i') (w r) X) +
        dX (ê i') ψ X * dX (ê i') (w r) X * dX (ê i) (dX (ê i) (w r)) X)
  have hid := id_III hψ hψc hf L
  have hcG : ∀ n (g : Vel 3 → ℝ), ContDiff ℝ ∞ g → Continuous (G n g) :=
    fun n g hg => continuous_G hg n
  have hΔ : ContDiff ℝ ∞ (Δ f) := LapAux.contDiff_laplacian hf
  have i1 : Integrable (fun X => ψ X * G L (Δ f) X) :=
    (hψ.continuous.mul (hcG L _ hΔ)).integrable_of_hasCompactSupport hψc.mul_right
  have i0 : Integrable (fun X => ψ X * G (L + 2) f X) :=
    (hψ.continuous.mul (hcG _ _ hf)).integrable_of_hasCompactSupport hψc.mul_right
  have nn : ∀ (n : ℕ) (g : Vel 3 → ℝ) X, 0 ≤ ψ X * G n g X := fun n g X =>
    mul_nonneg (wgt_nonneg Wt η R _ X) (G_nonneg _ _ X)
  -- pointwise bound on the error
  have hpt : ∀ X, |E X| ≤ (2 * Cw * 3 ^ m * δ) * (ψ X * G (N + 1) u X) +
      (3 * Cw * 3 ^ m / δ) * (ψ' X * G N u X) := by
    intro X
    have h0 := wgt_nonneg Wt η R N X
    have h1 := wgt_nonneg Wt η R (N + 1) X
    have hg := gm_nonneg Wt η R N X
    have term : ∀ (r : Fin L → Fin 3) (i' i : Fin 3),
        |-(dX (ê i) ψ X * dX (ê i) (dX (ê i') (w r)) X * dX (ê i') (w r) X) +
          dX (ê i') ψ X * dX (ê i') (w r) X * dX (ê i) (dX (ê i) (w r)) X| ≤
        Cw * ((δ * ψ X * dX (ê i) (dX (ê i') (w r)) X ^ 2 +
            δ⁻¹ * ψ' X * dX (ê i') (w r) X ^ 2) / 2) +
        Cw * ((δ * ψ X * dX (ê i) (dX (ê i) (w r)) X ^ 2 +
            δ⁻¹ * ψ' X * dX (ê i') (w r) X ^ 2) / 2) := by
      intro r i' i
      have hsq : gm Wt η R N X ^ 2 = ψ X * ψ' X := by rw [gm_sq]; ring
      have a1 := amgm (x := dX (ê i) (dX (ê i') (w r)) X) (y := dX (ê i') (w r) X) hg h1 h0
        hsq hδ
      have a2 := amgm (x := dX (ê i) (dX (ê i) (w r)) X) (y := dX (ê i') (w r) X) hg h1 h0
        hsq hδ
      have d1 := hCw R hR X i
      have d2 := hCw R hR X i'
      have k1 : |dX (ê i) ψ X * dX (ê i) (dX (ê i') (w r)) X * dX (ê i') (w r) X| ≤
          Cw * (gm Wt η R N X * |dX (ê i) (dX (ê i') (w r)) X| * |dX (ê i') (w r) X|) := by
        rw [abs_mul, abs_mul]
        calc |dX (ê i) ψ X| * |dX (ê i) (dX (ê i') (w r)) X| * |dX (ê i') (w r) X|
            = |dX (ê i) ψ X| * (|dX (ê i) (dX (ê i') (w r)) X| * |dX (ê i') (w r) X|) := by ring
          _ ≤ (Cw * gm Wt η R N X) * (|dX (ê i) (dX (ê i') (w r)) X| * |dX (ê i') (w r) X|) :=
              mul_le_mul_of_nonneg_right d1 (by positivity)
          _ = _ := by ring
      have k2 : |dX (ê i') ψ X * dX (ê i') (w r) X * dX (ê i) (dX (ê i) (w r)) X| ≤
          Cw * (gm Wt η R N X * |dX (ê i) (dX (ê i) (w r)) X| * |dX (ê i') (w r) X|) := by
        rw [abs_mul, abs_mul]
        calc |dX (ê i') ψ X| * |dX (ê i') (w r) X| * |dX (ê i) (dX (ê i) (w r)) X|
            = |dX (ê i') ψ X| * (|dX (ê i) (dX (ê i) (w r)) X| * |dX (ê i') (w r) X|) := by ring
          _ ≤ (Cw * gm Wt η R N X) * (|dX (ê i) (dX (ê i) (w r)) X| * |dX (ê i') (w r) X|) :=
              mul_le_mul_of_nonneg_right d2 (by positivity)
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_left a1 hCw0
      have := mul_le_mul_of_nonneg_left a2 hCw0
      calc _ ≤ |-(dX (ê i) ψ X * dX (ê i) (dX (ê i') (w r)) X * dX (ê i') (w r) X)| +
            |dX (ê i') ψ X * dX (ê i') (w r) X * dX (ê i) (dX (ê i) (w r)) X| := abs_add_le _ _
        _ ≤ _ := by rw [abs_neg]; linarith
    have s1 : ∑ r : Fin L → Fin 3, ∑ i' : Fin 3, ∑ i : Fin 3,
        ψ X * dX (ê i) (dX (ê i') (w r)) X ^ 2 = ψ X * G (L + 2) f X := by
      rw [G_succ_succ]; simp only [Finset.mul_sum]; rfl
    have s2 : ∑ r : Fin L → Fin 3, ∑ _i' : Fin 3, ∑ i : Fin 3,
        ψ X * dX (ê i) (dX (ê i) (w r)) X ^ 2 ≤ 3 * (ψ X * G (L + 2) f X) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_left (sum_diag_le L (u := f) X) h1
      rw [Finset.mul_sum] at this
      simp only [Finset.mul_sum] at this
      push_cast
      rw [← Finset.mul_sum]
      nlinarith
    have s3 : ∑ r : Fin L → Fin 3, ∑ i' : Fin 3, ∑ _i : Fin 3,
        ψ' X * dX (ê i') (w r) X ^ 2 = 3 * (ψ' X * G (L + 1) f X) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [G_succ, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ => by push_cast; ring
    have g1 : G (L + 2) f X ≤ 3 ^ m * G (N + 1) u X := by
      have := G_lapIter_le hu m (L + 2) X
      rwa [hn] at this
    have g2 : G (L + 1) f X ≤ 3 ^ m * G N u X := by
      have := G_lapIter_le hu m (L + 1) X
      rwa [show L + 1 + 2 * m = N by omega] at this
    have hsum : |E X| ≤ ∑ r : Fin L → Fin 3, ∑ i' : Fin 3, ∑ i : Fin 3,
        (Cw * ((δ * ψ X * dX (ê i) (dX (ê i') (w r)) X ^ 2 +
            δ⁻¹ * ψ' X * dX (ê i') (w r) X ^ 2) / 2) +
        Cw * ((δ * ψ X * dX (ê i) (dX (ê i) (w r)) X ^ 2 +
            δ⁻¹ * ψ' X * dX (ê i') (w r) X ^ 2) / 2)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact term r i' i
    have heq : ∑ r : Fin L → Fin 3, ∑ i' : Fin 3, ∑ i : Fin 3,
        (Cw * ((δ * ψ X * dX (ê i) (dX (ê i') (w r)) X ^ 2 +
            δ⁻¹ * ψ' X * dX (ê i') (w r) X ^ 2) / 2) +
        Cw * ((δ * ψ X * dX (ê i) (dX (ê i) (w r)) X ^ 2 +
            δ⁻¹ * ψ' X * dX (ê i') (w r) X ^ 2) / 2)) =
        Cw * δ / 2 * (∑ r : Fin L → Fin 3, ∑ i' : Fin 3, ∑ i : Fin 3,
          ψ X * dX (ê i) (dX (ê i') (w r)) X ^ 2) +
        Cw * δ / 2 * (∑ r : Fin L → Fin 3, ∑ _i' : Fin 3, ∑ i : Fin 3,
          ψ X * dX (ê i) (dX (ê i) (w r)) X ^ 2) +
        Cw * δ⁻¹ * (∑ r : Fin L → Fin 3, ∑ i' : Fin 3, ∑ _i : Fin 3,
          ψ' X * dX (ê i') (w r) X ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i' _ =>
        Finset.sum_congr rfl fun i _ => by ring
    rw [heq, s1, s3] at hsum
    have hCδ : 0 ≤ Cw * δ / 2 := by positivity
    have hCδ' : 0 ≤ Cw * δ⁻¹ := by positivity
    have t1 := mul_le_mul_of_nonneg_left s2 hCδ
    have t2 : ψ X * G (L + 2) f X ≤ 3 ^ m * (ψ X * G (N + 1) u X) := by
      have := mul_le_mul_of_nonneg_left g1 h1; linarith
    have t3 : ψ' X * G (L + 1) f X ≤ 3 ^ m * (ψ' X * G N u X) := by
      have := mul_le_mul_of_nonneg_left g2 h0; linarith
    have e1 : 2 * Cw * 3 ^ m * δ * (ψ X * G (N + 1) u X) =
        4 * (Cw * δ / 2) * (3 ^ m * (ψ X * G (N + 1) u X)) := by ring
    have e2 : 3 * Cw * 3 ^ m / δ * (ψ' X * G N u X) =
        3 * (Cw * δ⁻¹) * (3 ^ m * (ψ' X * G N u X)) := by rw [div_eq_mul_inv]; ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left t2 hCδ, mul_le_mul_of_nonneg_left t3 hCδ']
  -- integration
  have hF : bI Wt η R (N + 1) m (L + 2) u ≤ bI Wt η R (N + 1) (m + 1) L u +
      ∫⁻ X, ENNReal.ofReal |E X| := by
    have hA : bI Wt η R (N + 1) m (L + 2) u = ENNReal.ofReal (∫ X, ψ X * G (L + 2) f X) :=
      (ofReal_integral_eq_lintegral_ofReal i0 (Filter.Eventually.of_forall (nn _ _))).symm
    have hB : bI Wt η R (N + 1) (m + 1) L u = ENNReal.ofReal (∫ X, ψ X * G L (Δ f) X) := by
      rw [bI, LapAux.lapIter_succ]
      exact (ofReal_integral_eq_lintegral_ofReal i1 (Filter.Eventually.of_forall (nn _ _))).symm
    rw [hA, hB, hid]
    have hI0 : 0 ≤ ∫ X, ψ X * G L (Δ f) X := integral_nonneg (nn _ _)
    calc ENNReal.ofReal ((∫ X, ψ X * G L (Δ f) X) + ∫ X, E X)
        ≤ ENNReal.ofReal (∫ X, ψ X * G L (Δ f) X) + ENNReal.ofReal |∫ X, E X| := by
          rw [← ENNReal.ofReal_add hI0 (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (∫ X, E X)])
      _ ≤ _ := by
          gcongr
          rw [← Real.enorm_eq_ofReal_abs]
          refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
          exact lintegral_congr fun X => Real.enorm_eq_ofReal_abs _
  refine hF.trans ?_
  rw [add_assoc]
  gcongr
  refine (lintegral_mono fun X => ENNReal.ofReal_le_ofReal (hpt X)).trans (le_of_eq ?_)
  exact lint2 (f1 := fun X => ψ X * G (N + 1) u X) (f2 := fun X => ψ' X * G N u X)
    (by positivity) (by positivity)
    ((contDiff_wgt Wt η R _).continuous.mul (continuous_G hu _))
    (fun X => mul_nonneg (wgt_nonneg Wt η R _ X) (G_nonneg _ _ X))
    (fun X => mul_nonneg (wgt_nonneg Wt η R _ X) (G_nonneg _ _ X))

end WEAux

namespace WEAux

/-- **The interpolation ladder** (step (II)): from `x_{i+1} ≤ δ x_{i+2} + (Kᵢ + 3/δ) xᵢ`,
`x_{j+1} ≤ ε x_{j+2} + K x₀` for every `ε > 0`. -/
theorem ladder (n : ℕ) (K0 : ℕ → ℝ) (hK0 : ∀ i, 0 ≤ K0 i) : ∀ j, j + 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℕ → ℝ, (∀ i, 0 ≤ x i) →
      (∀ i, i + 2 ≤ n → ∀ δ : ℝ, 0 < δ → x (i + 1) ≤ δ * x (i + 2) + (K0 i + 3 / δ) * x i) →
      x (j + 1) ≤ ε * x (j + 2) + K * x 0 := by
  intro j
  induction j with
  | zero =>
    intro _ ε hε
    exact ⟨K0 0 + 3 / ε, by have := hK0 0; positivity, fun x _ hx => hx 0 (by omega) ε hε⟩
  | succ j ih =>
    intro hj ε hε
    set A := K0 (j + 1) + 3 / (ε / 2) with hA
    have hA0 : 0 < A := by have := hK0 (j + 1); positivity
    obtain ⟨K, hK0', hK⟩ := ih (by omega) (1 / (2 * A)) (by positivity)
    refine ⟨2 * A * K, by positivity, fun x hx0 hx => ?_⟩
    have h1 := hx (j + 1) hj (ε / 2) (by positivity)
    have h2 := hK x hx0 hx
    have e : A * (1 / (2 * A)) = 1 / 2 := by field_simp
    have h3 : A * x (j + 1) ≤ 1 / 2 * x (j + 2) + A * K * x 0 := by
      have := mul_le_mul_of_nonneg_left h2 hA0.le
      calc A * x (j + 1) ≤ A * (1 / (2 * A) * x (j + 2) + K * x 0) := this
        _ = A * (1 / (2 * A)) * x (j + 2) + A * K * x 0 := by ring
        _ = _ := by rw [e]
    rw [← hA] at h1
    show x (j + 1 + 1) ≤ ε * x (j + 1 + 2) + 2 * A * K * x 0
    have : x (j + 2) ≤ ε / 2 * x (j + 3) + (1 / 2 * x (j + 2) + A * K * x 0) := h1.trans
      (by linarith)
    linarith

end WEAux

namespace WEAux

open PhaseCalc

variable (Wt : SpatialWeight)

/-- Telescoping (III) over `m ≤ M`. -/
theorem tele (η : ℝ) (N : ℕ) : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ R : ℝ, 0 < R → ∀ u : Vel 3 → ℝ,
    ContDiff ℝ ∞ u → ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, 2 * m ≤ N + 1 →
      aI Wt η R (N + 1) u ≤ bI Wt η R (N + 1) m (N + 1 - 2 * m) u +
        ENNReal.ofReal (2 * Cw * 3 ^ (N + 1) * m * δ) * aI Wt η R (N + 1) u +
        ENNReal.ofReal (3 * Cw * 3 ^ (N + 1) * m / δ) * aI Wt η R N u := by
  obtain ⟨Cw, hCw0, hCw⟩ := step_III Wt η N
  refine ⟨Cw, hCw0, fun R hR u hu δ hδ m => ?_⟩
  induction m with
  | zero =>
    intro _
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, ENNReal.ofReal_zero, add_zero,
      Nat.sub_zero]
    exact le_of_eq rfl
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := hCw R hR u hu δ hδ m (N + 1 - 2 * (m + 1)) (by omega)
    rw [show N + 1 - 2 * (m + 1) + 2 = N + 1 - 2 * m by omega] at h2
    have hp : (3 : ℝ) ^ m ≤ 3 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    refine h1.trans ?_
    calc bI Wt η R (N + 1) m (N + 1 - 2 * m) u +
          ENNReal.ofReal (2 * Cw * 3 ^ (N + 1) * m * δ) * aI Wt η R (N + 1) u +
          ENNReal.ofReal (3 * Cw * 3 ^ (N + 1) * m / δ) * aI Wt η R N u
        ≤ (bI Wt η R (N + 1) (m + 1) (N + 1 - 2 * (m + 1)) u +
            ENNReal.ofReal (2 * Cw * 3 ^ m * δ) * aI Wt η R (N + 1) u +
            ENNReal.ofReal (3 * Cw * 3 ^ m / δ) * aI Wt η R N u) +
          ENNReal.ofReal (2 * Cw * 3 ^ (N + 1) * m * δ) * aI Wt η R (N + 1) u +
          ENNReal.ofReal (3 * Cw * 3 ^ (N + 1) * m / δ) * aI Wt η R N u := by gcongr
      _ ≤ bI Wt η R (N + 1) (m + 1) (N + 1 - 2 * (m + 1)) u +
          (ENNReal.ofReal (2 * Cw * 3 ^ (N + 1) * δ) +
            ENNReal.ofReal (2 * Cw * 3 ^ (N + 1) * m * δ)) * aI Wt η R (N + 1) u +
          (ENNReal.ofReal (3 * Cw * 3 ^ (N + 1) / δ) +
            ENNReal.ofReal (3 * Cw * 3 ^ (N + 1) * m / δ)) * aI Wt η R N u := by
          have k1 : ENNReal.ofReal (2 * Cw * 3 ^ m * δ) ≤
              ENNReal.ofReal (2 * Cw * 3 ^ (N + 1) * δ) :=
            ENNReal.ofReal_le_ofReal (by gcongr)
          have k2 : ENNReal.ofReal (3 * Cw * 3 ^ m / δ) ≤
              ENNReal.ofReal (3 * Cw * 3 ^ (N + 1) / δ) :=
            ENNReal.ofReal_le_ofReal (by gcongr)
          calc _ ≤ (bI Wt η R (N + 1) (m + 1) (N + 1 - 2 * (m + 1)) u +
                ENNReal.ofReal (2 * Cw * 3 ^ (N + 1) * δ) * aI Wt η R (N + 1) u +
                ENNReal.ofReal (3 * Cw * 3 ^ (N + 1) / δ) * aI Wt η R N u) +
              ENNReal.ofReal (2 * Cw * 3 ^ (N + 1) * m * δ) * aI Wt η R (N + 1) u +
              ENNReal.ofReal (3 * Cw * 3 ^ (N + 1) * m / δ) * aI Wt η R N u := by gcongr
            _ = _ := by ring
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          push_cast
          ring_nf

end WEAux

namespace WEAux

open PhaseCalc

variable (Wt : SpatialWeight)

/-- Assume `0 ≤ p`, `0 ≤ q`, `b ≠ ⊤`, `c ≠ ⊤`, and `a ≤ ENNReal.ofReal p * b + ENNReal.ofReal q *
c`. Then `a.toReal` is bounded above by `p * b.toReal + q * c.toReal`. -/
theorem toReal_ineq {a b c : ℝ≥0∞} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : b ≠ ⊤)
    (hc : c ≠ ⊤) (h : a ≤ ENNReal.ofReal p * b + ENNReal.ofReal q * c) :
    a.toReal ≤ p * b.toReal + q * c.toReal := by
  have hfin : ENNReal.ofReal p * b + ENNReal.ofReal q * c ≠ ⊤ := by finiteness
  have := ENNReal.toReal_mono hfin h
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq] at this

/-- **The core weighted estimate** at order `n = N + 1`:
`Σ_{j ≤ n} ∫ ψⱼ|∇ʲu|² ≲ ∫ ψ_n |∇^{n−2M} Δ^M u|² + ∫ ⟨X⟩^η u²`, `M = ⌊n/2⌋`, uniformly in `R`. -/
theorem we_core (η : ℝ) (N : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → ∀ u : Vel 3 → ℝ,
    ContDiff ℝ ∞ u → ∑ j ∈ Finset.range (N + 2), aI Wt η R j u ≤
      ENNReal.ofReal K * (bI Wt η R (N + 1) ((N + 1) / 2) (N + 1 - 2 * ((N + 1) / 2)) u +
        aI Wt η R 0 u) := by
  set M := (N + 1) / 2
  obtain ⟨Cw, hCw0, htele⟩ := tele Wt η N
  choose K0 hK00 hI using fun j => step_I Wt η j
  set δ₀ : ℝ := 1 / (4 * Cw * 3 ^ (N + 1) * M + 1)
  have hδ₀ : 0 < δ₀ := by positivity
  set K1 : ℝ := 3 * Cw * 3 ^ (N + 1) * M / δ₀
  have hK1 : 0 ≤ K1 := by positivity
  set ε : ℝ := 1 / (4 * K1 + 1)
  have hε : 0 < ε := by positivity
  -- the ladder below the top
  have hl : ∃ Kl : ℝ, 0 ≤ Kl ∧ ∀ x : ℕ → ℝ, (∀ i, 0 ≤ x i) →
      (∀ i, i + 2 ≤ N + 1 → ∀ δ : ℝ, 0 < δ → x (i + 1) ≤ δ * x (i + 2) + (K0 i + 3 / δ) * x i) →
      x N ≤ ε * x (N + 1) + Kl * x 0 := by
    rcases N with _ | N
    · exact ⟨1, zero_le_one, fun x hx _ => by have := hx 1; nlinarith⟩
    · obtain ⟨Kl, hKl0, hKl⟩ := ladder (N + 2) K0 hK00 N (by omega) ε hε
      exact ⟨Kl, hKl0, fun x hx hh => hKl x hx hh⟩
  obtain ⟨Kl, hKl0, hKl⟩ := hl
  have hlow : ∀ j, ∃ K : ℝ, 0 ≤ K ∧ (1 ≤ j → j ≤ N → ∀ x : ℕ → ℝ, (∀ i, 0 ≤ x i) →
      (∀ i, i + 2 ≤ N + 1 → ∀ δ : ℝ, 0 < δ → x (i + 1) ≤ δ * x (i + 2) + (K0 i + 3 / δ) * x i) →
      x j ≤ 1 * x (j + 1) + K * x 0) := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ N
    · obtain ⟨K, hK0, hK⟩ := ladder (N + 1) K0 hK00 (j - 1) (by omega) 1 one_pos
      refine ⟨K, hK0, fun _ _ x hx hh => ?_⟩
      have := hK x hx hh
      rwa [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at this
    · exact ⟨0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose K' hK'0 hK' using hlow
  set S' := ∑ i ∈ Finset.range (N + 1), K' i
  have hS' : 0 ≤ S' := Finset.sum_nonneg fun i _ => hK'0 i
  set D : ℝ := 4 * K1 * Kl + Kl + S' + 1
  have hD : 0 ≤ D := by positivity
  refine ⟨(N + 2) * (4 + D), by positivity, fun R hR u hu => ?_⟩
  set bT := bI Wt η R (N + 1) M (N + 1 - 2 * M) u
  set a := fun j => aI Wt η R j u
  by_cases hfin : bT = ⊤ ∨ a 0 = ⊤
  · have : bT + a 0 = ⊤ := by rcases hfin with h | h <;> simp [h]
    rw [this, ENNReal.mul_top (by simp; positivity)]
    exact le_top
  push Not at hfin
  obtain ⟨hbT, ha0⟩ := hfin
  have hafin : ∀ j, a j ≠ ⊤ := by
    intro j
    rcases j with _ | j
    · exact ha0
    · exact (aI_lt_top Wt η hR j hu).ne
  set x : ℕ → ℝ := fun j => (a j).toReal
  have hx0 : ∀ i, 0 ≤ x i := fun i => ENNReal.toReal_nonneg
  have hhyp : ∀ i, i + 2 ≤ N + 1 → ∀ δ : ℝ, 0 < δ →
      x (i + 1) ≤ δ * x (i + 2) + (K0 i + 3 / δ) * x i := fun i _ δ hδ =>
    toReal_ineq hδ.le (by have := hK00 i; positivity) (hafin _) (hafin _)
      (hI i R hR u hu δ hδ)
  -- the top level
  have htop : x (N + 1) ≤ 2 * bT.toReal + 2 * K1 * x N := by
    have h := htele R hR u hu δ₀ hδ₀ M (Nat.mul_div_le (N + 1) 2)
    have hc : 2 * Cw * 3 ^ (N + 1) * (M : ℝ) * δ₀ ≤ 1 / 2 := by
      simp only [δ₀]
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hCw0 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (N + 1)))
        (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have h' : a (N + 1) ≤ ENNReal.ofReal (1 / 2) * a (N + 1) + (bT + ENNReal.ofReal K1 * a N) :=
      h.trans (by
        calc _ ≤ bT + ENNReal.ofReal (1 / 2) * a (N + 1) + ENNReal.ofReal K1 * a N := by
              gcongr
          _ = _ := by ring)
    have h2 := absorb (lt_top_iff_ne_top.2 (hafin _)) h'
    have hne : ENNReal.ofReal K1 * a N ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hafin N)
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
      (ENNReal.add_ne_top.2 ⟨hbT, hne⟩)) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hbT hne, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hK1] at h3
    simp only [ENNReal.toReal_ofNat] at h3
    show x (N + 1) ≤ _
    simp only [x]
    linarith
  have hNtop : x N ≤ ε * x (N + 1) + Kl * x 0 := hKl x hx0 hhyp
  have htop2 : x (N + 1) ≤ 4 * bT.toReal + 4 * K1 * Kl * x 0 := by
    have hKε : 2 * K1 * ε ≤ 1 / 2 := by
      simp only [ε]; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_left hNtop (by positivity : (0 : ℝ) ≤ 2 * K1)
    nlinarith [hx0 (N + 1), hx0 0, ENNReal.toReal_nonneg (a := bT)]
  -- all levels
  have hall : ∀ d, d + 1 ≤ N → x (N - d) ≤ 4 * bT.toReal + (4 * K1 * Kl + Kl +
      ∑ i ∈ Finset.Ico (N - d) N, K' i) * x 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
      have hKε : ε ≤ 1 := by simp only [ε]; rw [div_le_one (by positivity)]; linarith
      have hb0 : 0 ≤ bT.toReal := ENNReal.toReal_nonneg
      have k1 := mul_le_mul_of_nonneg_left htop2 hε.le
      have k2 : ε * (4 * bT.toReal + 4 * K1 * Kl * x 0) ≤ 4 * bT.toReal + 4 * K1 * Kl * x 0 :=
        mul_le_of_le_one_left (by have := hx0 0; positivity) hKε
      nlinarith [hx0 0]
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hK' (N - (d + 1)) (by omega) (by omega) x hx0 hhyp
      rw [show N - (d + 1) + 1 = N - d by omega] at h2
      have hsplit : ∑ i ∈ Finset.Ico (N - (d + 1)) N, K' i =
          K' (N - (d + 1)) + ∑ i ∈ Finset.Ico (N - d) N, K' i := by
        rw [show N - d = N - (d + 1) + 1 by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      rw [hsplit]
      nlinarith [hx0 0]
  -- every level
  have hlev : ∀ j, j ≤ N + 1 → x j ≤ 4 * bT.toReal + D * x 0 := by
    intro j hj
    have hb0 : 0 ≤ bT.toReal := ENNReal.toReal_nonneg
    have hx00 := hx0 0
    have hsum : ∀ j', ∑ i ∈ Finset.Ico j' N, K' i ≤ S' := fun j' =>
      Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
        simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega)
        fun i _ _ => hK'0 i
    have hD1 : 1 ≤ D := by simp only [D]; nlinarith [mul_nonneg hK1 hKl0]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have := le_mul_of_one_le_left hx00 hD1
      linarith
    rcases eq_or_lt_of_le hj with rfl | hjl
    · have hc : 4 * K1 * Kl ≤ D := by simp only [D]; linarith
      have := mul_le_mul_of_nonneg_right hc hx00
      linarith
    · have h := hall (N - j) (by omega)
      rw [show N - (N - j) = j by omega] at h
      have h2 := hsum j
      have hc : 4 * K1 * Kl + Kl + ∑ i ∈ Finset.Ico j N, K' i ≤ D := by
        simp only [D]; linarith
      have := mul_le_mul_of_nonneg_right hc hx00
      linarith
  -- back to `ℝ≥0∞`
  have hsumx : ∑ j ∈ Finset.range (N + 2), x j ≤ (N + 2) * (4 + D) * (bT.toReal + x 0) := by
    calc ∑ j ∈ Finset.range (N + 2), x j ≤ ∑ _j ∈ Finset.range (N + 2),
          (4 * bT.toReal + D * x 0) :=
          Finset.sum_le_sum fun j hj => hlev j (by simp at hj; omega)
      _ = (N + 2) * (4 * bT.toReal + D * x 0) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := by
          have hb0 : 0 ≤ bT.toReal := ENNReal.toReal_nonneg
          have hx00 := hx0 0
          have k : 4 * bT.toReal + D * x 0 ≤ (4 + D) * (bT.toReal + x 0) := by nlinarith
          calc ((N : ℝ) + 2) * (4 * bT.toReal + D * x 0) ≤
              ((N : ℝ) + 2) * ((4 + D) * (bT.toReal + x 0)) :=
                mul_le_mul_of_nonneg_left k (by positivity)
            _ = _ := by ring
  have hA : ∑ j ∈ Finset.range (N + 2), a j = ENNReal.ofReal (∑ j ∈ Finset.range (N + 2), x j) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hx0 j]
    exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_toReal (hafin j)).symm
  show ∑ j ∈ Finset.range (N + 2), a j ≤ ENNReal.ofReal ((N + 2) * (4 + D)) * (bT + a 0)
  rw [hA, ← ENNReal.ofReal_toReal hbT, ← ENNReal.ofReal_toReal ha0,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hsumx

end WEAux

namespace WEAux

open PhaseCalc

variable (Wt : SpatialWeight)

/-- `FMAux.En Wt m u X` expands as the sum `∑ j ∈ Finset.range (m + 1), Wt.φ X ^ (2 * j) * G j u
X`. -/
theorem En_eq (m : ℕ) (u : Vel 3 → ℝ) (X : Vel 3) :
    FMAux.En Wt m u X = ∑ j ∈ Finset.range (m + 1), Wt.φ X ^ (2 * j) * G j u X := by
  unfold FMAux.En G
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- If `0 < R` and `R ≤ R'`, then `cut Wt R X` is bounded above by `cut Wt R' X`. -/
theorem cut_mono (X : Vel 3) {R R' : ℝ} (hR : 0 < R) (h : R ≤ R') : cut Wt R X ≤ cut Wt R' X :=
  zeta_antitone (div_le_div_of_nonneg_left (phi_pos Wt X).le hR h)

/-- If `0 < R` and `Wt.φ X ≤ R`, then `cut Wt R X` equals one. -/
theorem cut_eq_one {R : ℝ} (hR : 0 < R) {X : Vel 3} (h : Wt.φ X ≤ R) : cut Wt R X = 1 :=
  zeta_of_le_one (by rw [div_le_one hR]; exact h)

/-- **Weighted elliptic estimate**, general order `n`:
`∫ ⟨X⟩^η Eₙ(u) ≲ ∫ ⟨X⟩^η (φ₁^{2n} |∇^{n−2M}Δ^M u|² + u²)`, `M = ⌊n/2⌋`. -/
theorem we_general (η : ℝ) (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Vel 3 → ℝ, ContDiff ℝ ∞ u →
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt (N + 1) u X) ≤ ENNReal.ofReal K *
      ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * (N + 1)) *
        G (N + 1 - 2 * ((N + 1) / 2)) (lapIter ((N + 1) / 2) u) X + u X ^ 2)) := by
  obtain ⟨K, hK0, hK⟩ := we_core Wt η N
  refine ⟨K, hK0.le, fun u hu => ?_⟩
  set n := N + 1
  set M := (N + 1) / 2
  set F : Vel 3 → ℝ := fun X => bracket X ^ η * FMAux.En Wt n u X
  have hF0 : ∀ X, 0 ≤ F X := fun X =>
    mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (FMAux.En_nonneg _ _ _ _)
  have hFc : Continuous F := (contDiff_bracket_rpow η).continuous.mul
    (FMAux.continuous_En Wt n hu)
  set f : ℕ → Vel 3 → ℝ≥0∞ := fun m X =>
    ENNReal.ofReal (cut Wt ((m : ℝ) + 1) X ^ (2 * n) * F X)
  have hfm : ∀ m, Measurable (f m) := fun m => ENNReal.measurable_ofReal.comp
    (((contDiff_cut Wt _).continuous.pow _).mul hFc).measurable
  have hmono : Monotone f := by
    intro m m' h X
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hF0 X))
    exact pow_le_pow_left₀ (cut_nonneg Wt _ X)
      (cut_mono Wt X (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)) _
  have hsup : ∀ X, ENNReal.ofReal (F X) = ⨆ m, f m X := by
    intro X
    refine le_antisymm ?_ (iSup_le fun m => ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (hF0 X) (pow_le_one₀ (cut_nonneg Wt _ X) (cut_le_one Wt _ X))))
    obtain ⟨m, hm⟩ := exists_nat_ge (Wt.φ X)
    refine le_iSup_of_le m (le_of_eq ?_)
    simp only [f]
    rw [cut_eq_one Wt (by positivity) (by linarith), one_pow, one_mul]
  -- the bound at each `R`
  set RHS := ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (Wt.φ X ^ (2 * n) *
    G (n - 2 * M) (lapIter M u) X + u X ^ 2))
  have hRb : ∀ R : ℝ, 0 < R → bI Wt η R n M (n - 2 * M) u + aI Wt η R 0 u ≤ RHS := by
    intro R hR
    have hm1 : Measurable fun X => ENNReal.ofReal (bracket X ^ η * Wt.φ X ^ (2 * n) *
        G (n - 2 * M) (lapIter M u) X) := ENNReal.measurable_ofReal.comp
      (((contDiff_bracket_rpow η).continuous.mul (Wt.contDiff.continuous.pow _)).mul
        (continuous_G (LapAux.contDiff_lapIter hu M) _)).measurable
    have b1 : bI Wt η R n M (n - 2 * M) u ≤ ∫⁻ X, ENNReal.ofReal (bracket X ^ η *
        Wt.φ X ^ (2 * n) * G (n - 2 * M) (lapIter M u) X) := by
      refine lintegral_mono fun X => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ?_ (G_nonneg _ _ _))
      unfold wgt
      have := bracket_pos X
      have := phi_pos Wt X
      calc cut Wt R X ^ (2 * n) * bracket X ^ η * Wt.φ X ^ (2 * n)
          ≤ 1 * bracket X ^ η * Wt.φ X ^ (2 * n) := by
            gcongr
            exact pow_le_one₀ (cut_nonneg Wt R X) (cut_le_one Wt R X)
        _ = _ := by ring
    have b2 : aI Wt η R 0 u = ∫⁻ X, ENNReal.ofReal (bracket X ^ η * u X ^ 2) :=
      lintegral_congr fun X => by rw [wgt_zero]; simp [G, dXL]
    calc bI Wt η R n M (n - 2 * M) u + aI Wt η R 0 u
        ≤ (∫⁻ X, ENNReal.ofReal (bracket X ^ η * Wt.φ X ^ (2 * n) *
            G (n - 2 * M) (lapIter M u) X)) + ∫⁻ X, ENNReal.ofReal (bracket X ^ η * u X ^ 2) := by
          rw [b2]; gcongr
      _ = RHS := by
          rw [← lintegral_add_left hm1]
          refine lintegral_congr fun X => ?_
          have h1 := bracket_pos X
          have h2 := phi_pos Wt X
          have h3 := G_nonneg (n - 2 * M) (lapIter M u) X
          have h4 : 0 ≤ bracket X ^ η * Wt.φ X ^ (2 * n) * G (n - 2 * M) (lapIter M u) X := by
            positivity
          have h5 : 0 ≤ bracket X ^ η * u X ^ 2 := by positivity
          rw [← ENNReal.ofReal_add h4 h5]
          congr 1; ring
  have hfb : ∀ m, ∫⁻ X, f m X ≤ ENNReal.ofReal K * RHS := by
    intro m
    have hR : (0 : ℝ) < m + 1 := by positivity
    refine le_trans ?_ ((hK _ hR u hu).trans (by gcongr; exact hRb _ hR))
    have hm : ∀ j, Measurable fun X => ENNReal.ofReal (wgt Wt η ((m : ℝ) + 1) j X * G j u X) :=
      fun j => ENNReal.measurable_ofReal.comp
        ((contDiff_wgt Wt η _ j).continuous.mul (continuous_G hu j)).measurable
    have hs : ∑ j ∈ Finset.range (N + 2), aI Wt η ((m : ℝ) + 1) j u =
        ∫⁻ X, ∑ j ∈ Finset.range (N + 2),
          ENNReal.ofReal (wgt Wt η ((m : ℝ) + 1) j X * G j u X) :=
      (lintegral_finsetSum _ fun j _ => hm j).symm
    rw [hs]
    refine lintegral_mono fun X => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
      mul_nonneg (wgt_nonneg Wt η _ j X) (G_nonneg _ _ X)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [F, En_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjn : j ≤ n := by simp at hj; omega
    unfold wgt
    have := bracket_pos X
    have := phi_pos Wt X
    have hc0 := cut_nonneg Wt ((m : ℝ) + 1) X
    have hG0 := G_nonneg j u X
    have hp : cut Wt ((m : ℝ) + 1) X ^ (2 * n) ≤ cut Wt ((m : ℝ) + 1) X ^ (2 * j) :=
      pow_le_pow_of_le_one hc0 (cut_le_one Wt _ X) (by omega)
    calc cut Wt ((m : ℝ) + 1) X ^ (2 * n) * (bracket X ^ η * (Wt.φ X ^ (2 * j) * G j u X))
        ≤ cut Wt ((m : ℝ) + 1) X ^ (2 * j) * (bracket X ^ η * (Wt.φ X ^ (2 * j) * G j u X)) := by
          gcongr
      _ = _ := by ring
  calc ∫⁻ X, ENNReal.ofReal (F X) = ∫⁻ X, ⨆ m, f m X := lintegral_congr hsup
    _ = ⨆ m, ∫⁻ X, f m X := lintegral_iSup hfm hmono
    _ ≤ _ := iSup_le hfb

end WEAux

end Background

end KineticTheory.Implosion
