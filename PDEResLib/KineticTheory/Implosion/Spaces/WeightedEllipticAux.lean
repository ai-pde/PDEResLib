import PDEResLib.KineticTheory.Implosion.Spaces.FMComparableAux

/-!
# The weighted elliptic estimate: the cutoff and the weights

`Background.WEAux`, first part: the cutoff `ζ(φ₁/R)` and the weights `χ^{2j} ⟨X⟩^η φ₁^{2j}`
used in `WeightedElliptic`.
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
theorem zeta_antitone : Antitone zeta := fun a b h ↦
  Real.smoothTransition.monotone (by linarith)

/-- If `2 < t`, then the derivative of `zeta` at `t` vanishes. -/
theorem deriv_zeta_eq_zero {t : ℝ} (ht : 2 < t) : deriv zeta t = 0 := by
  have h : zeta =ᶠ[nhds t] fun _ ↦ 0 := by
    filter_upwards [lt_mem_nhds ht] with x hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [h.deriv_eq]; simp

/-- There exists `M : ℝ` such that `M` is nonnegative and for every `t`, the absolute value of
`deriv zeta t` is bounded above by `M`. -/
theorem deriv_zeta_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv zeta t| ≤ M := by
  have hc : Continuous (deriv zeta) := contDiff_zeta.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 3
  · exact (Real.norm_eq_abs _ ▸ hM t ht).trans (le_max_left _ _)
  · rcases not_and_or.1 ht with h | h
    · have h1 : zeta =ᶠ[nhds t] fun _ ↦ 1 := by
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
  have hφ' : HasFDerivAt (fun X ↦ Wt.φ X / R) (R⁻¹ • fderiv ℝ Wt.φ X) X := by
    simpa [div_eq_mul_inv] using hφ.mul_const R⁻¹
  have h := hz.comp_hasFDerivAt X hφ'
  change fderiv ℝ (cut Wt R) X v = _
  rw [show cut Wt R = zeta ∘ fun X ↦ Wt.φ X / R from rfl, h.fderiv]
  simp only [div_eq_mul_inv, smul_apply, smul_eq_mul, mul_eq_mul_left_iff]; left; ring

/-- `|∂_v χ_R| ≲ φ₁⁻¹` for `‖v‖ ≤ 1`, uniformly in `R > 0`. -/
theorem abs_dX_cut_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ X v : Vel 3, ‖v‖ ≤ 1 →
    |dX v (cut Wt R) X| ≤ C / Wt.φ X := by
  obtain ⟨M, hM0, hM⟩ := deriv_zeta_bound
  obtain ⟨c, C, C1, hc, hC1, hφ⟩ := SpAux.phi_bounds Wt
  refine ⟨2 * M * C1, by positivity, fun R hR X v hv ↦ ?_⟩
  have hφX : 0 < Wt.φ X := lt_of_lt_of_le (mul_pos hc (bracket_pos X)) (hφ X).1
  rw [dX_cut]
  by_cases h2 : 2 < Wt.φ X / R
  · rw [deriv_zeta_eq_zero h2]; simp only [zero_mul, abs_zero, ge_iff_le]; positivity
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

local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

/-- `Σ_{|r| = j} |∂^r u|²` (coordinate derivatives). -/
def G (j : ℕ) (u : Vel 3 → ℝ) (X : Vel 3) : ℝ := ∑ r : Fin j → Fin 3, dXL (List.ofFn r) u X ^ 2

/-- `G j u X` is nonnegative. -/
theorem G_nonneg (j : ℕ) (u : Vel 3 → ℝ) (X : Vel 3) : 0 ≤ G j u X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A sum over coordinate tuples of length `j + 1` splits into a sum over the first coordinate and
the remaining `j` coordinates. -/
theorem sum_tuple_succ {M : Type*} [AddCommMonoid M] (j : ℕ) (F : List (Fin 3) → M) :
    ∑ r : Fin (j + 1) → Fin 3, F (List.ofFn r) =
      ∑ i : Fin 3, ∑ r : Fin j → Fin 3, F (i :: List.ofFn r) := by
  rw [← (Fin.consEquiv fun _ : Fin (j + 1) ↦ Fin 3).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

/-- Expand the derivative energy of order `j + 1` as a sum of squared coordinate derivatives of
the order-`j` derivatives. -/
theorem G_succ (j : ℕ) (u : Vel 3 → ℝ) (X : Vel 3) :
    G (j + 1) u X = ∑ r : Fin j → Fin 3, ∑ i : Fin 3, dX (ê i) (dXL (List.ofFn r) u) X ^ 2 := by
  have h := sum_tuple_succ j (fun l ↦ dXL l u X ^ 2)
  unfold G; rw [h, Finset.sum_comm]; rfl

/-- The diagonal second derivatives are part of `G (j + 2)`. -/
theorem sum_diag_le (j : ℕ) {u : Vel 3 → ℝ} (X : Vel 3) :
    ∑ r : Fin j → Fin 3, ∑ i : Fin 3, dX (ê i) (dX (ê i) (dXL (List.ofFn r) u)) X ^ 2 ≤
      G (j + 2) u X := by
  have h := sum_tuple_succ (j + 1) (fun l ↦ dXL l u X ^ 2)
  unfold G
  rw [h]
  calc ∑ r : Fin j → Fin 3, ∑ i : Fin 3, dX (ê i) (dX (ê i) (dXL (List.ofFn r) u)) X ^ 2
      = ∑ i : Fin 3, ∑ r : Fin j → Fin 3, dXL (i :: i :: List.ofFn r) u X ^ 2 := by
        rw [Finset.sum_comm]; rfl
    _ ≤ ∑ i : Fin 3, ∑ r : Fin (j + 1) → Fin 3, dXL (i :: List.ofFn r) u X ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h2 := sum_tuple_succ j (fun l ↦ dXL (i :: l) u X ^ 2)
        rw [h2]
        exact Finset.single_le_sum (f := fun i' ↦ ∑ r : Fin j → Fin 3,
          dXL (i :: i' :: List.ofFn r) u X ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

end WEAux

namespace WEAux

open PhaseCalc

local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

/-- If `f` is smooth, then `Δ f` is given pointwise by `fun X ↦ ∑ c : Fin 3, dX (ê c) (dX (ê c)
f) X`. -/
theorem lap_eq_sum_dX {f : Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    Δ f = fun X ↦ ∑ c : Fin 3, dX (ê c) (dX (ê c) f) X := by
  rw [LapAux.laplacian_eq_sum]
  funext X
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hD : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  change _ = fderiv ℝ (fun Y ↦ fderiv ℝ f Y (ê c)) X (ê c)
  rw [fderiv_clm_apply (hD X) (differentiableAt_const _)]
  simp

/-- If `f` is differentiable and `g` is differentiable, then `dX v (fun X ↦ f X + g X)` is given
pointwise by `fun X ↦ dX v f X + dX v g X`. -/
theorem dX_add {f g : Vel 3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : Vel 3) :
    dX v (fun X ↦ f X + g X) = fun X ↦ dX v f X + dX v g X := by
  funext X
  change fderiv ℝ (fun X ↦ f X + g X) X v = _
  rw [fderiv_fun_add (hf X) (hg X)]
  rfl

/-- If `f` is smooth and `g` is smooth, then `dXL l (fun X ↦ f X + g X)` is given pointwise by
`fun X ↦ dXL l f X + dXL l g X`. -/
theorem dXL_add {f g : Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (l : List (Fin 3)) : dXL l (fun X ↦ f X + g X) = fun X ↦ dXL l f X + dXL l g X := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change dX (ê a) (dXL l fun X ↦ f X + g X) = _
    rw [ih, dX_add ((contDiff_dXL hf l).differentiable (by simp))
      ((contDiff_dXL hg l).differentiable (by simp))]
    rfl

/-- If `∀ i, ContDiff ℝ ∞ (f i)`, then `dXL l (fun X ↦ ∑ i ∈ S, f i X)` is given pointwise by
`fun X ↦ ∑ i ∈ S, dXL l (f i) X`. -/
theorem dXL_finsum {ι : Type*} (S : Finset ι) {f : ι → Vel 3 → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (l : List (Fin 3)) :
    dXL l (fun X ↦ ∑ i ∈ S, f i X) = fun X ↦ ∑ i ∈ S, dXL l (f i) X := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∀ l : List (Fin 3), dXL l (fun _ : Vel 3 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => change dX (ê a) (dXL l _) = _; rw [ih]; funext X; simp [dX]
    simpa using h0 l
  | insert b S hb ihS =>
    simp_rw [Finset.sum_insert hb]
    rw [dXL_add (hf b) (ContDiff.sum fun i _ ↦ hf i), ihS]

/-- `∂^l Δf = Σ_c ∂_c∂_c ∂^l f`. -/
theorem dXL_lap {f : Vel 3 → ℝ} (hf : ContDiff ℝ ∞ f) (l : List (Fin 3)) (X : Vel 3) :
    dXL l (Δ f) X = ∑ c : Fin 3, dX (ê c) (dX (ê c) (dXL l f)) X := by
  rw [lap_eq_sum_dX hf, dXL_finsum _ (fun c ↦ contDiff_dX (contDiff_dX hf _) _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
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
        Finset.sum_le_sum fun r _ ↦ by
          have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
            (f := fun c ↦ dX (ê c) (dX (ê c) (dXL (List.ofFn r) f)) X)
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

end Background

end KineticTheory.Implosion
